#!/usr/bin/env python3
"""Compare raw Aeneas bytes from actual relocated path-dependency fixtures."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from extract import Extraction, REPO, check_tools, run_aeneas
from source_identity import PATH_CRATES, prepare_llbc, read_llbc


def fixture(base: Path, directory: str) -> Path:
    repo = base / directory
    repo.mkdir(parents=True)
    entries = []
    for package, logical in PATH_CRATES.items():
        entries.append(f'{package} = {{ path = "{logical}" }}')
        crate = repo / logical
        (crate / "src").mkdir(parents=True)
        extra = '\n[dependencies]\nminerva.workspace = true\n' if package == "ethos" else ""
        (crate / "Cargo.toml").write_text(
            f'[package]\nname = "{package}"\nversion = "0.1.0"\nedition = "2024"\n' + extra)
        (crate / "src/lib.rs").write_text("#![no_std]\n")
    (repo / "Cargo.toml").write_text(
        '[workspace]\nresolver = "2"\nmembers = ["crates/ethos"]\n\n[workspace.dependencies]\n'
        + "\n".join(entries) + "\n")
    (repo / "crates/ethos/src/lib.rs").write_text(
        "#![no_std]\npub fn inspect(value: u32) -> (u32, u32) {\n"
        "    (minerva::left::copy(value), minerva::right::copy(value))\n}\n")
    minerva = repo / "../minerva/src"
    (minerva / "lib.rs").write_text("#![no_std]\npub mod left;\npub mod right;\n")
    for part in ("left", "right"):
        (minerva / part).mkdir()
        (minerva / part / "mod.rs").write_text("pub fn copy(value: u32) -> u32 { value }\n")
    subprocess.run(["cargo", "generate-lockfile", "--offline", "--manifest-path", str(repo / "Cargo.toml")],
                   check=True, cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    return repo


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-built", action="store_true")
    args = parser.parse_args()
    charon, aeneas = check_tools(args.source_built)
    lane = Extraction("Relocation", ("crate::inspect",), ("--include", "minerva"), ("Types.lean", "Funs.lean"))
    env = os.environ.copy()
    for variable in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env[variable] = ""
    with tempfile.TemporaryDirectory(prefix="ethos-source-relocation-") as temporary:
        base = Path(temporary)
        first = fixture(base / "one", "first-checkout")
        second = fixture(base / "another-root", "renamed-checkout")
        env["CARGO_TARGET_DIR"] = str(base / "target")

        def emit(repo: Path, name: str):
            scratch = base / name
            scratch.mkdir()
            original, canonical = scratch / "relocation.charon.llbc", scratch / "relocation.llbc"
            command = [str(charon), "cargo", "--preset=aeneas", "--error-on-warnings", "--abort-on-error",
                       "--start-from", "crate::inspect", "--include", "minerva", "--dest-file", str(original),
                       "--", "--manifest-path", str(repo / "Cargo.toml"), "-p", "ethos", "--lib",
                       "--no-default-features", "--locked"]
            subprocess.run(command, check=True, cwd=repo, env=env)
            raw = original.read_bytes()
            files = read_llbc(original)["translated"]["files"]
            if not any(entry["crate_name"] == "minerva" and
                       Path(entry["name"].get("Local", "")).is_absolute() for entry in files):
                raise ValueError("fixture no longer exercises an absolute foreign source path")
            prepare_llbc(original, canonical, repo)
            if original.read_bytes() != raw:
                raise ValueError("original Charon bytes changed")
            names = [entry["name"].get("Local") for entry in read_llbc(canonical)["translated"]["files"]]
            for expected in ("../minerva/src/left/mod.rs", "../minerva/src/right/mod.rs"):
                if expected not in names:
                    raise ValueError("same-basename source identities were lost")
            generated = scratch / "Generated"; generated.mkdir()
            run_aeneas(aeneas, canonical, generated, lane)
            if {path.name for path in generated.iterdir()} != set(lane.outputs):
                raise ValueError("unexpected relocation fixture backend files")
            return {path.name: path.read_bytes() for path in generated.iterdir()}

        initial = emit(first, "first")
        relocated = emit(second, "relocated")
        if initial != relocated:
            raise ValueError("raw backend bytes differ after source relocation")
        changed = second / "../minerva/src/left/mod.rs"
        changed.write_text("\n" + changed.read_text())
        respanned = emit(second, "respanned")
        if respanned == relocated or b"left/mod.rs', lines 2:" not in respanned["Funs.lean"]:
            raise ValueError("precise changed source span was hidden")
        print("Relocated raw backend bytes identical; both mod.rs identities and changed spans preserved.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
