#!/usr/bin/env python3
"""Check actual emission and binder use for ASCII and Unicode borrowed payloads."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from extract import PROOFS, check_tools
from quote_identifiers import prepare
from verify import TOOLCHAIN

CASES = (
    ("ascii", "Xeno", "Xray"),
    ("greek", "Κύβος", "Σφαῖρα"),
    ("mixed", "Alpha_Κύβος", "Σφαῖρα_Box"),
    # The Greek suffix keeps the existing identifier-quoting contract applicable.
    ("multibyte", "Ἀρχή", "𐐀α"),
)


def run(args: list[str | Path], cwd: Path, env: dict[str, str]) -> None:
    result = subprocess.run([str(arg) for arg in args], cwd=cwd, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout)
        raise subprocess.CalledProcessError(result.returncode, args)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-built", action="store_true")
    args = parser.parse_args()
    if not os.environ.get("ETHOS_AENEAS_ROOT"):
        raise ValueError("set ETHOS_AENEAS_ROOT to the reviewed derivative")
    charon, patched = check_tools(args.source_built)
    original = Path(os.environ["AENEAS_ROOT"]).resolve() / "bin" / "aeneas"
    template = (PROOFS / "toolchain" / "basename_fixture.rs").read_text()
    lean_path = subprocess.check_output(
        ["elan", "run", TOOLCHAIN, "lake", "env", "printenv", "LEAN_PATH"],
        cwd=PROOFS, text=True).strip()
    env = os.environ.copy()
    for variable in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env[variable] = ""
    with tempfile.TemporaryDirectory(prefix="ethos-basenames-") as directory:
        for case, first, second in CASES:
            scratch = Path(directory) / case
            scratch.mkdir()
            source = scratch / "fixture.rs"
            source.write_text(template.replace("Alpha", first).replace("Beta", second))
            llbc = scratch / "fixture.llbc"
            run([charon, "rustc", "--preset=aeneas", "--error-on-warnings", "--abort-on-error",
                 "--dest-file", llbc, "--", "--crate-name", "basename_fixture", "--crate-type=lib", source],
                scratch, env)
            if json.loads(llbc.read_text()).get("has_errors") is not False:
                raise ValueError(f"{case}: Charon reported errors")
            outputs = {}
            for label, binary in (("original", original), ("patched", patched)):
                destination = scratch / label
                destination.mkdir()
                run([binary, "-backend", "lean", "-split-files", "-warnings-as-errors",
                     "-abort-on-error", "-no-progress-bar", "-dest", destination, llbc], scratch, env)
                if {path.name for path in destination.iterdir()} != {"Types.lean", "Funs.lean"}:
                    raise ValueError(f"{case}/{label}: unexpected generated boundary")
                outputs[label] = {path.name: path.read_bytes() for path in destination.iterdir()}
            if case == "ascii":
                if outputs["original"] != outputs["patched"]:
                    raise ValueError("ASCII emission changed")
            else:
                try:
                    outputs["original"]["Funs.lean"].decode("utf-8", errors="strict")
                except UnicodeDecodeError:
                    pass
                else:
                    raise ValueError(f"{case}: fixture no longer reproduces the original defect")
            prepared = scratch / "Fixture"
            prepared.mkdir()
            lean_env = env | {"LEAN_PATH": str(scratch) + os.pathsep + lean_path}
            for name in ("Types.lean", "Funs.lean"):
                path = prepared / name
                path.write_text(prepare(outputs["patched"][name].decode("utf-8", errors="strict")))
                run(["elan", "run", TOOLCHAIN, "lean", "-o", path.with_suffix(".olean"), path],
                    scratch, lean_env)
            check = scratch / "Check.lean"
            check.write_text("""import Fixture.Funs
open Aeneas Aeneas.Std Result
set_option warningAsError true
example (first second x : U32) :
    basename_fixture.inspect (.Pair ⟨first⟩ ⟨second⟩) x = ok (first, second, x) := by rfl
example (x : U32) : basename_fixture.inspect .Empty x = ok (x, x, x) := by rfl
""")
            run(["elan", "run", TOOLCHAIN, "lean", check], scratch, lean_env)
            print(f"{case}: emission and both binder-use contracts passed", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
