#!/usr/bin/env python3
"""Build the exact Aeneas patch in a new directory without changing shared tools."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from aeneas_derivative import PATCH, check_source
from extract import AENEAS_COMMIT, CHARON_COMMIT, check_base_tools


def run(*args: str | Path, cwd: Path, env: dict[str, str] | None = None) -> None:
    subprocess.run([str(arg) for arg in args], cwd=cwd, env=env, check=True)


def output(*args: str | Path, cwd: Path) -> str:
    return subprocess.check_output([str(arg) for arg in args], cwd=cwd, text=True).strip()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new build directory; must not exist")
    args = parser.parse_args()
    if not os.environ.get("OPAMSWITCH"):
        raise ValueError("set OPAMSWITCH to an installed switch with the pinned Aeneas dependencies")
    # Validate the shared Charon and base checkout; independently built host binaries are allowed.
    check_base_tools(True)
    original = Path(os.environ["AENEAS_ROOT"]).resolve()
    destination = args.directory.resolve()
    destination.mkdir()
    root = destination / "aeneas"
    for source, target, commit in ((original, root, AENEAS_COMMIT),
                                  (original / "charon", root / "charon", CHARON_COMMIT)):
        run("git", "clone", "--no-hardlinks", "--no-checkout", source, target, cwd=destination)
        run("git", "checkout", "--detach", commit, cwd=target)
    run("git", "apply", "--check", PATCH, cwd=root)
    run("git", "apply", PATCH, cwd=root)
    check_source(root, AENEAS_COMMIT, CHARON_COMMIT)
    env = os.environ.copy()
    env.pop("AENEAS_VERSION", None)
    run("opam", "exec", "--", "dune", "build", "main.exe", cwd=root / "src", env=env)
    (root / "bin").mkdir()
    binary = root / "bin" / "aeneas"
    shutil.copy2(root / "src" / "_build" / "default" / "main.exe", binary)
    check_source(root, AENEAS_COMMIT, CHARON_COMMIT)
    provenance = {
        "aeneas_base": AENEAS_COMMIT,
        "charon_base": CHARON_COMMIT,
        "patch_sha256": hashlib.sha256(PATCH.read_bytes()).hexdigest(),
        "binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
        "ocaml": output("opam", "exec", "--", "ocamlc", "-version", cwd=root),
        "dune": output("opam", "exec", "--", "dune", "--version", cwd=root),
        "platform": output("uname", "-sm", cwd=root),
        "version": output(binary, "-version", cwd=root),
    }
    (destination / "build-info.json").write_text(json.dumps(provenance, indent=2) + "\n")
    run("opam", "switch", "export", destination / "ocaml.export", cwd=root)
    print(f"Built {binary}; keep AENEAS_ROOT unchanged and set ETHOS_AENEAS_ROOT={root}.")
    print("Use --source-built to check reproduction; this does not adopt generated output.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
