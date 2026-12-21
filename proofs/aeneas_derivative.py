"""Admit only the reviewed Unicode-basename patch on the pinned translator."""

import hashlib
from pathlib import Path
import subprocess

PATCH = Path(__file__).resolve().parent / "toolchain" / "aeneas-unicode-basenames.patch"
PATCHED_SHA256 = "d1316d121a13a958977f1088d0a9093cfee324fecb5e6b645e598abb2c2b7232"


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args])


def check_source(root: Path, aeneas_commit: str, charon_commit: str) -> None:
    for checkout, commit in ((root, aeneas_commit), (root / "charon", charon_commit)):
        if git(checkout, "rev-parse", "HEAD").decode().strip() != commit:
            raise ValueError(f"{checkout}: derivative base revision drift")
        if git(checkout, "ls-files", "--others", "--exclude-standard", "-z"):
            raise ValueError(f"{checkout}: untracked derivative inputs")
    diff = git(root, "diff", "--no-ext-diff", "--no-textconv", "--binary", "--full-index",
               "--no-color", "--no-renames", "--unified=3", "--src-prefix=a/", "--dst-prefix=b/",
               "HEAD", "--")
    if diff != PATCH.read_bytes():
        raise ValueError(f"{root}: source must match exactly the reviewed Aeneas patch")
    if git(root / "charon", "status", "--porcelain", "--untracked-files=all"):
        raise ValueError(f"{root / 'charon'}: derivative Charon source is modified")
    if (root / "charon-pin").read_text().splitlines()[-1] != charon_commit:
        raise ValueError("derivative charon-pin differs from the extraction pin")


def check_binary(root: Path, source_built: bool) -> Path:
    binary = root / "bin" / "aeneas"
    digest = hashlib.sha256(binary.read_bytes()).hexdigest()
    print(f"patched aeneas sha256={digest}", flush=True)
    if not source_built and digest != PATCHED_SHA256:
        raise ValueError(f"{binary}: derivative binary differs from pin; use --source-built for reproduction")
    return binary
