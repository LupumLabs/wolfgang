"""Validate the existing proof pins before Lake hydrates or builds dependencies."""

import json
from pathlib import Path
import re
import subprocess
import tomllib

from lean_toolchain import AENEAS_COMMIT, LAKE_VERSION, LEAN_COMMIT, TOOLCHAIN

MINERVA_PACKAGE = {
    "type": "path",
    "scope": "",
    "name": "Minerva",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "dir": "../../minerva/proofs",
    "configFile": "lakefile.toml",
}


def output(proofs: Path, *args: str | Path) -> str:
    return subprocess.check_output(args, text=True, cwd=proofs).strip()


def check_path_packages(packages: list[dict]) -> None:
    local = [package for package in packages if package["type"] != "git" or package["name"] == "Minerva"]
    if local != [MINERVA_PACKAGE]:
        raise ValueError("unexpected local Lean dependency; only the pinned Minerva sibling is supported")


def check_configuration(proofs: Path) -> tuple[bytes, dict]:
    if (proofs / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Lean toolchain pin drift")
    lean = output(proofs, "elan", "run", TOOLCHAIN, "lean", "--version")
    if not re.fullmatch(r"Lean \(version 4\.31\.0, [^,]+, commit " + LEAN_COMMIT + r", Release\)", lean):
        raise ValueError(f"unexpected Lean version: {lean}")
    if output(proofs, "elan", "run", TOOLCHAIN, "lake", "--version") != LAKE_VERSION:
        raise ValueError("Lake version pin drift")
    config = tomllib.loads((proofs / "lakefile.toml").read_text())
    if config["require"][0]["rev"] != AENEAS_COMMIT:
        raise ValueError("Aeneas Lean library and translator pins differ")
    if config["require"][1:] != [{"name": "Minerva", "path": "../../minerva/proofs"}]:
        raise ValueError("Minerva proof dependency configuration drift")
    manifest_bytes = (proofs / "lake-manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    if manifest["packagesDir"] != ".lake/packages":
        raise ValueError("unexpected Lake package directory")
    if [p["rev"] for p in manifest["packages"] if p["name"] == "aeneas"] != [AENEAS_COMMIT]:
        raise ValueError("Aeneas manifest pin drift")
    check_path_packages(manifest["packages"])
    return manifest_bytes, manifest


def check_package_sources(proofs: Path, manifest: dict, *, allow_missing: bool = False) -> None:
    for package in manifest["packages"]:
        if package == MINERVA_PACKAGE:
            continue
        if package["type"] != "git" or not re.fullmatch(r"[A-Za-z0-9_.-]+", package["name"]):
            raise ValueError("unsupported Lake package shape")
        checkout = proofs / ".lake" / "packages" / package["name"]
        if checkout.is_symlink() or (checkout.exists() and not checkout.is_dir()):
            raise ValueError(f"missing or symlinked Lake package: {checkout}")
        if not checkout.exists() and allow_missing:
            continue
        if not checkout.is_dir():
            raise ValueError(f"missing or symlinked Lake package: {checkout}")
        if output(proofs, "git", "-C", checkout, "rev-parse", "HEAD") != package["rev"]:
            raise ValueError(f"{package['name']}: manifest revision mismatch")
        if output(proofs, "git", "-C", checkout, "status", "--porcelain", "--untracked-files=all"):
            raise ValueError(f"{package['name']}: local package modifications")


def check_unchanged(proofs: Path, snapshot: tuple[bytes, dict]) -> None:
    manifest_bytes, manifest = snapshot
    if (proofs / "lake-manifest.json").read_bytes() != manifest_bytes:
        raise ValueError("Lake changed the manifest; review dependency resolution")
    check_package_sources(proofs, manifest)


def hydrate_packages(proofs: Path) -> tuple[bytes, dict]:
    snapshot = check_configuration(proofs)
    # Reject changed cached sources before executing any Lake package configuration.
    # Absent Git dependencies may be fetched only from this checked manifest.
    check_package_sources(proofs, snapshot[1], allow_missing=True)
    run = subprocess.run(["elan", "run", TOOLCHAIN, "lake", "env", "lean", "--version"],
                         cwd=proofs, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if run.returncode:
        raise ValueError("Lake dependency hydration failed: " + run.stderr + run.stdout)
    check_unchanged(proofs, snapshot)
    return snapshot
