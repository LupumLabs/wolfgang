#!/usr/bin/env python3
"""Regenerate domain extractions and check their pinned Lean proofs."""

import argparse
import os
from pathlib import Path
import subprocess
import sys

from extract import PROOFS
from lean_toolchain import TOOLCHAIN
from lean_dependencies import (MINERVA_PACKAGE, check_configuration, check_path_packages,
                               check_unchanged, hydrate_packages)
from stock_sharing import check_type_bridge

MINERVA = PROOFS.parent.parent / "minerva"
MINERVA_COMMIT = "9881bc65c131f544c9de7b9ef3e317b091b1e2db"


def output(*args: str | Path) -> str:
    return subprocess.check_output(args, text=True, cwd=PROOFS).strip()


def check_minerva() -> None:
    if output("git", "-C", MINERVA, "rev-parse", "HEAD") != MINERVA_COMMIT:
        raise ValueError("Minerva proof/source revision drift; review the dependency before updating its pin")
    if output("git", "-C", MINERVA, "status", "--porcelain", "--untracked-files=all"):
        raise ValueError("Minerva proof/source checkout has local modifications")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-built", action="store_true", help="check independently built pinned translators")
    args = parser.parse_args()
    snapshot = check_configuration(PROOFS)
    check_type_bridge((PROOFS / "EthosExtract/Stock/TypesExternal.lean").read_bytes())
    check_minerva()
    hydrate_packages(PROOFS)
    check_unchanged(PROOFS, snapshot)
    subprocess.run([sys.executable, "test_quote_identifiers.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_verify_dependencies.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_parser_bootstrap.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_source_identity.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_aeneas_derivative.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_reuse_count_declarations.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_stock_sharing.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_delayed_evidence.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_attribution.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_channel.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_observer.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_rq35_fixtures.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_linked_stance.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_argument.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_dokesis.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_register.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "test_readings.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "-I", "test_citations.py"], cwd=PROOFS, check=True)
    subprocess.run([sys.executable, "-I", "citations.py"], cwd=PROOFS, check=True)
    extraction = [sys.executable, "extract.py"]
    if args.source_built:
        extraction.append("--source-built")
    subprocess.run(extraction, cwd=PROOFS, check=True)
    # Reuse the upstream fail-closed Horatio repair and source/output checks.
    upstream = ["bash", str(MINERVA / "proofs" / "MinervaExtract" / "extract.sh")]
    if args.source_built:
        upstream.append("--source-built")
    subprocess.run(upstream, cwd=PROOFS, check=True)
    check_minerva()
    check_unchanged(PROOFS, snapshot)
    subprocess.run(["elan", "run", TOOLCHAIN, "lake", "build"], cwd=PROOFS, check=True)
    if os.environ.get("ETHOS_AENEAS_ROOT"):
        regression = [sys.executable, "test_aeneas_basenames.py"]
        if args.source_built:
            regression.append("--source-built")
        subprocess.run(regression, cwd=PROOFS, check=True)
        relocation = [sys.executable, "test_source_identity_relocation.py"]
        if args.source_built:
            relocation.append("--source-built")
        subprocess.run(relocation, cwd=PROOFS, check=True)
    check_minerva()
    check_unchanged(PROOFS, snapshot)
    print("Domain proof verification passed, including checked axiom footprints.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
