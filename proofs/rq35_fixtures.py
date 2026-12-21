#!/usr/bin/env python3
"""Bind the tracked RQ35 fixtures to the report bundle and the Observer lane.

The research bundle is ignored by Git, so its two correction-threshold
certificates and its computed plant are copied beside the Rust harness that
reads them (`ἐθισμός/fixtures/`). Three checks:

* the tracked copies carry the SHA-256 digests recorded here, which are the
  bundle manifest's (checked without the bundle);
* with the bundle present, every copied file hashes to its manifest entry and
  the tracked copy is byte-identical to it;
* the computed plant, 93 states by three targets in 12-byte successor bitsets
  (report §8.2, `plant_tables.py`), decodes to exactly the 279 rows of `c1Rows`
  in `Observer.lean`, with every padding bit clear.

No rank or successor is computed here; the harness evaluates the shipped kernel
and the Lean kernel checks `c1_table_agrees`. Without --write the tracked copies
are compared; with it they are adopted from the bundle.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path

PROOFS = Path(__file__).resolve().parent
REPO = PROOFS.parent
BUNDLE = Path("docs/lit-review/2026-11-08-rq35-sound-finite-abstraction-of-a-rounded-dead-zone-contraction")
FIXTURES = Path("crates/ethos-infer/src/μηχανή/ἕξις/ἐθισμός/fixtures")
# Manifest digests (bundle `manifest.json`, 2026-11-08).
FILES = {
    "correction_thresholds_w1.bin": "a139312992dc0e03d2e35202c9a683c04b9956bddc97d1a72d449985656f70f4",
    "correction_thresholds_w2.bin": "07956dc5ff12ad51e56ffa58eca6e92425483d97f0be46fd2c77399a7a811723",
    "plant_computed_w1.bin": "877e06f4bd121064d41c51ef37f13f3f237a85f467cf6ec12edb47e9a2c3d2e7",
}
LEAN = PROOFS / "Ethos/Verification/Observer.lean"
STATES = 93
ROW_BYTES = 12
# The plant's target order (`plant_format.json`): mean, positive, negative.
TARGETS = ("Mean", "Excess", "Deficiency")
ROW = re.compile(r"⟨(\d+), \.(Deficiency|Mean|Excess), \[([\d,\s]*)\]⟩")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_tracked(repo: Path = REPO) -> dict[str, bytes]:
    """The tracked copies, each with its recorded digest."""
    tracked = {}
    for name, expected in FILES.items():
        data = (repo / FIXTURES / name).read_bytes()
        if digest(data) != expected:
            raise ValueError(f"{FIXTURES / name}: SHA-256 {digest(data)} differs from the recorded {expected}")
        tracked[name] = data
    return tracked


def check_bundle(bundle: Path, tracked: dict[str, bytes]) -> None:
    """Every file against the bundle manifest, and every tracked copy against the bundle."""
    manifest = json.loads((bundle / "manifest.json").read_text(encoding="utf-8"))
    entries = {entry["path"]: entry for entry in manifest["files"]}
    for name, expected in FILES.items():
        entry = entries.get(f"data/{name}")
        if entry is None or entry["sha256"] != expected:
            raise ValueError(f"manifest.json: data/{name} is not recorded as {expected}")
        data = (bundle / "data" / name).read_bytes()
        if digest(data) != expected or len(data) != entry["bytes"]:
            raise ValueError(f"data/{name}: differs from its manifest entry")
        if tracked.get(name) != data:
            raise ValueError(f"{FIXTURES / name}: differs from the bundle")


def decode_plant(data: bytes) -> dict[tuple[int, str], list[int]]:
    """(source index, realized position) to sorted successor indices."""
    if len(data) != STATES * len(TARGETS) * ROW_BYTES:
        raise ValueError(f"plant: {len(data)} bytes, not {STATES * len(TARGETS) * ROW_BYTES}")
    rows = {}
    for source in range(STATES):
        for slot, target in enumerate(TARGETS):
            chunk = data[(source * len(TARGETS) + slot) * ROW_BYTES:][:ROW_BYTES]
            bits = int.from_bytes(chunk, "little")
            if bits >> STATES:
                raise ValueError(f"plant: padding bit set at state {source}, target {target}")
            rows[(source, target)] = [q for q in range(STATES) if bits >> q & 1]
    return rows


def lean_rows(text: str) -> list[tuple[int, str, list[int]]]:
    """The `c1RowsN` literals of `Observer.lean`, in order."""
    rows = []
    for chunk in re.finditer(r"def c1Rows\d+ : List Row := \[(.*?⟩)\]\n", text, re.S):
        for index, position, successors in ROW.findall(chunk.group(1)):
            rows.append((int(index), position, [int(q) for q in successors.split(",") if q.strip()]))
    return rows


def check_plant(plant: bytes, text: str) -> int:
    """The decoded plant equals `c1Rows` row for row; returns the cells compared."""
    decoded = decode_plant(plant)
    rows = lean_rows(text)
    if len(rows) != len(decoded) or len({(i, p) for i, p, _ in rows}) != len(rows):
        raise ValueError(f"Observer.lean: {len(rows)} c1Rows rows, not one per cell and target ({len(decoded)})")
    for index, position, successors in rows:
        if decoded.get((index, position)) != successors:
            raise ValueError(f"plant: row ({index}, {position}) is {decoded.get((index, position))}, "
                             f"c1Rows has {successors}")
    return len(rows) * STATES


def resolve_bundle(explicit: Path | None, write: bool) -> Path | None:
    """The bundle to check: an explicit one must exist, the default only counts when present,
    and `--write` needs one. `None` means the tracked digests and the plant alone are checked.
    `--write` validates every bundle file, manifest entry and plant row before it writes."""
    if explicit is not None:
        if not (explicit / "manifest.json").is_file():
            raise FileNotFoundError(f"{explicit}: no manifest.json; not an RQ35 bundle")
        return explicit
    default = REPO / BUNDLE
    if (default / "manifest.json").is_file():
        return default
    if write:
        raise FileNotFoundError(f"--write needs the bundle; {default} is absent and no --bundle was given")
    return None


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="adopt the bundle's files")
    parser.add_argument("--bundle", type=Path, default=None,
                        help="the RQ35 bundle directory (default: the research bundle, when present)")
    args = parser.parse_args(argv)
    bundle = resolve_bundle(args.bundle, args.write)
    text = LEAN.read_text(encoding="utf-8")
    if args.write:
        # Validate the whole bundle in memory, then write; a bad bundle changes nothing.
        candidate = {name: (bundle / "data" / name).read_bytes() for name in FILES}
        check_bundle(bundle, candidate)
        check_plant(candidate["plant_computed_w1.bin"], text)
        for name, data in candidate.items():
            (REPO / FIXTURES / name).write_bytes(data)
    tracked = check_tracked()
    if bundle is not None:
        check_bundle(bundle, tracked)
    cells = check_plant(tracked["plant_computed_w1.bin"], text)
    against = "adopted" if args.write else ("match the bundle" if bundle is not None else "match their digests, bundle absent")
    print(f"RQ35 fixtures {against}: {len(FILES)} files, plant equal to c1Rows on {cells} cells.")


if __name__ == "__main__":
    main()
