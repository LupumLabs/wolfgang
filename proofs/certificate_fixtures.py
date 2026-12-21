#!/usr/bin/env python3
"""Convert the tracked RQ14 trees, the RQ18 DAGs and traps, the RQ32 rank DAGs
and longer-policy witnesses, and the RQ27 selected-support traps into fixtures.

The research bundles are ignored by Git, so their JSON files are copied into a
Rust test fixture and a Lean evaluation fixture. The conversion is a pure
relabelling: every belief becomes three 9-bit component masks, every branch
report its slot in the checker's report order, every input its pull and every
leaf its regime claim. The RQ14 trees become T0 nodes (no belief) with their
annotations kept as a separate T+ table; the RQ18 DAGs are T0 already; the
RQ18 traps keep one witness cell per input, reordered to (zero pull, toward
deficiency, toward excess). From RQ32 come the rank-policy DAG of one
representative winning start per context (the pair for both identification
goals, the matching singleton for each law assertion, the Assimilation
singleton for each lean assertion, all at the mean startup sample) and the
two height-4 non-rank witnesses; their stops claim a law or a current lean.
From RQ27 come the selected-support trap of the all-law start in each of the
sixteen contexts under both startup conventions: the fully unknown start from
the bundle's certificate file, and the mean startup sample by following the
global catalogue's chosen cells from that canonical source, which must give
the same rows with only the start's belief changed; and the Disturbed-only
trap for Frozen's assertion that the report reuses under the wrong goal.
No successor is computed here; the checkers
recompute them. Without --write the tracked outputs are compared.
"""

import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess

PROOFS = Path(__file__).resolve().parent
REPO = PROOFS.parent
RQ14 = Path("docs/lit-review/2026-11-05-rq14-distinguishing-habituation-from-continuing-compensation")
RQ18 = Path("docs/lit-review/2026-11-06-rq18-checkable-certificates-for-partial-observation-strategies")
RQ32 = Path("docs/lit-review/2026-11-07-rq32-size-bounds-for-observation-based-winning-strategies")
RQ27 = Path("docs/lit-review/2026-11-06-rq27-completeness-of-trap-certificates-and-the-unbounded-negative")
TREES = {
    "rich": ("checks/fa_rich_strategy.json",
             "f808b9b302f3130ad7f677a5c3892a692fab09ca1f643462a212a0f88207f66a"),
    "coarse": ("checks/fa_coarse_strategy.json",
               "1a331c634da1abf9adc9673cf2fcb2a7675ec475cb571bf2b0c5af4a5b5ea8d1"),
}
DAGS = {
    "rich": ("validation/rich_pair_dag.json",
             "747d6e45ea7afae4a0739d7d2658e5ff149bb7bce487c16951f5f10e386432a7"),
    "coarse": ("validation/coarse_pair_dag.json",
               "3af2dc88b46fe0ab2b5b6cf735c3c7f06e0ded22de1aee99339c295439676d19"),
}
TRAPS = {
    "rich": ("validation/rich_full_trap.json",
             "f6217c486b482ba6ac565e2d9c96ff00857f28da774902853fe27a9dcf6d3f4f"),
    "coarse": ("validation/coarse_full_trap.json",
               "b796a21dd1f11cf6ca61d2958b1e6bbf810c47cf0b7812c2c7eb02a4765b82cb"),
}
RANK_DAGS = ("evidence/rank_certificates.json",
             "f7b0fe435eccc0c04ab2ae1a9985e51503267595fbfa1d1db9edf8cd073a7ce1")
LONGER = ("evidence/longer_policy_witnesses.json",
          "747ebd0ff681fb6e7acb381dcf36d2cb48cc0c511d63fb962ef7538a261bba91")
# The RQ27 certificate file of the all-law start in each context, by
# (interface, goal).
SELECTED = {
    ("rich", "identify_law"): "999bacf68d6486f49e0c47225d5a5a041e33bcfab14fa8b2a20521a651a38e74",
    ("rich", "assert_F"): "85b557cd0e9cf4cce8ca2acd6eda1aebc337ed3076c9c59cd0de2246ec67cd2d",
    ("rich", "assert_A"): "59d7a1eb0f649f2eec7330b75893e85c7af8554c78136c72af1dde941efafb9e",
    ("rich", "assert_D"): "f59c28fa0f7532d1a3021473293732eeb34ac8a518921d964a415c3e15838a12",
    ("rich", "identify_lean"): "2898d33c0f42bc8ea0cef739cd846e2a9ef0071a0cd19c65c6813195593aac41",
    ("rich", "assert_-1"): "d16d081ce2156d8954345610ce78d9dd373e0d59c1ac2bc316a34cf086ab21bf",
    ("rich", "assert_0"): "340cf8b7d4bc1b2f216dc10ed426480b3131362d1b3dfe2e28d61cfc4a35334a",
    ("rich", "assert_1"): "7170ac2d02c441b575d6301ad986b7a37e46b31852e981555c4d55b0e8425c12",
    ("coarse", "identify_law"): "c76f049448a7a9223dcd25b90d83f08d298608b1647055a28f2b80593b099e49",
    ("coarse", "assert_F"): "4f7218335b79e14adb618d95c06cf167d89f32768c3b57c18d615952c9340ee2",
    ("coarse", "assert_A"): "ddbf5ddaedcf9462fabcb4d26e37b2999c707053be2a83a9ad64a72f4f3a8e84",
    ("coarse", "assert_D"): "60ac5cf864ae77e45ae5d485f70de29f41d4ba8d5a8f14b521cdff4ed3fc1fda",
    ("coarse", "identify_lean"): "67fca7bb9fd2efb47d2af445615ebdb2004f1a1429b09f09f19df1ee1ead5bc3",
    ("coarse", "assert_-1"): "efdf63c697c1b0692bea0f0f66d05d4af1227c93e95398a860c6f95d86a23159",
    ("coarse", "assert_0"): "56948a06b68fee5ceed3758565ec0d56067ebaa02b3781eeddc441d23174ab82",
    ("coarse", "assert_1"): "07dff32132121c8694ac3ed711ecc312d96255101d482eaed4e8e82aeb8c4024",
}
DISTURBED_ASSERT_FROZEN = ("experiment/certs/rich_D_assert_F.json",
                           "14b2783480c2f77afe12bb9cdca6706c6eb57212906bb11289a5263fefaa5307")
CATALOGUE = ("experiment/global_catalogue.json",
             "09adff89f3dbafa002878462d43f745ae431a25a9733c84b60d2de84154b9d22")
# RQ27's two startup conventions for the all-law start: every state of every
# law possible (U), and the mean startup sample (S_0, the harness's own).
UNKNOWN = (511, 511, 511)
SAMPLED = (56, 56, 56)
# RQ27 §6.1: the computed universal bound of the selected support.
SELECTED_BOUND = 19
PAIR = (56, 56, 0)
# RQ32 goal, the checker goal it names, and the representative winning start at
# the mean startup sample.
CONTEXTS = (
    ("identify_law", "IdentifyRegime", PAIR),
    ("assert_F", "AssertFrozen", (56, 0, 0)),
    ("assert_A", "AssertAssimilation", (0, 56, 0)),
    ("assert_D", "AssertDisturbed", (0, 0, 56)),
    ("identify_lean", "IdentifyLean", PAIR),
    ("assert_-1", "AssertDeficiency", (0, 56, 0)),
    ("assert_0", "AssertMean", (0, 56, 0)),
    ("assert_1", "AssertExcess", (0, 56, 0)),
)
RUST = REPO / "crates/ethos/tests/delayed_evidence/certificates.rs"
LEAN = PROOFS / "Ethos/Verification/CertificateBundle.lean"
MODELS = ("Frozen", "Assimilation", "Disturbed")
LEANS = (-1, 0, 1)
STAGES = ("Now", "OneBack")
NO_CHILD = 255
SLOTS = 18
CAPACITY = 64
# RQ18 input indices are (-1, 0, +1); the trap cells are (0, -1, +1).
CELL_ORDER = (1, 0, 2)


def load(bundle: Path, manifest: str, relative: str, expected: str) -> object:
    data = (REPO / bundle / relative).read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != expected:
        raise ValueError(f"{relative}: SHA-256 {digest} differs from the recorded manifest")
    entries = (REPO / bundle / manifest).read_text(encoding="utf-8").split()
    if entries[entries.index(relative) - 1] != expected:
        raise ValueError(f"{relative}: {manifest} differs")
    return json.loads(data)


def slot(channel: str, report: list) -> int:
    if channel == "rich":
        output, stage, lean = report
        return LEANS.index(output) * 6 + STAGES.index(stage) * 3 + LEANS.index(lean)
    stage, lean = report
    return STAGES.index(stage) * 3 + LEANS.index(lean)


def masks_of(bits: int) -> tuple:
    if not 0 < bits < 1 << 27:
        raise ValueError("belief outside the 27 labelled states or empty")
    return tuple((bits >> (9 * model)) & 511 for model in range(3))


def convert_tree(channel: str) -> tuple[list[tuple], list[tuple]]:
    relative, digest = TREES[channel]
    certificate = load(RQ14, "MANIFEST.sha256", relative, digest)
    if certificate["interface"] != channel or certificate["bound_completed_rounds"] != 3:
        raise ValueError(f"{relative}: unexpected interface or bound")
    nodes, annotations = [], []
    for index, node in enumerate(certificate["nodes"]):
        if node["id"] != index:
            raise ValueError(f"{relative}: node {index} is out of order")
        masks = [0, 0, 0]
        for model, old, current in node["belief"]:
            masks[MODELS.index(model)] |= 1 << (LEANS.index(old) * 3 + LEANS.index(current))
        children = [NO_CHILD] * SLOTS
        for branch in node.get("branches", []):
            position = slot(channel, branch["report"])
            if children[position] != NO_CHILD or branch["next"] <= index:
                raise ValueError(f"{relative}: duplicate or backward branch at node {index}")
            children[position] = branch["next"]
        claim = node.get("claim")
        if claim is not None and (set(claim) != {"regime"} or node.get("branches")):
            raise ValueError(f"{relative}: unexpected leaf at node {index}")
        if (claim is None) == (node.get("input") is None):
            raise ValueError(f"{relative}: node {index} is neither a stop nor an act")
        nodes.append((node.get("input"), claim["regime"] if claim else None, children))
        annotations.append(tuple(masks))
    if len(nodes) > CAPACITY:
        raise ValueError(f"{relative}: more nodes than the certificate capacity")
    return nodes, annotations


def convert_dag(channel: str) -> list[tuple]:
    relative, digest = DAGS[channel]
    nodes = []
    for index, node in enumerate(load(RQ18, "manifest.sha256", relative, digest)["nodes"]):
        width = 18 if channel == "rich" else 6
        if len(node["child"]) != width:
            raise ValueError(f"{relative}: node {index} has {len(node['child'])} slots")
        children = [NO_CHILD if child == -1 else child for child in node["child"]]
        children += [NO_CHILD] * (SLOTS - width)
        if node["tag"] == 1 and node["claim"] == 0:
            nodes.append((LEANS[node["action"]], None, children))
        elif node["tag"] == 0 and node["action"] == 0 and all(c == NO_CHILD for c in children):
            nodes.append((None, MODELS[node["claim"]], children))
        else:
            raise ValueError(f"{relative}: node {index} has a noncanonical payload")
    if len(nodes) > CAPACITY:
        raise ValueError(f"{relative}: more nodes than the certificate capacity")
    return nodes


def convert_trap(channel: str) -> list[tuple]:
    relative, digest = TRAPS[channel]
    rows = []
    for row in load(RQ18, "manifest.sha256", relative, digest)["rows"]:
        if len(row["witness"]) != 3:
            raise ValueError(f"{relative}: a row lacks a witness per input")
        rows.append((masks_of(row["belief"]),
                     [tuple(row["witness"][index]) for index in CELL_ORDER]))
    if len(rows) > CAPACITY:
        raise ValueError(f"{relative}: more rows than the trap capacity")
    return rows


def convert_rq32(channel: str, certificate: dict, relative: str) -> list[tuple]:
    """An RQ32 DAG as nodes whose stop claims are `("Regime", model)` or
    `("Current", lean)`; the beliefs it records are dropped (T0)."""
    width = 18 if channel == "rich" else 6
    nodes = certificate["nodes"]
    if (certificate["interface"] != channel or certificate["sharing"] != "dag"
            or certificate["sentinel"] != NO_CHILD or certificate["capacity"] != CAPACITY
            or certificate["count"] != len(nodes) or not 0 < len(nodes) <= CAPACITY
            or nodes[0]["family"] != certificate["start"]):
        raise ValueError(f"{relative}: unexpected certificate header")
    converted = []
    for index, node in enumerate(nodes):
        children = node["children"]
        if len(children) != SLOTS or any(child != NO_CHILD for child in children[width:]):
            raise ValueError(f"{relative}: node {index} has a slot outside the interface")
        if any(child != NO_CHILD and not index < child < len(nodes) for child in children):
            raise ValueError(f"{relative}: node {index} has a backward or unbounded child")
        if node["kind"] == "play" and "claim" not in node and node["input"] in LEANS:
            converted.append((node["input"], None, children))
        elif (node["kind"] == "stop" and node["input"] == 0
              and all(child == NO_CHILD for child in children)):
            kind, value = node["claim"].split(":")
            if kind == "law":
                claim = ("Regime", next(model for model in MODELS if model[0] == value))
            elif kind == "lean" and int(value) in LEANS:
                claim = ("Current", int(value))
            else:
                raise ValueError(f"{relative}: node {index} has an unknown claim")
            converted.append((None, claim, children))
        else:
            raise ValueError(f"{relative}: node {index} has a noncanonical payload")
    return converted


def convert_ranks() -> list[tuple]:
    """One rank DAG per context, in the order (rich, coarse) by `CONTEXTS`."""
    relative, digest = RANK_DAGS
    certificates = load(RQ32, "MANIFEST.sha256", relative, digest)
    fixtures = []
    for channel in ("rich", "coarse"):
        for goal, name, start in CONTEXTS:
            found = [certificate for certificate in certificates
                     if certificate["interface"] == channel and certificate["goal"] == goal
                     and tuple(certificate["start"]) == start]
            if len(found) != 1:
                raise ValueError(f"{relative}: {len(found)} rank DAGs for {channel} {goal}")
            fixtures.append((channel, name, start, found[0]["height"],
                             convert_rq32(channel, found[0], relative)))
    return fixtures


def convert_longer() -> dict:
    relative, digest = LONGER
    witnesses = {}
    for witness in load(RQ32, "MANIFEST.sha256", relative, digest):
        certificate = witness["certificate"]
        if (certificate["goal"] != "identify_law" or tuple(certificate["start"]) != PAIR
                or certificate["height"] != 4 or witness["summary"]["rank_decreasing_only"]):
            raise ValueError(f"{relative}: unexpected witness")
        witnesses[witness["interface"]] = convert_rq32(witness["interface"], certificate, relative)
    if list(witnesses) != ["rich", "coarse"]:
        raise ValueError(f"{relative}: unexpected interfaces")
    return witnesses


def convert_exact_rows(channel: str, rows: list, relative: str) -> list[tuple]:
    """RQ27 exact rows: masks per law and a (slot, row) cell per input in the
    report's order (-1, 0, +1), reordered to the trap's."""
    width = 18 if channel == "rich" else 6
    converted = []
    for row in rows:
        masks, cells = tuple(row["family"]), row["cells"]
        if (len(masks) != 3 or not any(masks) or any(not 0 <= mask < 512 for mask in masks)
                or len(cells) != 3):
            raise ValueError(f"{relative}: a row is empty or malformed")
        if any(not 0 <= slot < width or not 0 <= destination < len(rows)
               for slot, destination in cells):
            raise ValueError(f"{relative}: a cell is outside the interface or the rows")
        converted.append((masks, [tuple(cells[index]) for index in CELL_ORDER]))
    if not 0 < len(converted) <= SELECTED_BOUND:
        raise ValueError(f"{relative}: {len(converted)} rows, above the computed bound")
    return converted


def convert_certificate_file(channel: str, goal: str, laws: str, start: tuple,
                             relative: str, digest: str) -> list[tuple]:
    certificate = load(RQ27, "MANIFEST.sha256", relative, digest)
    context = certificate["context"]
    if (context["interface"] != channel or context["goal"] != goal
            or context["active_laws"] != laws or tuple(context["start"]) != start):
        raise ValueError(f"{relative}: unexpected context")
    rows = certificate["exact"]["rows"]
    padded = certificate["exact_fixed_array"]
    if (padded["count"] != len(rows) or padded["capacity"] != CAPACITY
            or padded["rows"][:len(rows)] != rows or tuple(rows[0]["family"]) != start):
        raise ValueError(f"{relative}: the padded array differs from the exact rows")
    return convert_exact_rows(channel, rows, relative)


def catalogue_trap(channel: str, goal: str, catalogue: list, start: tuple) -> list[dict]:
    """The chosen-successor tail of a canonical source, discovered in the
    report's input order, as exact rows rooted at the source."""
    relative = CATALOGUE[0]
    found = [entry for entry in catalogue
             if entry["interface"] == channel and entry["goal"] == goal]
    if len(found) != 1:
        raise ValueError(f"{relative}: {len(found)} entries for {channel} {goal}")
    entries = found[0]["rows"]
    index = {tuple(entry["family"]): position for position, entry in enumerate(entries)}
    if start not in index or entries[index[start]]["rank"] is not None:
        raise ValueError(f"{relative}: {start} is not a losing source of {channel} {goal}")
    order = [index[start]]
    for position in order:
        for _, target in entries[position]["cells"]:
            if entries[target]["rank"] is not None:
                raise ValueError(f"{relative}: a chosen cell leaves the losing region")
            if target not in order:
                order.append(target)
    return [{"family": entries[position]["family"],
             "cells": [[slot, order.index(target)] for slot, target in entries[position]["cells"]]}
            for position in order]


def convert_selected() -> list[tuple]:
    """Both startup conventions of the all-law start's selected support, in
    the order (rich, coarse) by `CONTEXTS`."""
    relative, digest = CATALOGUE
    catalogue = load(RQ27, "MANIFEST.sha256", relative, digest)
    fixtures = []
    for channel in ("rich", "coarse"):
        for goal, name, _ in CONTEXTS:
            path = f"experiment/certs/{channel}_FAD_{goal}.json"
            unknown = convert_certificate_file(channel, goal, "FAD", UNKNOWN, path,
                                               SELECTED[channel, goal])
            sampled = convert_exact_rows(channel, catalogue_trap(channel, goal, catalogue, SAMPLED),
                                         relative)
            # Both roots have the same current marginals, so the same cells
            # (RQ27 Q1): only the start's belief may differ.
            if [(UNKNOWN, unknown[0][1])] + unknown[1:] != [(UNKNOWN, sampled[0][1])] + sampled[1:]:
                raise ValueError(f"{channel} {goal}: the two conventions' traps differ")
            fixtures.append((channel, name, path, unknown, sampled))
    return fixtures


def convert_disturbed() -> list[tuple]:
    relative, digest = DISTURBED_ASSERT_FROZEN
    return convert_certificate_file("rich", "assert_F", "D", (0, 0, 511), relative, digest)


def rust_rank_node(node: tuple) -> str:
    applied, claim, children = node
    applied = "None" if applied is None else f"Some({applied})"
    if claim is None:
        claim = "None"
    elif claim[0] == "Regime":
        claim = f"Some(FixtureClaim::Regime(Model::{claim[1]}))"
    else:
        claim = f"Some(FixtureClaim::Current({claim[1]}))"
    slots = ", ".join(str(child) for child in children)
    return (f"    RankNode {{\n        input: {applied},\n        claim: {claim},\n"
            f"        children: [{slots}],\n    }},\n")


def rust_node(node: tuple) -> str:
    applied, claim, children = node
    applied = "None" if applied is None else f"Some({applied})"
    claim = "None" if claim is None else f"Some(Model::{claim})"
    slots = ", ".join(str(child) for child in children)
    return (f"    FixtureNode {{\n        input: {applied},\n        claim: {claim},\n"
            f"        children: [{slots}],\n    }},\n")


def rust_row(row: tuple) -> str:
    masks, cells = row
    cells = ", ".join(f"({report}, {destination})" for report, destination in cells)
    return f"    FixtureRow {{\n        masks: {masks},\n        cells: [{cells}],\n    }},\n"


TREE_NOTE = ("RQ14 §9.1: zero pull; then the pull that moves\n"
             "/// Assimilation off the sampled lean; a OneBack report leaves the regime\n"
             "/// open and a third zero pull names it.")
DAG_NOTE = ("RQ18 §8.C: one node per belief in decreasing\n"
            "/// rank, so every child lies above its parent; merged branches carry equal\n"
            "/// exact beliefs. RQ18's own pair trees (not tracked) differ from the RQ14\n"
            "/// trees in the separating pull at exactly two mean-report nodes (rich 17\n"
            "/// and 25, coarse 9 and 33, same numbering); 16 of 49 nodes differ in some\n"
            "/// field as a consequence.")
TRAP_NOTE = ("RQ18 §7, N4: the full-family start and the\n"
             "/// reachable complement of the regime attractor, one witness report per\n"
             "/// input; cells reordered to (zero pull, toward deficiency, toward excess).")


def source_doc(bundle: Path, relative: str, digest: str, manifest: str) -> str:
    return f"/// `{bundle}/`\n/// `{relative}`, SHA-256\n/// `{digest}`\n/// (`{manifest}`). "


RANK_NOTE = ("RQ32 §3.2, §8.2: the rank-policy DAG, one node\n"
             "/// per belief the policy reaches in decreasing rank (ties by belief), inputs\n"
             "/// tried in the order (0, -1, +1).")
SELECTED_NOTE = ("RQ27 §5.1, §6.6: the selected support of the\n"
                 "/// all-law start, the start and the closure of row 0 under the losing\n"
                 "/// successor of least (popcount, masks, slot) per input; rows in discovery\n"
                 "/// order over the inputs (-1, 0, +1), cells reordered to (zero pull, toward\n"
                 "/// deficiency, toward excess).")
DISTURBED_NOTE = ("RQ27 §11.4: the Disturbed-only start's selected\n"
                  "/// support for Frozen's assertion, which the report's fourth mutant reuses\n"
                  "/// under Disturbed's; cells reordered as above.")
LONGER_NOTE = ("RQ32 §10: a DAG from the pair at height 4 whose\n"
               "/// root pulls toward deficiency where the rank policy pulls nothing; fewer\n"
               "/// nodes than the rank DAG, so the rank policy is not node-minimal.")


def rust(trees: dict, dags: dict, traps: dict, ranks: list, longer: dict, selected: list,
         disturbed: list) -> str:
    text = ("// @generated by proofs/certificate_fixtures.py; do not edit.\n"
            "//! Τὰ δύο δένδρα τοῦ RQ14 §9.1 (Frozen/Assimilation, τρεῖς ἀγγελίαι), οἱ\n"
            "//! δύο γράφοι καὶ αἱ δύο παγίδες τοῦ RQ18, ἐκ τῶν ἀγνοουμένων φακέλων\n"
            "//! ἀντιγραφέντα.\n\n"
            "use super::*;\n\n"
            "/// Κόμβος ὡς ἐγράφη· ἡ ἐπιβολὴ τῆς πράξεως (-1, 0, +1), τὸ ἀπόφασμα τῆς\n"
            "/// παύλης, τὰ τέκνα κατὰ θέσιν (255 οὐδέν).\n"
            "#[derive(Clone, Copy)]\n"
            "pub(super) struct FixtureNode {\n"
            "    pub(super) input: Option<i8>,\n"
            "    pub(super) claim: Option<Model>,\n"
            "    pub(super) children: [u8; 18],\n"
            "}\n\n"
            "/// Σειρὰ παγίδος ὡς ἐγράφη· τρία προσωπεῖα (Frozen, Assimilation, Disturbed)\n"
            "/// καὶ καθ' ἐπιβολὴν (0, -1, +1) ἡ μάρτυς ἀγγελία καὶ ἡ σειρὰ εἰς ἣν φέρει.\n"
            "#[derive(Clone, Copy)]\n"
            "pub(super) struct FixtureRow {\n"
            "    pub(super) masks: (u16, u16, u16),\n"
            "    pub(super) cells: [(u8, u8); 3],\n"
            "}\n\n"
            "/// Τὸ ἀπόφασμα τῆς παύλης ὡς ἐγράφη· ἢ νόμος ἢ ἡ νῦν ῥοπή (-1, 0, +1).\n"
            "#[derive(Clone, Copy)]\n"
            "pub(super) enum FixtureClaim {\n"
            "    Regime(Model),\n"
            "    Current(i8),\n"
            "}\n\n"
            "/// Κόμβος τοῦ RQ32 ὡς ἐγράφη· ἡ ἐπιβολὴ τῆς πράξεως (-1, 0, +1), τὸ\n"
            "/// ἀπόφασμα τῆς παύλης, τὰ τέκνα κατὰ θέσιν (255 οὐδέν).\n"
            "#[derive(Clone, Copy)]\n"
            "pub(super) struct RankNode {\n"
            "    pub(super) input: Option<i8>,\n"
            "    pub(super) claim: Option<FixtureClaim>,\n"
            "    pub(super) children: [u8; 18],\n"
            "}\n\n"
            "/// Πιστοποιητικὸν τοῦ RQ32 ὡς ἐγράφη· ἡ ἀρχή, τὸ ὕψος, οἱ κόμβοι.\n"
            "#[derive(Clone, Copy)]\n"
            "pub(super) struct RankFixture {\n"
            "    pub(super) start: (u16, u16, u16),\n"
            "    pub(super) height: u8,\n"
            "    pub(super) nodes: &'static [RankNode],\n"
            "}\n")
    for channel, (nodes, annotations) in trees.items():
        relative, digest = TREES[channel]
        name = channel.upper()
        leaves = sum(node[1] is not None for node in nodes)
        text += ("\n" + source_doc(RQ14, relative, digest, "MANIFEST.sha256") + TREE_NOTE
                 + f" {len(nodes)} nodes, {leaves} leaves,\n/// depth 3; the beliefs are"
                 f" the T+ table `{name}_ANNOTATIONS`.\n"
                 f"pub(super) const {name}: [FixtureNode; {len(nodes)}] = [\n")
        text += "".join(rust_node(node) for node in nodes) + "];\n"
        text += (f"\n/// The annotated beliefs of `{name}`, node by node.\n"
                 f"pub(super) const {name}_ANNOTATIONS: [(u16, u16, u16); {len(nodes)}] = [\n")
        text += "".join(f"    {masks},\n" for masks in annotations) + "];\n"
    for channel, nodes in dags.items():
        relative, digest = DAGS[channel]
        leaves = sum(node[1] is not None for node in nodes)
        text += ("\n" + source_doc(RQ18, relative, digest, "manifest.sha256") + DAG_NOTE
                 + f" {len(nodes)} nodes, {leaves} leaves.\n"
                 f"pub(super) const {channel.upper()}_DAG: [FixtureNode; {len(nodes)}] = [\n")
        text += "".join(rust_node(node) for node in nodes) + "];\n"
    for channel, rows in traps.items():
        relative, digest = TRAPS[channel]
        text += ("\n" + source_doc(RQ18, relative, digest, "manifest.sha256") + TRAP_NOTE
                 + f" {len(rows)} rows.\n"
                 f"pub(super) const {channel.upper()}_TRAP: [FixtureRow; {len(rows)}] = [\n")
        text += "".join(rust_row(row) for row in rows) + "];\n"
    relative, digest = RANK_DAGS
    for channel, name, start, height, nodes in ranks:
        constant = channel.upper() + "_RANK" + re.sub("([A-Z])", r"_\1", name).upper()
        text += ("\n" + source_doc(RQ32, relative, digest, "MANIFEST.sha256") + RANK_NOTE
                 + f" {len(nodes)} nodes, height {height}.\n"
                 f"pub(super) const {constant}: RankFixture = RankFixture {{\n"
                 f"    start: {start},\n    height: {height},\n    nodes: &[\n")
        text += "".join(rust_rank_node(node) for node in nodes) + "],\n};\n"
    relative, digest = LONGER
    for channel, nodes in longer.items():
        text += ("\n" + source_doc(RQ32, relative, digest, "MANIFEST.sha256") + LONGER_NOTE
                 + f" {len(nodes)} nodes.\n"
                 f"pub(super) const {channel.upper()}_LONGER: [RankNode; {len(nodes)}] = [\n")
        text += "".join(rust_rank_node(node) for node in nodes) + "];\n"
    catalogue, digest = CATALOGUE
    for channel, name, path, unknown, sampled in selected:
        constant = channel.upper() + "_SELECTED" + re.sub("([A-Z])", r"_\1", name).upper()
        text += ("\n" + source_doc(RQ27, path, SELECTED[channel, name_goal(name)],
                                   "MANIFEST.sha256") + SELECTED_NOTE
                 + f"\n/// From the fully unknown start, {len(unknown)} rows.\n"
                 f"pub(super) const {constant}_UNKNOWN: [FixtureRow; {len(unknown)}] = [\n")
        text += "".join(rust_row(row) for row in unknown) + "];\n"
        text += ("\n" + source_doc(RQ27, catalogue, digest, "MANIFEST.sha256")
                 + "The catalogue's chosen\n/// cells from the mean startup sample; the rows of\n"
                 f"/// `{constant}_UNKNOWN` but the start, {len(sampled)} rows.\n"
                 f"pub(super) const {constant}_SAMPLED: [FixtureRow; {len(sampled)}] = [\n")
        text += "".join(rust_row(row) for row in sampled) + "];\n"
    relative, digest = DISTURBED_ASSERT_FROZEN
    text += ("\n" + source_doc(RQ27, relative, digest, "MANIFEST.sha256") + DISTURBED_NOTE
             + f" {len(disturbed)} rows.\n"
             f"pub(super) const RICH_DISTURBED_ASSERT_FROZEN: [FixtureRow; {len(disturbed)}] = [\n")
    text += "".join(rust_row(row) for row in disturbed) + "];\n"
    # The tracked file must be rustfmt-clean; the formatter is the workspace's own.
    return subprocess.run(["rustfmt", "--edition", "2024", "--emit", "stdout"], input=text,
                          capture_output=True, text=True, check=True, cwd=REPO).stdout


LEAN_PULL = {-1: "(some .«ΠρὸςἜλλειψιν»)", 0: "none", 1: "(some .«ΠρὸςὙπερβολήν»)"}


LEAN_LEAN = {-1: ".«Ἔλλειψις»", 0: ".«Μέσον»", 1: ".«Ὑπερβολή»"}


def lean_node(node: tuple) -> str:
    applied, claim, children = node
    slots = ", ".join(f"{child}#u8" for child in children)
    if claim is None:
        head = f"act {LEAN_PULL[applied]}"
    elif isinstance(claim, str):
        head = f"stop .{claim}"
    elif claim[0] == "Regime":
        head = f"stop .{claim[1]}"
    else:
        head = f"settle {LEAN_LEAN[claim[1]]}"
    return f"  {head}\n    (Array.make 18#usize [{slots}])"


def lean_row(row: tuple) -> str:
    (frozen, assimilation, disturbed), cells = row
    cells = " ".join(f"({report}#u8, {destination}#u8)" for report, destination in cells)
    return f"  trapRow {frozen} {assimilation} {disturbed} {cells}"


def chunked(items: list[str]) -> str:
    """A long list literal as appended chunks of at most 16, which the
    elaborator checks quickly."""
    chunks = [items[start:start + 16] for start in range(0, len(items), 16)]
    return " ++ [\n".join(",\n".join(chunk) + "]" for chunk in chunks)


def name_goal(name: str) -> str:
    return next(goal for goal, other, _ in CONTEXTS if other == name)


def lean(trees: dict, dags: dict, traps: dict, ranks: list, longer: dict, selected: list,
         disturbed: list) -> str:
    text = ("-- @generated by proofs/certificate_fixtures.py; do not edit.\n"
            "import Ethos.Verification.RegimeFamily\n\n"
            "open Aeneas Aeneas.Std Result\n\n"
            "namespace Ethos.Verification.CertificateBundle\n\n"
            "open Ethos.Verification.DelayedEvidence\n\n"
            "/-- A 9-bit component mask, old lean major, both in deficiency, mean,\n"
            "    excess order; the oracle's `belief_from_mask`. -/\n"
            "def mask (bits : Nat) : Belief :=\n"
            "  ⟨⟨bits.testBit 0, bits.testBit 1, bits.testBit 2⟩,\n"
            "    ⟨bits.testBit 3, bits.testBit 4, bits.testBit 5⟩,\n"
            "    ⟨bits.testBit 6, bits.testBit 7, bits.testBit 8⟩⟩\n\n"
            "def family (frozen assimilation disturbed : Nat) : delayed_evidence.Family :=\n"
            "  ⟨mask frozen, mask assimilation, mask disturbed⟩\n\n"
            "/-- An act node: its input, the canonical inactive claim, its slots. -/\n"
            "def act (input : Option Ethos.Verification.AcceptedPulls.Pull)\n"
            "    (children : Array U8 18#usize) : delayed_evidence.Node :=\n"
            "  ⟨.Act, input, .Regime .Frozen, children⟩\n\n"
            "/-- A stop node naming a law, with the canonical inactive input. -/\n"
            "def stop (model : Model) (children : Array U8 18#usize) : delayed_evidence.Node :=\n"
            "  ⟨.Stop, none, .Regime model, children⟩\n\n"
            "/-- A stop node settling the current lean, with the canonical inactive input. -/\n"
            "def settle (lean : ethos.«ἦθος».«φάσμα».«κατάστασις».«ἨθικὴΚατάστασις»)\n"
            "    (children : Array U8 18#usize) : delayed_evidence.Node :=\n"
            "  ⟨.Stop, none, .Current lean, children⟩\n\n"
            "def noChildren : Array U8 18#usize := Array.make 18#usize (List.replicate 18 255#u8)\n\n"
            "/-- An unused table entry; the checker never reads past `used`. -/\n"
            "def blank : delayed_evidence.Node := stop .Frozen noChildren\n\n"
            "def certificate (nodes : List delayed_evidence.Node) (fits : nodes.length ≤ 64) :\n"
            "    delayed_evidence.Certificate :=\n"
            "  ⟨Array.make 64#usize (nodes ++ List.replicate (64 - nodes.length) blank)\n"
            "      (by simp; omega),\n"
            "    UScalar.ofNatCore nodes.length (by simp only [UScalarTy.numBits]; omega)⟩\n\n"
            "def trapRow (frozen assimilation disturbed : Nat) (zero deficiency excess : U8 × U8) :\n"
            "    delayed_evidence.TrapRow :=\n"
            "  ⟨family frozen assimilation disturbed,\n"
            "    Array.make 3#usize [zero, deficiency, excess] (by simp)⟩\n\n"
            "def blankRow : delayed_evidence.TrapRow := trapRow 0 0 0 (0#u8, 0#u8) (0#u8, 0#u8)\n"
            "  (0#u8, 0#u8)\n\n"
            "def trap (rows : List delayed_evidence.TrapRow) (fits : rows.length ≤ 64) :\n"
            "    delayed_evidence.Trap :=\n"
            "  ⟨Array.make 64#usize (rows ++ List.replicate (64 - rows.length) blankRow)\n"
            "      (by simp; omega),\n"
            "    UScalar.ofNatCore rows.length (by simp only [UScalarTy.numBits]; omega)⟩\n\n"
            "def table (families : List delayed_evidence.Family) (fits : families.length ≤ 64) :\n"
            "    Array delayed_evidence.Family 64#usize :=\n"
            "  Array.make 64#usize (families ++ List.replicate (64 - families.length) (family 0 0 0))\n"
            "    (by simp; omega)\n")
    for channel, (nodes, annotations) in trees.items():
        relative, digest = TREES[channel]
        text += (f"\n/-- `{relative}` of the RQ14 bundle, SHA-256\n    `{digest}`,\n"
                 "    without its beliefs (T0). -/\n"
                 f"def {channel}Nodes : List delayed_evidence.Node := [\n")
        text += chunked([lean_node(node) for node in nodes]) + "\n"
        text += (f"\ndef {channel}Certificate : delayed_evidence.Certificate :=\n"
                 f"  certificate {channel}Nodes (by simp [{channel}Nodes])\n")
        text += (f"\n/-- The beliefs the same file annotates, node by node (T+). -/\n"
                 f"def {channel}Annotations : Array delayed_evidence.Family 64#usize :=\n"
                 "  table [")
        text += ",\n    ".join(f"family {f} {a} {d}" for f, a, d in annotations)
        text += "] (by simp)\n"
    for channel, nodes in dags.items():
        relative, digest = DAGS[channel]
        text += (f"\n/-- `{relative}` of the RQ18 bundle, SHA-256\n    `{digest}`. -/\n"
                 f"def {channel}DagNodes : List delayed_evidence.Node := [\n")
        text += chunked([lean_node(node) for node in nodes]) + "\n"
        text += (f"\ndef {channel}Dag : delayed_evidence.Certificate :=\n"
                 f"  certificate {channel}DagNodes (by simp [{channel}DagNodes])\n")
    for channel, rows in traps.items():
        relative, digest = TRAPS[channel]
        text += (f"\n/-- `{relative}` of the RQ18 bundle, SHA-256\n    `{digest}`;\n"
                 "    cells in the order (zero pull, toward deficiency, toward excess). -/\n"
                 f"def {channel}TrapRows : List delayed_evidence.TrapRow := [\n")
        text += chunked([lean_row(row) for row in rows]) + "\n"
        text += (f"\ndef {channel}Trap : delayed_evidence.Trap :=\n"
                 f"  trap {channel}TrapRows (by simp [{channel}TrapRows])\n")
    relative, digest = RANK_DAGS
    for channel, goal, start, height, nodes in ranks:
        name = f"{channel}Rank{goal}"
        text += (f"\n/-- `{relative}` of the RQ32 bundle, SHA-256\n    `{digest}`:\n"
                 f"    the rank-policy DAG from `{name}Start`, height {height}. -/\n"
                 f"def {name}Nodes : List delayed_evidence.Node := [\n")
        text += chunked([lean_node(node) for node in nodes]) + "\n"
        text += (f"\ndef {name} : delayed_evidence.Certificate :=\n"
                 f"  certificate {name}Nodes (by simp [{name}Nodes])\n"
                 f"\ndef {name}Start : delayed_evidence.Family := family {start[0]} {start[1]}"
                 f" {start[2]}\n")
    relative, digest = LONGER
    for channel, nodes in longer.items():
        text += (f"\n/-- `{relative}` of the RQ32 bundle, SHA-256\n    `{digest}`:\n"
                 "    the height-4 non-rank DAG from the pair. -/\n"
                 f"def {channel}LongerNodes : List delayed_evidence.Node := [\n")
        text += chunked([lean_node(node) for node in nodes]) + "\n"
        text += (f"\ndef {channel}Longer : delayed_evidence.Certificate :=\n"
                 f"  certificate {channel}LongerNodes (by simp [{channel}LongerNodes])\n")
    catalogue, catalogue_digest = CATALOGUE
    for channel, name, path, unknown, sampled in selected:
        for convention, rows, source, digest in (
                ("Unknown", unknown, path, SELECTED[channel, name_goal(name)]),
                ("Sampled", sampled, catalogue, catalogue_digest)):
            trap_name = f"{channel}Selected{name}{convention}"
            start = "the fully unknown start" if convention == "Unknown" else "the mean startup sample"
            text += (f"\n/-- `{source}` of the RQ27 bundle, SHA-256\n    `{digest}`:\n"
                     f"    the selected support from {start}, {len(rows)} rows. -/\n"
                     f"def {trap_name}Rows : List delayed_evidence.TrapRow := [\n")
            text += chunked([lean_row(row) for row in rows]) + "\n"
            text += (f"\ndef {trap_name} : delayed_evidence.Trap :=\n"
                     f"  trap {trap_name}Rows (by simp [{trap_name}Rows])\n")
    relative, digest = DISTURBED_ASSERT_FROZEN
    text += (f"\n/-- `{relative}` of the RQ27 bundle, SHA-256\n    `{digest}`:\n"
             "    the Disturbed-only start's selected support for Frozen's assertion. -/\n"
             "def richDisturbedAssertFrozenRows : List delayed_evidence.TrapRow := [\n")
    text += chunked([lean_row(row) for row in disturbed]) + "\n"
    text += ("\ndef richDisturbedAssertFrozen : delayed_evidence.Trap :=\n"
             "  trap richDisturbedAssertFrozenRows (by simp [richDisturbedAssertFrozenRows])\n")
    return text + "\nend Ethos.Verification.CertificateBundle\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="adopt regenerated fixtures")
    args = parser.parse_args()
    trees = {channel: convert_tree(channel) for channel in TREES}
    dags = {channel: convert_dag(channel) for channel in DAGS}
    traps = {channel: convert_trap(channel) for channel in TRAPS}
    ranks = convert_ranks()
    longer = convert_longer()
    selected = convert_selected()
    disturbed = convert_disturbed()
    outputs = {RUST: rust(trees, dags, traps, ranks, longer, selected, disturbed),
               LEAN: lean(trees, dags, traps, ranks, longer, selected, disturbed)}
    drift = False
    for path, text in outputs.items():
        if args.write:
            path.write_text(text, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != text:
            print(f"fixture drift: {path.relative_to(REPO)}")
            drift = True
    if drift:
        raise SystemExit(1)
    print("Fixtures " + ("adopted" if args.write else "match the bundles") + f": {len(outputs)} files.")


if __name__ == "__main__":
    main()
