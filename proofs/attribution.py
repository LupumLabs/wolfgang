"""Closed provenance and declarations for the private attribution test target.

The test crate is bound to Cargo's actual target and its one source file. No
production declaration is reached from its roots, so nothing is shared: the
generated files keep only the local declarations named here. The one nested
module, `mint`, holds the single constructor sites of a verified assessment
and a verified standing assessment.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import declarations
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "attribution"
SOURCE = PurePosixPath("crates/ethos/tests/attribution.rs")
MINT = "mint"
HELPERS = frozenset(("present", "seal_of", "merge_slot", "same_time", "same_source",
                     "same_claim", "same_basis", "same_account", "same_aspect", "same_issue",
                     "same_use", "same_premise", "same_appetite_reading",
                     "same_motive_reading", "same_reading", "same_consideration", "same_conclusion",
                     "same_evidence", "same_premises", "same_considerations",
                     "same_assessment", "same_slot", "conflict", "insert", "merge_from",
                     "merge", "conflicts_from", "conflicts", "ready", "cites", "admissible",
                     "round_from", "round", "same_table", "iterate", "valid", "closure",
                     "in_stream", "names", "successor_at", "retires", "retirable", "superseded",
                     "head_at", "heads_from", "heads", "classify", "profile",
                     "profile_join", "holds", "grounded", "suspended", "label",
                     "same_lifted", "same_stability", "same_completeness", "same_rival",
                     "same_obligation", "same_ground", "same_witness", "same_witnesses",
                     "same_standing_issue", "same_standing_conclusion", "same_continuation",
                     "same_standing", "grounds", "continues", "standing_counts",
                     "standing_cites", "standing_grounds", "standing_admissible",
                     "in_standing_stream", "standing_names", "standing_successor_at",
                     "standing_retires", "standing_retirable", "standing_superseded",
                     "standing_head_at", "standing_heads_from", "standing_heads", "witness_at",
                     "declared", "kind_fits", "found_at", "found", "held", "held_in", "meets",
                     "demands", "meets_in", "standing_grounded", "standing_profile", "lifted",
                     "standing_label", "eligible",
                     "counterpart", "lifted_aspect", "backs", "kept", "restrict_from",
                     "restrict", "viewed", "support_at", "supported", "steady", "apart",
                     "pair", "contrasted", "concordant", "account_time", "described_in",
                     "names_account", "cites_accounts", "clash_at", "separate", "anchored_at",
                     "anchored", "well_formed", "within", "apart_times", "bounded", "in_scope_at", "in_scope",
                     "close_at", "near", "same_kind", "premise_at", "states", "rests_at",
                     "rests", "premised",
                     "precedes", "same_view_mode", "continued", "licensed", "commit", "followable", "waits", "widened", "widen_from",
                     "tolerant_from", "tolerant", "absent_at", "absent_from", "out_at", "witness_out",
                     "continuation_out", "assessment_out", "standing_out", "reaches_out",
                     "dangling_at", "dangling_from", "ungrounded_at", "ungrounded_from",
                     "own_seal_viewed", "predecessor_outside", "foreign_at",
                     "foreign_predecessor", "late_at", "late_from", "late", "legitimacy",
                     "clear", "verify", "unsigned_at", "unsigned_from",
                     "authenticated"))
MINTED = frozenset(("examine", "unsigned", "mark", "signed_at", "assessment",
                    "examine_standing", "mark_standing", "standing", "mask_from", "masked"))
FUNCTIONS = HELPERS | frozenset(MINT + "." + name for name in MINTED)
LOCAL = {
    "Types.lean": {"Basis": "inductive", "Time": "inductive", "Source": "inductive",
                   "Claim": "inductive", "Account": "structure", "Aspect": "inductive",
                   "Issue": "structure", "Role": "inductive", "EvidenceUse": "structure",
                   "PremiseKind": "inductive", "Premise": "structure",
                   "AppetiteReading": "inductive", "MotiveReading": "inductive",
                   "Reading": "structure",
                   "Consideration": "inductive", "Conclusion": "inductive",
                   "Assessment": "structure", "Slot": "inductive", "Store": "structure",
                   "mint.KeyWitness": "structure", "mint.Signed": "def",
                   "mint.Seals": "def", "Stream": "structure",
                   "Profile": "structure", "Label": "inductive", "Lifted": "inductive",
                   "Stability": "inductive", "Completeness": "inductive", "Rival": "inductive",
                   "Obligation": "inductive", "Ground": "inductive", "Witness": "structure",
                   "StandingIssue": "structure", "StandingConclusion": "inductive",
                   "StandingRecord": "structure", "mint.SignedStanding": "def",
                   "StandingStream": "structure", "PolicyRequirements": "structure",
                   "Window": "structure", "ViewMode": "inductive", "Stamps": "def"},
    "Funs.lean": dict.fromkeys(FUNCTIONS, "def"),
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("attribution target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("attribution Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("attribution Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("attribution Cargo test target differs")
    return expected


def local_name(name: list) -> str:
    """`[target, helper]`, or `[target, mint, helper]` for the minting module."""
    if (len(name) not in (2, 3) or name[0] != {"Ident": [TARGET, 0]}
            or any(set(part) != {"Ident"} or len(part["Ident"]) != 2 or part["Ident"][1] != 0
                   for part in name[1:])):
        raise ValueError("unexpected attribution local function identity")
    if len(name) == 3:
        if name[1]["Ident"][0] != MINT or name[2]["Ident"][0] not in MINTED:
            raise ValueError("unexpected attribution local function identity")
        return MINT + "." + name[2]["Ident"][0]
    if name[1]["Ident"][0] not in HELPERS:
        raise ValueError("unexpected attribution local function identity")
    return name[1]["Ident"][0]


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("attribution extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("attribution extraction does not contain the current target source")
    local = {}
    for declaration in translated["fun_decls"]:
        if declaration is None or not declaration["item_meta"]["is_local"]:
            continue
        meta = declaration["item_meta"]
        helper = local_name(meta["name"])
        if (helper in local or meta["opacity"] != "Transparent"
                or meta["span"]["data"]["file_id"] != files[0]["id"]
                or not isinstance(declaration["body"], dict)
                or set(declaration["body"]) != {"Structured"}
                or not isinstance(declaration["body"]["Structured"], dict)):
            raise ValueError("missing or malformed attribution local function body")
        local[helper] = declaration
    if local.keys() != FUNCTIONS:
        raise ValueError("attribution local helper set differs")


def prepare_attribution_llbc(original: Path, destination: Path, repo: Path) -> None:
    if original.resolve() == destination.resolve():
        raise ValueError("source identity must retain original Charon bytes")
    source = target_source(repo)
    document = read_llbc(original)
    roots = discover_roots(repo)
    # A file root admits exactly this target file, never another test/module.
    roots[TARGET] = SourceRoot(source, SOURCE)
    canonical = canonicalize(document, repo, roots)
    check_target_document(canonical, source)
    destination.write_text(json.dumps(canonical, ensure_ascii=False, separators=(",", ":"),
                                     allow_nan=False) + "\n", encoding="utf-8")


def preamble(filename: str) -> str:
    category = "type" if filename == "Types.lean" else "function"
    imports = "import Aeneas\n"
    if filename == "Funs.lean":
        imports += "import Attribution.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [attribution]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace attribution\n\n")


def check_local_declarations(source: str, filename: str) -> str:
    """Admit exactly the local declarations; the source is kept byte for byte."""
    actual = declarations(source, scoped=True, namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected attribution declaration preamble")
    if actual.keys() != LOCAL[filename].keys():
        raise ValueError("unexpected attribution local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("attribution local declaration kind differs: " + name)
    return source
