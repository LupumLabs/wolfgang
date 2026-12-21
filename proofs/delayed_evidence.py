"""Closed provenance and declaration reuse for the private Cargo test pilot.

The test crate is bound to Cargo's actual target and its one source file. The
existing filename canonicalizer remains unchanged. Shared production declarations
are removed only after complete equality with the foreign-MIR Stock owner; that
lane already checks their correspondence with the canonical Correction owner.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import matching_shared
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "delayed_evidence"
SOURCE = PurePosixPath("crates/ethos/tests/delayed_evidence.rs")
HELPERS = frozenset(("member", "contains", "current_possible", "nonempty", "constant_row",
                     "initial", "realize", "model_admits", "transition", "successor",
                     "update_row", "update", "consume", "witness", "query", "union_row",
                     "union_belief", "forget_output", "update_sample", "consume_sample"))
HELPERS |= frozenset(("regulate", "regulation_pull"))
HELPERS |= frozenset(("component", "family_initial", "family_update", "family_consume",
                      "family_update_sample", "family_consume_sample", "family_nonempty",
                      "family_current_possible", "identify", "family_current"))
HELPERS |= frozenset(("alphabet_report", "report_index", "report_at", "sample_index",
                      "sample_at", "same_model", "claim_holds", "same_set", "same_belief",
                      "same_family", "successor_at"))
HELPERS |= frozenset(("claim_allowed", "terminal", "reached", "permitted", "width",
                      "canonical_claim", "slots_bounded", "validate", "all_absent", "branch",
                      "forward", "highest", "backward", "check", "check_positive",
                      "check_annotated", "trap_cell", "trap_rows", "check_trap", "standing"))
STATE = "ethos.ἦθος.φάσμα.κατάστασις.ἨθικὴΚατάστασις"
SPECTRUM = "ethos.ἦθος.φάσμα.κατάλογος.ἨθικὸνΦάσμα"
TRIAD = "ethos.ἦθος.φάσμα.κατάλογος.Τριάς"
PULL = "ethos.ἦθος.φάσμα.ἕλξις.Ἕλξις"
SHARED = {
    "Types.lean": frozenset((STATE, SPECTRUM, TRIAD, PULL)),
    "Funs.lean": frozenset((TRIAD + ".θέσεις", TRIAD + ".κατὰ_κατάστασιν",
                             SPECTRUM + ".Insts.CoreCmpPartialEqἨθικὸνΦάσμα.eq",
                             SPECTRUM + ".κατάστασις", STATE + ".συντιθέναι",
                             SPECTRUM + ".πραγματοῦσθαι_κατὰ_ἦθος", PULL + ".κατάστασις")),
}
LOCAL = {
    "Types.lean": {"Model": "inductive", "Stage": "inductive", "State": "structure",
                   "LeanSet": "structure", "Belief": "structure", "Report": "structure",
                   "Session": "structure", "Assessment": "inductive", "Sample": "structure",
                   "Regulation": "inductive", "Family": "structure", "Inquiry": "structure",
                   "Identification": "inductive", "Claim": "inductive", "Interface": "inductive",
                   "Goal": "inductive", "Context": "structure", "Sharing": "inductive",
                   "Kind": "inductive", "Node": "structure", "Certificate": "structure",
                   "Scratch": "structure", "Verdict": "inductive", "Step": "inductive",
                   "TrapRow": "structure", "Trap": "structure", "TrapVerdict": "inductive",
                   "Standing": "inductive"},
    "Funs.lean": {**dict.fromkeys(HELPERS, "def"),
                  SPECTRUM + ".Insts.CoreCmpPartialEqἨθικὸνΦάσμα": "impl_def",
                  STATE + ".Insts.CoreCmpPartialEqἨθικὴΚατάστασις.eq": "def"},
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("delayed-evidence target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("delayed-evidence Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("delayed-evidence Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("delayed-evidence Cargo test target differs")
    return expected


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("delayed-evidence extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("delayed-evidence extraction does not contain the current target source")
    local = {}
    for declaration in translated["fun_decls"]:
        if declaration is None or not declaration["item_meta"]["is_local"]:
            continue
        meta = declaration["item_meta"]
        name = meta["name"]
        if (len(name) != 2 or name[0] != {"Ident": [TARGET, 0]}
                or set(name[1]) != {"Ident"} or len(name[1]["Ident"]) != 2
                or name[1]["Ident"][1] != 0):
            raise ValueError("unexpected delayed-evidence local function identity")
        helper = name[1]["Ident"][0]
        if (helper in local or meta["opacity"] != "Transparent"
                or meta["span"]["data"]["file_id"] != files[0]["id"]
                or not isinstance(declaration["body"], dict)
                or set(declaration["body"]) != {"Structured"}
                or not isinstance(declaration["body"]["Structured"], dict)):
            raise ValueError("missing or malformed delayed-evidence local function body")
        local[helper] = declaration
    if local.keys() != HELPERS:
        raise ValueError("delayed-evidence local helper set differs")


def prepare_pilot_llbc(original: Path, destination: Path, repo: Path) -> None:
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
        imports += "import DelayedEvidence.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [delayed_evidence]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace delayed_evidence\n\n")


def reuse_stock_declarations(source: str, owner: str, filename: str) -> str:
    """Reuse the closed, exact shared owner declarations; retain all local code."""
    actual = matching_shared(source, owner, SHARED[filename], scoped=True, source_namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected delayed-evidence declaration preamble")
    if actual.keys() != SHARED[filename] | LOCAL[filename].keys():
        raise ValueError("unexpected delayed-evidence shared/local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("delayed-evidence local declaration kind differs: " + name)
    for item in sorted((actual[name] for name in SHARED[filename]), key=lambda item: item.start, reverse=True):
        source = source[:item.start] + source[item.end:]
    anchor = "import Aeneas\n" if filename == "Types.lean" else "import DelayedEvidence.Types\n"
    imported = "Correction.Types" if filename == "Types.lean" else "Correction.Funs"
    return source.replace(anchor, anchor + "import " + imported + "\n", 1)
