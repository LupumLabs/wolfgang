"""Closed provenance and declarations for the private exact-observer test target.

The fourth private Cargo test target and the seventh extraction lane. The crate
is bound to Cargo's actual target and its one source file; `#[path]` test
modules are `cfg(test)` and never reached. No production declaration is reached
from its roots, so nothing is shared: the generated files keep only the local
declarations named here.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import declarations
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "observer"
SOURCE = PurePosixPath("crates/ethos/tests/observer.rs")
HELPERS = frozenset(("ratio", "integer", "gcd", "magnitude", "normalize", "add", "sub", "mul",
                     "less", "clamp01", "defaults", "target", "weight_value", "project",
                     "compose", "pulled", "realize", "same_position", "rate", "share", "gain",
                     "toward", "step", "fold_from", "fold", "replay_from", "replay", "agrees",
                     "matches_history", "compatible_from", "compatible", "estimate_from",
                     "current_estimate", "unpulled", "pad", "d1_starts", "d1_word", "d2_starts",
                     "d2_cycle", "d2_word", "d2_lead", "d2_suffix", "act_of", "erase_from",
                     "erase", "admitted", "live_from", "live", "empty", "same_ratio",
                     "same_pair", "contains_from", "insert", "enabled", "hidden_successor",
                     "hidden_from", "merge_from", "widen_from", "widen", "observe_from",
                     "observe", "observe_record_from", "observe_record", "intended",
                     "contrary", "disclose", "disclosure_from", "advise", "live_estimate",
                     "projections_from", "projections", "singleton", "against",
                     "advise_current", "category", "unmarked", "unrestricted_after",
                     "occupied", "unrestricted_step", "unrestricted_live",
                     "least_firmness_from", "unrestricted_from", "unrestricted"))
LOCAL = {
    "Types.lean": {"Ratio": "structure", "Position": "inductive", "Direction": "inductive",
                   "Weight": "inductive", "Pair": "structure", "Act": "structure",
                   "Curve": "structure", "Command": "structure", "Word": "structure",
                   "Replay": "structure", "Event": "inductive", "History": "structure",
                   "Candidates": "structure", "Projections": "structure",
                   "Counsel": "inductive", "Category": "inductive",
                   "Envelope": "structure"},
    "Funs.lean": dict.fromkeys(HELPERS, "def"),
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("observer target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("observer Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("observer Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("observer Cargo test target differs")
    return expected


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("observer extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("observer extraction does not contain the current target source")
    local = {}
    for declaration in translated["fun_decls"]:
        if declaration is None or not declaration["item_meta"]["is_local"]:
            continue
        meta = declaration["item_meta"]
        name = meta["name"]
        if (len(name) != 2 or name[0] != {"Ident": [TARGET, 0]}
                or set(name[1]) != {"Ident"} or len(name[1]["Ident"]) != 2
                or name[1]["Ident"][1] != 0):
            raise ValueError("unexpected observer local function identity")
        helper = name[1]["Ident"][0]
        if (helper in local or meta["opacity"] != "Transparent"
                or meta["span"]["data"]["file_id"] != files[0]["id"]
                or not isinstance(declaration["body"], dict)
                or set(declaration["body"]) != {"Structured"}
                or not isinstance(declaration["body"]["Structured"], dict)):
            raise ValueError("missing or malformed observer local function body")
        local[helper] = declaration
    if local.keys() != HELPERS:
        raise ValueError("observer local helper set differs")


def prepare_observer_llbc(original: Path, destination: Path, repo: Path) -> None:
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
        imports += "import Observer.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [observer]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace observer\n\n")


def check_local_declarations(source: str, filename: str) -> str:
    """Admit exactly the local declarations; the source is kept byte for byte."""
    actual = declarations(source, scoped=True, namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected observer declaration preamble")
    if actual.keys() != LOCAL[filename].keys():
        raise ValueError("unexpected observer local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("observer local declaration kind differs: " + name)
    return source
