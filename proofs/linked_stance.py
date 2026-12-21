"""Closed provenance and declarations for the private linked-stance test target.

The fifth private Cargo test target and the eighth extraction lane (RQ30). The
crate is bound to Cargo's actual target and its one source file; the `#[path]`
scenario module is `cfg(test)` and never reached. No production declaration is
reached from its roots, so nothing is shared: the generated files keep only the
local declarations named here. The one nested module, `mint`, holds the store's
private slots and its single inserting site, keyed by the body in canonical
order (RQ45 §4.2) with the identifier derived (`view`, `digest`); the record's
witness enters only `key_of`, the rejected identities' key.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import declarations
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "linked_stance"
SOURCE = PurePosixPath("crates/ethos/tests/linked_stance.rs")
MINT = "mint"
HELPERS = frozenset(("is_first", "is_legacy", "is_retract", "in_domain", "class_of", "first_ident",
                     "chain_ident", "stray_ident", "successor_ident", "ident", "verify", "deliver",
                     "same_operation", "ready", "links", "admissible",
                     "round_from", "round", "same_table", "iterate", "closure", "in_scope",
                     "names_at", "named", "head_at", "heads_from", "heads", "linked_at",
                     "linked_from", "withdrawn_at", "withdrawn_from", "legacy_at",
                     "legacy_from", "effect", "priority", "later", "counts", "replaces", "lww_from",
                     "lww", "verified", "key_of", "vertex_from", "vertex", "resolve", "ref_links",
                     "ref_admissible", "ref_round_from", "ref_round", "ref_iterate", "ref_closure",
                     "ref_names_at", "ref_named", "ref_head_at", "ref_heads_from", "ref_heads",
                     "same_context", "same_body", "context_tag", "context_less", "less", "lookup",
                     "first_wins", "view_from", "view", "digest", "clash", "clash_from",
                     "collisions_from", "collisions", "touches", "touches_from", "affected",
                     "parent_at", "parent_from", "admits", "admit_from", "admit_round",
                     "admit_iterate", "admitted", "child_at", "child_from", "top_at", "tops_from",
                     "tops", "member_at", "member_from", "same_parent", "siblings", "sibling_from",
                     "fork_from", "forked", "prior_at", "prior_from", "legacy_rule", "first_from",
                     "any_from", "outcome_of", "guarded", "positive"))
MINTED = frozenset(("empty", "holds_from", "position_from", "place_from", "insert", "slot"))
FUNCTIONS = HELPERS | frozenset(MINT + "." + name for name in MINTED)
LOCAL = {
    "Types.lean": {"Operation": "inductive", "Context": "inductive", "Body": "structure",
                   "Record": "structure", "Stance": "structure", "Defect": "inductive",
                   "Entry": "inductive", "Outcome": "inductive", "Log": "structure", "Naming": "inductive",
                   "mint.Store": "structure", "View": "structure", "Digest": "inductive",
                   "Cause": "inductive", "Guarded": "inductive"},
    "Funs.lean": dict.fromkeys(FUNCTIONS, "def"),
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("linked-stance target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("linked-stance Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("linked-stance Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("linked-stance Cargo test target differs")
    return expected


def local_name(name: list) -> str:
    """`[target, helper]`, or `[target, mint, helper]` for the minting module."""
    if (len(name) not in (2, 3) or name[0] != {"Ident": [TARGET, 0]}
            or any(set(part) != {"Ident"} or len(part["Ident"]) != 2 or part["Ident"][1] != 0
                   for part in name[1:])):
        raise ValueError("unexpected linked-stance local function identity")
    if len(name) == 3:
        if name[1]["Ident"][0] != MINT or name[2]["Ident"][0] not in MINTED:
            raise ValueError("unexpected linked-stance local function identity")
        return MINT + "." + name[2]["Ident"][0]
    if name[1]["Ident"][0] not in HELPERS:
        raise ValueError("unexpected linked-stance local function identity")
    return name[1]["Ident"][0]


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("linked-stance extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("linked-stance extraction does not contain the current target source")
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
            raise ValueError("missing or malformed linked-stance local function body")
        local[helper] = declaration
    if local.keys() != FUNCTIONS:
        raise ValueError("linked-stance local helper set differs")


def prepare_linked_stance_llbc(original: Path, destination: Path, repo: Path) -> None:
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
        imports += "import LinkedStance.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [linked_stance]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace linked_stance\n\n")


def check_local_declarations(source: str, filename: str) -> str:
    """Admit exactly the local declarations; the source is kept byte for byte."""
    actual = declarations(source, scoped=True, namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected linked-stance declaration preamble")
    if actual.keys() != LOCAL[filename].keys():
        raise ValueError("unexpected linked-stance local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("linked-stance local declaration kind differs: " + name)
    return source
