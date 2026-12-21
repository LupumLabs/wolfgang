"""Closed provenance and declarations for the private argument test target.

The sixth private Cargo test target and the ninth extraction lane (RQ34). The
crate is bound to Cargo's actual target and its one source file; `#[path]`
test modules are `cfg(test)` and never reached. No production declaration is
reached from its roots, so nothing is shared: the generated files keep only
the local declarations named here. The one nested module, `minting`, holds the
single constructor site of a record admitted to the docket.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import declarations
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "argument"
SOURCE = PurePosixPath("crates/ethos/tests/argument.rs")
MINT = "minting"
HELPERS = frozenset(("arity", "subarguments", "padded", "finding_formed", "premises_padded",
                     "support_padded", "argument_formed", "well_formed", "seal_of",
                     "merge_entry", "insert", "ready", "same_requisite", "found", "discharges",
                     "holds", "upholds", "nonadherence_holds", "abandonment_holds",
                     "weakness_holds", "excuse_holds", "scheme_holds", "rests_on",
                     "finding_admissible", "argument_admissible", "admissible", "round_from",
                     "round", "same_table", "iterate", "validity", "carried", "eligible_at",
                     "eligible_from", "eligible_iterate", "eligibility", "marked",
                     "rest_marked", "premise_marked", "support_marked", "argument_marked",
                     "depends_at", "depends_from", "depends_iterate", "dependence", "fits",
                     "compiles", "spread_from", "compile_from", "compile", "beaten",
                     "defended", "beaten_from", "accept_from", "characteristic",
                     "labeling_iterate", "labeling", "rejected_from", "rejected",
                     "same_scheme", "candidate", "any_candidate", "accepted_candidate",
                     "attacked", "attacked_candidate", "presentation", "raw_presentation",
                     "status", "raw_status", "gained", "seed_at", "seeds_from", "reach_at",
                     "reach_from", "reach_iterate", "affected", "retained_from", "relabel",
                     "earlier", "pointed", "answered", "bounded", "obligation",
                     "certified_from", "certified"))
MINTED = frozenset(("mint", "entry"))
FUNCTIONS = HELPERS | frozenset(MINT + "." + name for name in MINTED)
LOCAL = {
    "Types.lean": {"Scheme": "inductive", "Requisite": "inductive", "Form": "inductive",
                   "Thrust": "inductive", "Burden": "inductive", "Finding": "structure",
                   "Argument": "structure", "Attack": "structure", "Entry": "inductive",
                   "Docket": "structure", "Query": "structure", "Shown": "inductive",
                   "minting.Minted": "def", "Mark": "inductive", "Proof": "structure"},
    "Funs.lean": dict.fromkeys(FUNCTIONS, "def"),
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("argument target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("argument Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("argument Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("argument Cargo test target differs")
    return expected


def local_name(name: list) -> str:
    """`[target, helper]`, or `[target, minting, helper]` for the minting module."""
    if (len(name) not in (2, 3) or name[0] != {"Ident": [TARGET, 0]}
            or any(set(part) != {"Ident"} or len(part["Ident"]) != 2 or part["Ident"][1] != 0
                   for part in name[1:])):
        raise ValueError("unexpected argument local function identity")
    if len(name) == 3:
        if name[1]["Ident"][0] != MINT or name[2]["Ident"][0] not in MINTED:
            raise ValueError("unexpected argument local function identity")
        return MINT + "." + name[2]["Ident"][0]
    if name[1]["Ident"][0] not in HELPERS:
        raise ValueError("unexpected argument local function identity")
    return name[1]["Ident"][0]


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("argument extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("argument extraction does not contain the current target source")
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
            raise ValueError("missing or malformed argument local function body")
        local[helper] = declaration
    if local.keys() != FUNCTIONS:
        raise ValueError("argument local helper set differs")


def prepare_argument_llbc(original: Path, destination: Path, repo: Path) -> None:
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
        imports += "import Argument.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [argument]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace argument\n\n")


def check_local_declarations(source: str, filename: str) -> str:
    """Admit exactly the local declarations; the source is kept byte for byte."""
    actual = declarations(source, scoped=True, namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected argument declaration preamble")
    if actual.keys() != LOCAL[filename].keys():
        raise ValueError("unexpected argument local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("argument local declaration kind differs: " + name)
    return source
