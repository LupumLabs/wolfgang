"""Closed provenance and declaration reuse for the private channel test target.

The third private Cargo test target, after delayed evidence and attribution,
and the sixth extraction lane. The crate is bound to Cargo's actual target and
its one source file; `#[path]` test modules are `cfg(test)` and never reached.
Shared production declarations are removed only after complete equality with
the foreign-MIR Stock owner, as for the channel target.
"""

import json
from pathlib import Path, PurePosixPath
import subprocess

from reuse_count_declarations import matching_shared
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc
from stock_sharing import parts

TARGET = "channel"
SOURCE = PurePosixPath("crates/ethos/tests/channel.rs")
HELPERS = frozenset(("command_deadline", "report_deadline", "member", "plant_contains",
                     "current_possible", "plant_nonempty", "stratum", "contains", "nonempty",
                     "constant_row", "empty_plant", "initial", "realize", "model_admits",
                     "same_pull", "same_stage", "same_pending", "same_phase", "same_state",
                     "same_hidden", "sampled", "advance", "applies", "step", "carried",
                     "successor", "update_row", "update_plant", "update", "consume", "erase",
                     "fits", "uniform", "permitted", "regulate", "issue", "microevent_index",
                     "received", "microevent_at"))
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
    "Types.lean": {"Law": "inductive", "Sampling": "inductive", "State": "structure",
                   "Sample": "structure", "Microevent": "inductive", "Phase": "inductive",
                   "Hidden": "structure", "Channel": "structure", "LeanSet": "structure",
                   "Plant": "structure", "Belief": "structure", "Session": "structure",
                   "Report": "structure", "Ledger": "structure", "Choice": "inductive"},
    "Funs.lean": {**dict.fromkeys(HELPERS, "def"),
                  STATE + ".Insts.CoreCmpPartialEqἨθικὴΚατάστασις.eq": "def"},
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Accept only the declared ethos integration target at its exact source."""
    roots = discover_roots(repo)
    expected = (repo / SOURCE).resolve(strict=True)
    if not expected.is_file() or not expected.is_relative_to(roots["ethos"].physical):
        raise ValueError("channel target source escapes the declared ethos root")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo.resolve(strict=True):
        raise ValueError("channel Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True)
                == roots["ethos"].physical / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("channel Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("channel Cargo test target differs")
    return expected


def check_target_document(document: dict, source: Path) -> None:
    """Conditional roots must still produce every actual local helper body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("channel extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_text(encoding="utf-8"):
        raise ValueError("channel extraction does not contain the current target source")
    local = {}
    for declaration in translated["fun_decls"]:
        if declaration is None or not declaration["item_meta"]["is_local"]:
            continue
        meta = declaration["item_meta"]
        name = meta["name"]
        if (len(name) != 2 or name[0] != {"Ident": [TARGET, 0]}
                or set(name[1]) != {"Ident"} or len(name[1]["Ident"]) != 2
                or name[1]["Ident"][1] != 0):
            raise ValueError("unexpected channel local function identity")
        helper = name[1]["Ident"][0]
        if (helper in local or meta["opacity"] != "Transparent"
                or meta["span"]["data"]["file_id"] != files[0]["id"]
                or not isinstance(declaration["body"], dict)
                or set(declaration["body"]) != {"Structured"}
                or not isinstance(declaration["body"]["Structured"], dict)):
            raise ValueError("missing or malformed channel local function body")
        local[helper] = declaration
    if local.keys() != HELPERS:
        raise ValueError("channel local helper set differs")


def prepare_channel_llbc(original: Path, destination: Path, repo: Path) -> None:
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
        imports += "import Channel.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [channel]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            "set_option maxRecDepth 2048\n\nnamespace channel\n\n")


def reuse_channel_declarations(source: str, owner: str, filename: str) -> str:
    """Reuse the closed, exact shared owner declarations; retain all local code."""
    actual = matching_shared(source, owner, SHARED[filename], scoped=True, source_namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected channel declaration preamble")
    if actual.keys() != SHARED[filename] | LOCAL[filename].keys():
        raise ValueError("unexpected channel shared/local declaration set")
    for name, kind in LOCAL[filename].items():
        if parts(actual[name])[0] != kind:
            raise ValueError("channel local declaration kind differs: " + name)
    for item in sorted((actual[name] for name in SHARED[filename]), key=lambda item: item.start, reverse=True):
        source = source[:item.start] + source[item.end:]
    anchor = "import Aeneas\n" if filename == "Types.lean" else "import Channel.Types\n"
    imported = "Correction.Types" if filename == "Types.lean" else "Correction.Funs"
    return source.replace(anchor, anchor + "import " + imported + "\n", 1)
