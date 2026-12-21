#!/usr/bin/env python3
"""Check domain extractions against fresh, pinned Charon/Aeneas output."""

import argparse
import difflib
from dataclasses import dataclass
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from quote_identifiers import prepare
from reuse_count_declarations import check_external_template, reuse_count_declarations
from stock_sharing import check_external_types, check_type_bridge, reuse_correction_declarations
from delayed_evidence import prepare_pilot_llbc, reuse_stock_declarations
from attribution import check_local_declarations, prepare_attribution_llbc
from channel import prepare_channel_llbc, reuse_channel_declarations
from observer import check_local_declarations as check_observer_declarations, prepare_observer_llbc
from linked_stance import (check_local_declarations as check_linked_stance_declarations,
                           prepare_linked_stance_llbc)
from argument import check_local_declarations as check_argument_declarations, prepare_argument_llbc
from dokesis import check_local_declarations as check_dokesis_declarations, prepare_dokesis_llbc
from register import check_local_declarations as check_register_declarations, prepare_register_llbc
from readings import (FUNCTIONS as READING_FUNCTIONS, check_local_declarations as check_readings_declarations,
                      prepare_readings_llbc)
from lean_toolchain import AENEAS_COMMIT
from source_identity import prepare_llbc
from aeneas_derivative import check_binary as check_derivative_binary, check_source as check_derivative_source

PROOFS = Path(__file__).resolve().parent
REPO = PROOFS.parent
CHARON_COMMIT = "340b1af4df92608d0911fc2ba26eef3fd3a30ab4"
AENEAS_SHA256 = "7aeaec510f3a5406c75e42433184e14b1c9932332fd93ab58e6263132be5970f"
CHARON_SHA256 = "01fcfbd1992682f9630481f1197f347c9807dc0793002b6a6506754962ff4803"
CHARON_DRIVER_SHA256 = "e67ae13134fe4910773fad87282538addcb1bec62161fb32eb75a11beb0c832c"
CHARON_RUST = "nightly-2026-06-01"
ROOTS = tuple(
    "crate::ἦθος::ἐπικύρωσις::κανών::πυρήν::μέτρησις::_::" + name
    for name in ("προσάγειν", "κενή", "κύρωσις")
)
ROOTS += ("crate::ἦθος::ἐπικύρωσις::κανών::πυρήν::κρίσις",)
ROOTS += (
    "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::πύλη::λειτουργία",
    "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::πύλη::πρόοδος::τάξις",
    "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::λύσις",
    "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::γένεσις",
    "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::εἰσφορά",
    "crate::ἦθος::ἐπικύρωσις::κατάλογος::ἐξέτασις::μαρτυρία",
)


@dataclass(frozen=True)
class Extraction:
    name: str
    roots: tuple[str, ...]
    options: tuple[str, ...]
    outputs: tuple[str, ...]
    package: str = "ethos"
    namespace: str | None = None
    test_target: str | None = None


EXTRACTIONS = (
    Extraction("Count", ROOTS, (
        "--opaque", "minerva::metis::ideal",
        "--include", "minerva::kairos::stamp::Kairos",
        "--include", "core::option::_::ok_or",
        "--exclude", "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::εἰσφορά::_::εἰσφέρειν_μαρτυρίαν",
        "--exclude", "crate::ἦθος::ἐπικύρωσις::κατάλογος::ἐξέτασις::μαρτυρία::_::ἐξετάσαι",
        "--exclude", "crate::ἦθος::ἐπικύρωσις::κατάλογος::ἐξέτασις::μαρτυρία::_::ἐκ_μαρτυρίας",
    ), ("Types.lean", "Funs.lean", "TypesExternal_Template.lean", "FunsExternal_Template.lean")),
    Extraction("Correction", (
        "crate::ἦθος::φάσμα::διαγραφή::λεγόμενον::λέγονται_ἅμα",
        "crate::ἦθος::παιδεία::ἀποκάλυψις",
        "crate::ἦθος::φάσμα::κατάστασις::_::συντιθέναι",
        "crate::ἦθος::φάσμα::κατάστασις::_::ἐναντία",
        "crate::ἦθος::φάσμα::κατάλογος::_::πραγματοῦσθαι_κατὰ_ἦθος",
        "crate::ἦθος::ἕξις::ῥοπὴ_δικαιοσύνης::_::κατάστασις",
        "crate::ἦθος::παιδεία::σωφρονιστής::ἐπιλογή",
        "crate::ἦθος::νουθέτησις::ἕλξεις::_::προσθεῖναι",
        "crate::ἦθος::νουθέτησις::ἕλξεις::_::κατὰ_κατάλογον",
        "crate::ἦθος::νουθέτησις::ἀπόκρισις::_::δεχθεῖσα_ἕλξις",
        "crate::ἦθος::νουθέτησις::ἀπόκρισις::_::ἐλέγχεσθαι",
        "crate::ἦθος::νουθέτησις::ἀπόκρισις::_::ταὐτὸν_κατὰ_λεχθέν",
        "crate::ἦθος::νουθέτησις::ἀπόκρισις::_::μέρος",
        "crate::ἦθος::νουθέτησις::φάσεις::συλλέγειν_ἀποκρίσεις",
        "crate::ἦθος::νουθέτησις::φάσεις::_::προτεινόμενα",
        "crate::ἦθος::ἕξις::πράττων::πράττειν::ἀποδοχή::select_pull_source",
        "crate::ἦθος::ἕξις::πράττων::πράττειν::ἀποδοχή::adopt_from_candidates",
        "crate::ἦθος::πρᾶξις::δεδηλωμένον::permits_pull",
        "crate::ἦθος::πρᾶξις::δεδηλωμένον::_::aim",
        "crate::ἦθος::πρᾶξις::δεδηλωμένον::_::pull",
        "{impl core::iter::traits::iterator::Iterator for crate::ἦθος::νουθέτησις::προτεινόμενα::CandidateIterator}::next",
        "{impl core::iter::traits::iterator::Iterator for crate::ἦθος::νουθέτησις::προτεινόμενα::CandidateIterator}::size_hint",
        "crate::ἦθος::φάσμα::κατάλογος::_::catalogue_index",
        # The receiver resolves under νουθέτησις::φάσεις; its impl is named under
        # βούλευσις::ἀνάγνωσις. Match the method in both, without derived formatters.
        "crate::ἦθος::_::_::_::ἀναγινώσκειν",
    ) + tuple("crate::ἦθος::βούλευσις::βούλευμα::_::" + name for name in
              ("νέον", "μετὰ_ἕλξεως", "ἡγεμονικόν", "φάσματα", "καιρικόν", "ἕλξις")) + tuple(
        "crate::ἦθος::παιδεία::συμβουλή::_::" + name for name in
              ("νέα", "πράξας", "ἀρετή", "μνήμη", "αἰτία", "τέλος", "ἕλξις")), (
        # Strict trait roots resolve the methods; these retain them after Item
        # becomes a second generic, without selecting the unused Iterator record.
        "--start-from-if-exists", "crate::ἦθος::νουθέτησις::προτεινόμενα::_::next",
        "--start-from-if-exists", "crate::ἦθος::νουθέτησις::προτεινόμενα::_::size_hint",
        # The concrete override is rooted above; the unused default would create
        # an external-function template even though no dictionary or call uses it.
        "--exclude", "core::iter::traits::iterator::Iterator::size_hint",
        "--include", "core::option::_::branch",
        "--include", "core::option::_::from_residual",
        "--opaque", "crate::ἦθος::κοινωνία::πεπραγμένον::βεβαίωσις::ΒεβαιωμένονΠεπραγμένον",
        "--opaque", "crate::ἦθος::περί::πρᾶγμα::Περί",
        "--opaque", "crate::ἦθος::κοινωνία::χάριτες::Χάριτες",
        "--opaque", "crate::ἦθος::ἐπικύρωσις::ἐκκλησία::ἄφεσις::ἈφεθεῖσαΠρότασις",
        "--opaque", "crate::ἦθος::νουθέτησις::λόγος::Λόγος",
    ), ("Types.lean", "Funs.lean", "TypesExternal_Template.lean", "FunsExternal_Template.lean")),
    Extraction("Stock", ("crate::μηχανή::deliberation::πραγμάτωσις",), (
        "--include", "ethos",
        "--include", "core::option::_::branch",
        "--include", "core::option::_::from_residual",
        "--opaque", "ethos::ἦθος::κοινωνία::πεπραγμένον::βεβαίωσις::ΒεβαιωμένονΠεπραγμένον",
        "--opaque", "ethos::ἦθος::περί::πρᾶγμα::Περί",
        "--opaque", "ethos::ἦθος::κοινωνία::χάριτες::Χάριτες",
        "--opaque", "ethos::ἦθος::ἐπικύρωσις::ἐκκλησία::ἄφεσις::ἈφεθεῖσαΠρότασις",
        "--opaque", "ethos::ἦθος::νουθέτησις::λόγος::Λόγος",
    ), ("Types.lean", "Funs.lean", "TypesExternal_Template.lean"),
       package="ethos-infer", namespace="ethos"),
    Extraction("DelayedEvidence", tuple("delayed_evidence::" + name for name in
               ("initial", "consume", "query", "contains", "consume_sample", "forget_output",
                "regulate", "regulation_pull", "component", "family_initial", "family_update",
                "family_consume", "family_update_sample", "family_consume_sample", "family_nonempty",
                "family_current_possible", "identify", "family_current", "report_index",
                "report_at", "sample_index", "sample_at", "claim_holds", "successor_at",
                "claim_allowed", "terminal", "check_positive", "check_annotated", "check_trap",
                "standing")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="delayed_evidence"),
    Extraction("Attribution", tuple("attribution::" + name for name in
               ("insert", "merge", "conflict", "conflicts", "mint::examine", "mint::unsigned",
                "mint::mark", "mint::assessment", "valid", "closure", "in_stream", "superseded",
                "heads", "profile", "profile_join", "label", "mint::examine_standing",
                "mint::mark_standing", "mint::standing", "standing_superseded",
                "standing_heads", "held", "standing_label", "eligible", "legitimacy",
                "verify", "commit")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="attribution"),
    Extraction("Channel", tuple("channel::" + name for name in
               ("initial", "consume", "step", "update", "contains", "nonempty", "erase",
                "regulate", "issue", "microevent_index", "microevent_at")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="channel"),
    Extraction("Observer", tuple("observer::" + name for name in
               ("normalize", "add", "sub", "mul", "less", "clamp01", "defaults", "project",
                "realize", "step", "fold", "replay", "matches_history", "compatible",
                "current_estimate", "d1_starts", "d1_word", "d2_starts", "d2_word", "d2_lead",
                "d2_suffix", "erase", "live", "widen", "observe_record", "advise",
                "live_estimate", "projections", "advise_current", "unrestricted")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="observer"),
    Extraction("LinkedStance", tuple("linked_stance::" + name for name in
               ("ident", "verify", "deliver", "mint::empty", "mint::insert", "mint::slot",
                "admissible", "closure", "named", "heads", "linked_from", "withdrawn_from",
                "legacy_from", "effect", "later", "lww", "resolve", "ref_admissible",
                "ref_closure", "ref_named", "ref_heads", "first_wins", "view", "collisions",
                "affected", "admitted", "tops", "forked", "guarded", "positive")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="linked_stance"),
    Extraction("Argument", tuple("argument::" + name for name in
               ("minting::mint", "minting::entry", "insert", "validity", "eligibility",
                "dependence", "compile", "characteristic", "labeling", "rejected",
                "presentation", "raw_presentation", "status", "raw_status", "affected",
                "relabel", "certified")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="argument"),
    Extraction("Dokesis", tuple("dokesis::" + name for name in
               ("production", "seating::empty", "seating::seated", "seating::seat", "tally",
                "weighted", "all", "most", "reputable", "dokesis", "nonopposed", "compare")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="dokesis"),
    Extraction("Register", tuple("register::" + name for name in
               ("same", "prevails", "enactment::empty", "enactment::enact",
                "enactment::prevailing", "fold", "accord", "concord", "agree")),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="register"),
    Extraction("Readings", tuple("readings::" + name for name in sorted(READING_FUNCTIONS)),
               ("--include", "ethos"), ("Types.lean", "Funs.lean"),
               test_target="readings"),
)


def lane_key(lane: Extraction) -> str:
    """The `--lane` spelling: a test target by its Cargo name, else the lane."""
    return lane.test_target.replace("_", "-") if lane.test_target else lane.name.lower()


def read_command(*args: str | Path) -> str:
    return subprocess.check_output(args, text=True, cwd=REPO).strip()


def check_base_tools(source_built: bool) -> tuple[Path, Path]:
    root = os.environ.get("AENEAS_ROOT")
    if not root:
        raise ValueError("set AENEAS_ROOT to the pinned checkout; see proofs/README.adoc")
    aeneas_root = Path(root).resolve()
    charon_root = aeneas_root / "charon"
    for checkout, commit in ((aeneas_root, AENEAS_COMMIT), (charon_root, CHARON_COMMIT)):
        if read_command("git", "-C", checkout, "rev-parse", "HEAD") != commit:
            raise ValueError(f"{checkout}: expected commit {commit}")
        if read_command("git", "-C", checkout, "status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"{checkout}: tracked modifications")
    if (aeneas_root / "charon-pin").read_text().splitlines()[-1] != CHARON_COMMIT:
        raise ValueError("Aeneas charon-pin differs from the extraction pin")
    aeneas = aeneas_root / "bin" / "aeneas"
    charon = charon_root / "bin" / "charon"
    for binary, expected in ((aeneas, AENEAS_SHA256), (charon, CHARON_SHA256),
                             (charon_root / "bin" / "charon-driver", CHARON_DRIVER_SHA256)):
        digest = hashlib.sha256(binary.read_bytes()).hexdigest()
        print(f"{binary.name} sha256={digest}", flush=True)
        if not source_built and digest != expected:
            raise ValueError(f"{binary}: binary differs from pin; independent builds use --source-built")
    if read_command(charon, "toolchain-version") != CHARON_RUST:
        raise ValueError(f"Charon must use {CHARON_RUST}")
    return charon, aeneas


def check_tools(source_built: bool) -> tuple[Path, Path]:
    charon, aeneas = check_base_tools(source_built)
    if derivative := os.environ.get("ETHOS_AENEAS_ROOT"):
        derivative_root = Path(derivative).resolve()
        check_derivative_source(derivative_root, AENEAS_COMMIT, CHARON_COMMIT)
        aeneas = check_derivative_binary(derivative_root, source_built)
    return charon, aeneas


ITERATOR_SIZE_HINT_WARNING = (
    "When retrieving the builtin information for trait decl "
    "'core::iter::traits::iterator::Iterator', could not find the information for item "
    "'size_hint'. The model defined in the Lean library seems to be missing the corresponding field.\n"
    "Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 42:0-42:24\n"
    "Compiler source: extract/Extract.ml, line 2868"
)


def check_correction_diagnostics(diagnostics: str) -> None:
    normalized = re.sub(r"\x1b\[[0-9;]*m", "", diagnostics)
    if "\x1b" in normalized:
        raise ValueError("malformed Correction Aeneas diagnostics")
    warnings = []
    for record in re.split(r"(?m)(?=^\[)", normalized):
        if not record.strip():
            continue
        header, _, continuation = record.partition("\n")
        match = re.fullmatch(r"\[(Info|Warn|Error) *\] (.+)", header)
        if match is None:
            raise ValueError("malformed Correction Aeneas diagnostics")
        level, message = match.groups()
        if level == "Info":
            if continuation.strip():
                raise ValueError("malformed Correction Aeneas diagnostics")
        elif level == "Warn":
            warnings.append((message + "\n" + continuation).rstrip("\n"))
        else:
            raise ValueError("unexpected Correction Aeneas error diagnostic")
    if warnings != [ITERATOR_SIZE_HINT_WARNING]:
        raise ValueError("unexpected Correction Aeneas warning diagnostics")


def run_aeneas(aeneas: Path, llbc: Path, generated: Path, lane: Extraction) -> None:
    command = [str(aeneas), "-backend", "lean", "-split-files"]
    if lane.namespace:
        command += ["-namespace", lane.namespace]
    if lane.name != "Correction":
        command.append("-warnings-as-errors")
    command += ["-abort-on-error", "-no-progress-bar", "-dest", str(generated), str(llbc)]
    if lane.name == "Correction":
        # Extract.ml:2828-2877 registers an unused builtin field name. The real
        # next/size_hint bodies are extracted; no Iterator dictionary is emitted.
        result = subprocess.run(command, cwd=REPO, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        sys.stdout.write(result.stdout)
        sys.stdout.flush()
        result.check_returncode()
        check_correction_diagnostics(result.stdout)
    else:
        subprocess.run(command, check=True, cwd=REPO)


def regenerate(charon: Path, aeneas: Path, scratch: Path, lane: Extraction,
               count_raw: dict[str, bytes] | None = None,
               correction_raw: dict[str, bytes] | None = None,
               stock_raw: dict[str, bytes] | None = None) -> dict[Path, bytes]:
    stem = lane.name if lane.test_target else lane.name.lower()
    llbc = scratch / (stem + ".llbc")
    charon_llbc = scratch / (lane.name.lower() + ".charon.llbc")
    destination = PROOFS / "EthosExtract" / lane.name
    if lane.name == "Stock":
        check_type_bridge((destination / "TypesExternal.lean").read_bytes())
    generated = scratch / "Generated"
    generated.mkdir()
    env = os.environ.copy()
    for variable in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"):
        env[variable] = ""
    env.setdefault("CARGO_TARGET_DIR", str(PROOFS / ".lake" / "charon-target"))
    command = [str(charon), "cargo", "--preset=aeneas", "--error-on-warnings", "--abort-on-error"]
    for root in lane.roots:
        # Cargo rebuilds the package library as primary before the test target.
        # The target guard below requires the exact crate and all helper bodies.
        command += ["--start-from-if-exists" if lane.test_target else "--start-from", root]
    command += lane.options
    command += ["--dest-file", str(charon_llbc), "--", "--manifest-path", str(REPO / "Cargo.toml"),
                "-p", lane.package]
    command += ["--test", lane.test_target] if lane.test_target else ["--lib"]
    command += ["--no-default-features", "--locked"]
    subprocess.run(command, check=True, cwd=REPO, env=env)
    # Each private test target has its own closed guard; production lanes share one.
    if lane.test_target == "attribution":
        prepare_attribution_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "channel":
        prepare_channel_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "delayed_evidence":
        prepare_pilot_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "observer":
        prepare_observer_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "linked_stance":
        prepare_linked_stance_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "argument":
        prepare_argument_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "dokesis":
        prepare_dokesis_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "register":
        prepare_register_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target == "readings":
        prepare_readings_llbc(charon_llbc, llbc, REPO)
    elif lane.test_target:
        raise ValueError("no closed guard for test target " + lane.test_target)
    else:
        prepare_llbc(charon_llbc, llbc, REPO)
    run_aeneas(aeneas, llbc, generated, lane)
    if {p.name for p in generated.iterdir()} != set(lane.outputs):
        raise ValueError("unexpected generated file set; review the reached boundary")
    outputs = {}
    def count_reference(name: str) -> str:
        # All-lane runs compare against the Count bytes about to be adopted.
        # Correction-only runs retain the existing tracked Count owner.
        if count_raw is not None:
            if name not in count_raw:
                raise ValueError(f"missing fresh Count reference: {name}")
            return count_raw[name].decode("utf-8", errors="strict")
        return (PROOFS / "EthosExtract/Count/raw" / name).read_text(encoding="utf-8")

    def correction_reference(name: str) -> str:
        # Stock shares only after checking fresh Correction in all-lane runs.
        # A Stock-only check uses the currently tracked owner declarations.
        if correction_raw is not None:
            if name not in correction_raw:
                raise ValueError(f"missing fresh Correction reference: {name}")
            return correction_raw[name].decode("utf-8", errors="strict")
        return (PROOFS / "EthosExtract/Correction/raw" / name).read_text(encoding="utf-8")

    def stock_reference(name: str) -> str:
        if stock_raw is not None:
            if name not in stock_raw:
                raise ValueError(f"missing fresh Stock reference: {name}")
            return stock_raw[name].decode("utf-8", errors="strict")
        return (PROOFS / "EthosExtract/Stock/raw" / name).read_text(encoding="utf-8")

    for name in lane.outputs:
        raw = (generated / name).read_bytes()
        source = raw.decode("utf-8", errors="strict")
        if name.endswith("_Template.lean"):
            raw = raw.rstrip(b"\n") + b"\n"
        outputs[destination / "raw" / name] = raw
        if lane.name == "Correction" and name == "FunsExternal_Template.lean":
            check_external_template(source, count_reference(name))
        if lane.name == "Stock" and name == "TypesExternal_Template.lean":
            check_external_types(source)
        if name in ("Types.lean", "Funs.lean"):
            if lane.name == "Correction":
                source = reuse_count_declarations(source, count_reference(name), name)
            elif lane.name == "Stock":
                source = reuse_correction_declarations(source, correction_reference(name), name)
            elif lane.name == "DelayedEvidence":
                source = reuse_stock_declarations(source, stock_reference(name), name)
            elif lane.name == "Attribution":
                source = check_local_declarations(source, name)
            elif lane.name == "Channel":
                source = reuse_channel_declarations(source, stock_reference(name), name)
            elif lane.name == "Observer":
                source = check_observer_declarations(source, name)
            elif lane.name == "LinkedStance":
                source = check_linked_stance_declarations(source, name)
            elif lane.name == "Argument":
                source = check_argument_declarations(source, name)
            elif lane.name == "Dokesis":
                source = check_dokesis_declarations(source, name)
            elif lane.name == "Register":
                source = check_register_declarations(source, name)
            elif lane.name == "Readings":
                source = check_readings_declarations(source, name)
            outputs[destination / name] = prepare(source).encode("utf-8")
    return outputs


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--write", action="store_true", help="adopt regenerated files after a reviewed source/pin change")
    modes.add_argument("--source-built", action="store_true", help="check output identity with independently built pinned tools")
    parser.add_argument("--lane", choices=("all", "count", "correction", "stock", "delayed-evidence",
                                             "attribution", "channel", "observer",
                                             "linked-stance", "argument", "dokesis",
                                             "register", "readings"),
                        default="all",
                        help="select one extraction; verification checks all by default")
    args = parser.parse_args()
    if args.lane != "count" and not os.environ.get("ETHOS_AENEAS_ROOT"):
        raise ValueError("Correction, Stock, DelayedEvidence, Attribution, Channel, Observer, LinkedStance, Argument, Dokesis, Register and Readings require ETHOS_AENEAS_ROOT for Unicode-safe binders; "
                         "build the exact derivative described in proofs/README.adoc")
    charon, aeneas = check_tools(args.source_built)
    lanes = [lane for lane in EXTRACTIONS if args.lane in ("all", lane_key(lane))]
    with tempfile.TemporaryDirectory(prefix="ethos-extract-") as directory:
        outputs = {}
        count_raw = None
        correction_raw = None
        stock_raw = None
        for lane in lanes:
            scratch = Path(directory) / lane.name
            scratch.mkdir()
            regenerated = regenerate(charon, aeneas, scratch, lane, count_raw, correction_raw, stock_raw)
            outputs.update(regenerated)
            if lane.name == "Count":
                count_raw = {path.name: data for path, data in regenerated.items()
                             if path.parent == PROOFS / "EthosExtract/Count/raw"}
            elif lane.name == "Correction":
                correction_raw = {path.name: data for path, data in regenerated.items()
                                  if path.parent == PROOFS / "EthosExtract/Correction/raw"}
            elif lane.name == "Stock":
                stock_raw = {path.name: data for path, data in regenerated.items()
                             if path.parent == PROOFS / "EthosExtract/Stock/raw"}
        drift = False
        for path, expected in outputs.items():
            if args.write:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(expected)
            elif not path.exists() or path.read_bytes() != expected:
                drift = True
                previous = path.read_text(encoding="utf-8") if path.exists() else ""
                sys.stderr.writelines(difflib.unified_diff(
                    previous.splitlines(keepends=True), expected.decode("utf-8").splitlines(keepends=True),
                    fromfile=str(path.relative_to(REPO)), tofile="fresh/" + path.name))
        if drift:
            raise ValueError("extraction drift; review source and models before using --write")
    action = "adopted" if args.write else "matches tracked outputs"
    print(f"Extraction {action}: {len(lanes)} lanes, {len(outputs)} files.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"error: {error}")
