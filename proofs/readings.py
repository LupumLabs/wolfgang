"""Closed provenance and declarations for the private readings test target."""

import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import tempfile

from lean_toolchain import TOOLCHAIN
from reuse_count_declarations import declarations
from source_identity import SourceRoot, canonicalize, discover_roots, read_llbc

SYNTAX_CHECKER = Path(__file__).resolve().with_name("readings_syntax.lean")

TARGET = "readings"
SOURCE = PurePosixPath("crates/ethos/tests/readings.rs")
FUNCTIONS = (
    "same_scope", "same_proposition", "fact_evidence", "merge_evidence", "conjunct", "gloss",
    "assess_courage", "assess_requital", "assess_equity", "assess_shared_life",
    "cohort_overlap", "attainable_overlap",
    "display_row", "display_cell", "display_edge", "display_cell_fits", "display_row_fits",
    "display_ranking_fits", "display_cycle_valid",
    "honour_exceeds", "honour_benchmarks_agree", "honour_erasure_conflicts",
    "quota_share", "quota_totals", "quota_same_recipient", "quota_share_fits", "quota_short",
    "quota_valid", "quota_increment_valid", "quota_obstruction_valid",
    "resource_replay", "resource_summary", "resource_summary_replay", "resource_replay_equivalent",
    "scene_alternative_defense", "merge_scene_defenses", "scene_defense",
    "deletion_square_balanced", "fit_scene_contributions",
    "analogy_object_eq", "analogy_row_contains", "analogy_related", "analogy_image",
    "analogy_map_preserves", "find_analogy_map",
    "selected_refusals", "sole_refusals", "analyze_concessions",
    "restrict_verdict_changes", "find_verdict_cycle", "assess_verdict_changes",
    "report_differences", "report_fault_mask", "find_report_fault",
    "joint_observation_with", "assess_reports", "find_joint_observation",
    "listening_pair_bit", "listening_pair_image", "listening_pair_mask",
    "listening_live", "assess_listening_delay",
    "warning_contains", "warning_distinguishes", "smallest_warning_witness",
    "five_vote_errors",
    "exchange_ratio_le", "read_exchange_quote", "intersect_exchange_ranges", "assess_exchange",
    "matched_response_agrees", "fit_matched_responses",
    "response_at", "pair_wins", "probe_resolves_pair", "advance_pair_wins",
    "probe_resolves_three", "assess_probes",
    "corrective_direction", "corrective_distance", "assess_correction",
    "appraisal_fits", "appraisal_step", "assess_appraisal", "appraisal_limits",
    "propagate_order", "cut_conflicts", "observe_order", "include_route", "assess_step",
    "include_starter", "starter_masks", "first_under",
    "assess_link", "count_pair", "audit_exchange",
)
LOCAL = {
    "Types.lean": {
        **dict.fromkeys(("Scope", "FactReport", "Evidence", "AvowalReport", "CourageAssessment",
                         "RequitalAssessment", "EquityAssessment", "SharedLifeAssessment",
                         "MarginalCounts", "OverlapInterval", "FitJudgment", "OccasionJudgments",
                         "DisplayJudgments", "DisplayRanks", "OccasionThresholds",
                         "HonourBenchmarks", "HonourComparison", "QuotaShare", "QuotaAllocation",
                         "QuotaTotals", "ResourceStep", "ResourcePlan", "ResourceSummary",
                         "SceneAlternative", "SceneAlternatives", "SceneDeletionTable",
                         "SceneContributions", "AnalogyPair", "AnalogyDescription", "AnalogyScope",
                         "AnalogyMap", "ConcessionWorlds", "ConcessionBundle",
                         "RestatementMismatch", "ConcessionWitnesses", "VerdictChanges",
                         "VerdictTotals", "ReportSources", "ReportCase",
                         "ReportAssessment", "JointObservation",
                         "ListeningGrammar", "DecisionObservations", "VoteErrorWeights",
                         "ExchangeQuote", "ExchangeRatio", "ExchangeRange",
                         "MatchedObservations", "MatchedCompletions",
                         "ProbeResult", "TrainingProbe", "ProbeModel", "PairWins", "ProbeAssessment",
                         "CorrectiveLine", "CorrectiveAssessment", "CutRange", "CutLimits",
                         "RouteSummary", "LabelPair", "CountAudit"),
                        "structure"),
        **dict.fromkeys(("Role", "Polarity", "Proposition", "Avowal", "CourageReading", "Gloss",
                         "RequitalReading", "RefusalAssessment", "EquityReading", "SharedLifeReading",
                         "Display", "Occasion", "DisplayCycle", "HonourBenchmark", "QuotaRecipient",
                         "Attainability", "SceneDefense", "DeletionSquare", "SceneDeletionFit",
                         "AnalogyObject", "ConcessionSlot", "ConcessionRestatement", "VerdictCycle",
                         "VerdictOrder", "VerdictChangeAssessment", "ReportFault",
                         "ListeningAssessment", "DecisionWitness", "ExchangePair", "ExchangeAssessment",
                         "ProbeState", "TransferDirection", "AppraisalFact", "AppraisalPath", "AppraisalAnswer",
                         "CutRequest", "OrderAnswer", "StepRole", "Starters", "LinkEvidence"),
                        "inductive"),
    },
    "Funs.lean": dict.fromkeys(FUNCTIONS, "def"),
}


def target_source(repo: Path, *, metadata: dict | None = None) -> Path:
    """Bind the Cargo integration target to its declared workspace file."""
    repo = repo.resolve(strict=True)
    package_root = discover_roots(repo)["ethos"].physical
    expected = repo / SOURCE
    if (expected.resolve(strict=True) != expected or not expected.is_file()
            or not expected.is_relative_to(package_root)):
        raise ValueError("readings target source differs from the declared file")
    if metadata is None:
        command = ["cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
                   "--offline", "--no-default-features", "--manifest-path", str(repo / "Cargo.toml")]
        metadata = json.loads(subprocess.check_output(command, cwd=repo, text=True))
    if Path(metadata["workspace_root"]).resolve(strict=True) != repo:
        raise ValueError("readings Cargo workspace differs")
    packages = [package for package in metadata["packages"] if package["name"] == "ethos"
                and Path(package["manifest_path"]).resolve(strict=True) == package_root / "Cargo.toml"]
    if len(packages) != 1:
        raise ValueError("readings Cargo package differs")
    targets = [target for target in packages[0]["targets"] if target["name"] == TARGET]
    if (len(targets) != 1 or targets[0]["kind"] != ["test"]
            or targets[0]["crate_types"] != ["bin"]
            or Path(targets[0]["src_path"]).resolve(strict=True) != expected):
        raise ValueError("readings Cargo test target differs")
    return expected


def local_name(name: list) -> str:
    """Accept only the declared top-level helpers with zero disambiguators."""
    for helper in FUNCTIONS:
        if (name == [{"Ident": [TARGET, 0]}, {"Ident": [helper, 0]}]
                and all(type(part["Ident"][1]) is int for part in name)):
            return helper
    raise ValueError("unexpected readings local function identity")


def check_target_document(document: dict, source: Path) -> None:
    """Require the current source and every selected local function body."""
    translated = document["translated"]
    if translated.get("crate_name") != TARGET:
        raise ValueError("readings extraction selected the wrong crate")
    files = [entry for entry in translated["files"] if entry["crate_name"] == TARGET]
    if len(files) != 1 or files[0]["contents"] != source.read_bytes().decode("utf-8"):
        raise ValueError("readings extraction does not contain the current target source")
    seen = set()
    for declaration in translated["fun_decls"]:
        if declaration is None or declaration["item_meta"]["is_local"] is False:
            continue
        meta = declaration["item_meta"]
        helper = local_name(meta["name"])
        file_id = meta["span"]["data"]["file_id"]
        body = declaration.get("body")
        if (helper in seen or meta["is_local"] is not True or meta["opacity"] != "Transparent"
                or type(file_id) is not int or file_id != files[0]["id"]
                or not isinstance(body, dict) or set(body) != {"Structured"}
                or not isinstance(body["Structured"], dict)):
            raise ValueError(f"missing or malformed readings local function body for {helper}")
        seen.add(helper)
    if seen != set(FUNCTIONS):
        raise ValueError("readings local helper set differs")


def prepare_readings_llbc(original: Path, destination: Path, repo: Path) -> None:
    if original.resolve() == destination.resolve():
        raise ValueError("source identity must retain original Charon bytes")
    source = target_source(repo)
    roots = discover_roots(repo)
    roots[TARGET] = SourceRoot(source, SOURCE)
    canonical = canonicalize(read_llbc(original), repo, roots)
    check_target_document(canonical, source)
    destination.write_text(json.dumps(canonical, ensure_ascii=False, separators=(",", ":"),
                                     allow_nan=False) + "\n", encoding="utf-8")


def preamble(filename: str) -> str:
    category = "type" if filename == "Types.lean" else "function"
    imports = "import Aeneas\n"
    if filename == "Funs.lean":
        imports += "import Readings.Types\n"
    return ("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n"
            f"-- [{TARGET}]: {category} definitions\n" + imports
            + "open Aeneas Aeneas.Std Result ControlFlow Error\n"
            "set_option linter.dupNamespace false\n"
            "set_option linter.hashCommand false\n"
            "set_option linter.unusedVariables false\n\n"
            "/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/\n"
            "set_option maxHeartbeats 1000000\n\n"
            "/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/\n"
            f"set_option maxRecDepth 2048\n\nnamespace {TARGET}\n\n")


def check_local_declarations(source: str, filename: str) -> str:
    """Accept the exact local declaration set and preserve its emitted text."""
    actual = declarations(source, scoped=True, namespace=TARGET)
    if source[:min(item.start for item in actual.values())] != preamble(filename):
        raise ValueError("unexpected readings declaration preamble")
    if actual.keys() != LOCAL[filename].keys():
        raise ValueError("unexpected readings local declaration set")
    # The preamble, full block slices and exact namespace ending cover all input.
    commands = [{"name": name, "kind": LOCAL[filename][name], "source": source[item.start:item.end]}
                for name, item in actual.items()]
    with tempfile.TemporaryDirectory(prefix="ethos-readings-syntax-") as directory:
        input_path = Path(directory) / "input.json"
        input_path.write_text(json.dumps(commands, ensure_ascii=False), encoding="utf-8")
        env = {**os.environ, "ETHOS_READINGS_SYNTAX_INPUT": str(input_path), "LEAN_PATH": ""}
        run = subprocess.run(["elan", "run", TOOLCHAIN, "lean", str(SYNTAX_CHECKER)],
                             cwd=directory, env=env, capture_output=True, text=True)
    if run.returncode:
        raise ValueError("Readings Lean syntax check failed\n" + run.stdout + run.stderr)
    return source
