"""Reject wrong Cargo origins, omitted bodies and altered attribution declarations."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import attribution as pilot
import extract
import source_identity
from reuse_count_declarations import declarations
from test_source_identity import document, without_names, workspace


def ident(name):
    return {"Ident": [name, 0]}


def helper_name(helper):
    if "." in helper:
        module, name = helper.split(".")
        return [ident(pilot.TARGET), ident(module), ident(name)]
    return [ident(pilot.TARGET), ident(helper)]


class AttributionOrigin(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name).resolve()
        self.repo = workspace(self.base)
        self.source = self.repo / pilot.SOURCE
        self.source.parent.mkdir()
        self.source.write_text("// current integration test target\n")
        self.metadata = {"workspace_root": str(self.repo), "packages": [{
            "name": "ethos", "manifest_path": str(self.source.parent.parent / "Cargo.toml"),
            "targets": [{"name": pilot.TARGET, "kind": ["test"], "crate_types": ["bin"],
                         "src_path": str(self.source)}]}]}

    def llbc(self):
        value = document((pilot.TARGET, {"Local": str(self.source)}))
        translated = value["translated"]
        translated["crate_name"] = pilot.TARGET
        translated["files"][0]["contents"] = self.source.read_text()
        translated["fun_decls"] = [None] + [{
            "item_meta": {"name": helper_name(name), "is_local": True, "opacity": "Transparent",
                          "span": {"data": {"file_id": 0}}},
            "body": {"Structured": {"source_marker": name}}} for name in sorted(pilot.FUNCTIONS)]
        return value

    def test_exact_cargo_test_target_is_bound_to_declared_package_and_file(self):
        self.assertEqual(pilot.target_source(self.repo, metadata=self.metadata), self.source)
        with patch.object(pilot.subprocess, "check_output", return_value=json.dumps(self.metadata)) as command:
            self.assertEqual(pilot.target_source(self.repo), self.source)
        self.assertIn("--offline", command.call_args.args[0])
        self.assertIn("--locked", command.call_args.args[0])

    def test_other_workspace_package_target_kind_and_source_are_rejected(self):
        variants = []
        other = self.repo / "crates/ethos/tests/other.rs"; other.write_text("// other\n")
        for key, replacement in (("name", "other"), ("kind", ["lib"]),
                                 ("crate_types", ["lib"]), ("src_path", str(other))):
            changed = deepcopy(self.metadata)
            changed["packages"][0]["targets"][0][key] = replacement
            variants.append(changed)
        changed = deepcopy(self.metadata); changed["packages"][0]["name"] = "other"; variants.append(changed)
        changed = deepcopy(self.metadata); changed["workspace_root"] = str(self.base); variants.append(changed)
        changed = deepcopy(self.metadata); changed["packages"][0]["targets"] *= 2; variants.append(changed)
        for changed in variants:
            with self.subTest(metadata=changed), self.assertRaises(ValueError):
                pilot.target_source(self.repo, metadata=changed)

    def test_target_symlink_cannot_escape_its_declared_package(self):
        outside = self.base / "outside.rs"; outside.write_text("// outside\n")
        self.source.unlink(); self.source.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "escapes"):
            pilot.target_source(self.repo, metadata=self.metadata)

    def test_every_helper_and_minting_function_requires_a_local_transparent_body(self):
        original = self.llbc()
        pilot.check_target_document(original, self.source)
        for index, item in enumerate(original["translated"]["fun_decls"]):
            if item is None:
                continue
            variants = []
            changed = deepcopy(original); changed["translated"]["fun_decls"].pop(index); variants.append(changed)
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][index]["item_meta"]["is_local"] = False
            variants.append(changed)
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][index]["item_meta"]["opacity"] = "Opaque"
            variants.append(changed)
            for body in (None, {"Opaque": None}, {"Structured": None}):
                changed = deepcopy(original); changed["translated"]["fun_decls"][index]["body"] = body
                variants.append(changed)
            for changed in variants:
                with self.subTest(helper=item["item_meta"]["name"]), self.assertRaises(ValueError):
                    pilot.check_target_document(changed, self.source)

    def test_names_outside_the_target_or_the_mint_are_rejected(self):
        original = self.llbc()
        index = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                     if item is not None and item["item_meta"]["name"] == helper_name("heads"))
        minted = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                      if item is not None and item["item_meta"]["name"] == helper_name("mint.examine"))
        for position, name in ((index, [ident("ethos"), ident("heads")]),
                               (index, [ident(pilot.TARGET), ident("nested"), ident("heads")]),
                               (index, [ident(pilot.TARGET), ident("mint"), ident("heads")]),
                               (index, [ident(pilot.TARGET), {"Ident": ["heads", 1]}]),
                               (index, [ident(pilot.TARGET), ident("renamed")]),
                               (minted, [ident(pilot.TARGET), ident("examine")]),
                               (minted, [ident(pilot.TARGET), ident("other"), ident("examine")])):
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][position]["item_meta"]["name"] = name
            with self.subTest(name=name), self.assertRaises(ValueError):
                pilot.check_target_document(changed, self.source)

    def test_wrong_crate_stale_source_duplicates_and_foreign_spans_are_rejected(self):
        original = self.llbc()
        variants = []
        changed = deepcopy(original); changed["translated"]["crate_name"] = "ethos"; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"] = []; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["files"][0]["contents"] += "// stale\n"; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"].append(deepcopy(changed["translated"]["fun_decls"][1])); variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"][1]["item_meta"]["span"]["data"]["file_id"] = 1; variants.append(changed)
        for changed in variants:
            with self.subTest(document=changed), self.assertRaises(ValueError):
                pilot.check_target_document(changed, self.source)

    def test_only_target_filename_changes_and_original_bytes_are_retained(self):
        original = self.base / "original.llbc"; prepared = self.base / "prepared.llbc"
        value = self.llbc(); raw = json.dumps(value, ensure_ascii=False, indent=2).encode()
        original.write_bytes(raw)
        with patch.object(pilot, "target_source", return_value=self.source):
            pilot.prepare_attribution_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_attribution_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_attribution_llbc(original, self.base / "prepared.llbc", self.repo)


class AttributionDeclarations(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract/Attribution"

    def sources(self, filename):
        return (self.root / "raw" / filename).read_text()

    def test_tracked_outputs_hold_exactly_the_local_declarations(self):
        for filename in pilot.LOCAL:
            with self.subTest(filename=filename):
                source = self.sources(filename)
                self.assertEqual(pilot.check_local_declarations(source, filename), source)
                self.assertEqual((self.root / filename).read_text(), source)
                found = declarations(source, scoped=True, namespace=pilot.TARGET)
                self.assertEqual(found.keys(), pilot.LOCAL[filename].keys())
                self.assertNotIn("ethos.", source.split("namespace attribution", 1)[1])

    def test_the_evidence_sum_has_four_constructors(self):
        source = self.sources("Types.lean")
        slot = declarations(source, scoped=True, namespace=pilot.TARGET)["Slot"].text
        self.assertEqual([line for line in slot.splitlines() if line.startswith("| ")],
                         ["| Empty : Slot", "| Account : Account → Slot",
                          "| Assessment : Assessment → Slot",
                          "| Standing : StandingRecord → Slot"])

    def test_the_lifted_claims_exclude_no_account_and_the_reading_keys_the_standing_stream(self):
        found = declarations(self.sources("Types.lean"), scoped=True, namespace=pilot.TARGET)
        lifted = [line for line in found["Lifted"].text.splitlines() if line.startswith("| ")]
        self.assertEqual(lifted, ["| ReasonGuided : Lifted", "| ReasonNotGuiding : Lifted",
                                  "| AppetiteContrary : Lifted", "| AppetiteConcordant : Lifted"])
        stream = [line.strip() for line in found["StandingStream"].text.splitlines()[1:]
                  if line.strip() and not line.startswith(("/-", "    Source", "@["))]
        self.assertEqual(stream, ["structure StandingStream where", "assessor : Std.U8",
                                  "policy : Std.U8", "reading : Reading",
                                  "issue : StandingIssue"])
        funs = declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)
        self.assertIn("same_reading", funs["in_standing_stream"].text)
        self.assertIn("licensed", funs["eligible"].text)
        self.assertIn("meets_in", funs["licensed"].text)

    def test_the_view_mode_has_three_claims_and_stamps_stay_beside_the_store(self):
        found = declarations(self.sources("Types.lean"), scoped=True, namespace=pilot.TARGET)
        modes = [line for line in found["ViewMode"].text.splitlines() if line.startswith("| ")]
        self.assertEqual(modes, ["| RawHoldings : ViewMode", "| SelectedEvidence : ViewMode",
                                 "| RawPlusClosure : ViewMode"])
        self.assertNotIn("Stamps", found["Slot"].text)
        self.assertNotIn("Stamps", found["StandingRecord"].text)
        self.assertIn("mode : ViewMode", found["StandingRecord"].text)
        funs = declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)
        self.assertIn("same_view_mode", funs["same_standing"].text)
        self.assertIn("commit", funs["mint.examine_standing"].text)

    def test_the_reading_is_identity_in_the_assessment_and_the_stream(self):
        found = declarations(self.sources("Types.lean"), scoped=True, namespace=pilot.TARGET)
        def lines(name):
            return [line.strip() for line in found[name].text.splitlines()[1:]
                    if line.strip() and not line.startswith(("/-", "    Source", "@["))]
        self.assertEqual(lines("AppetiteReading"),
                         ["inductive AppetiteReading where", "| Strict : AppetiteReading",
                          "| Developmental : AppetiteReading", "| Residue : AppetiteReading"])
        self.assertEqual(lines("MotiveReading"),
                         ["inductive MotiveReading where", "| Minimal : MotiveReading",
                          "| Demanding : MotiveReading"])
        self.assertEqual(lines("Reading"), ["structure Reading where",
                                            "appetite : AppetiteReading", "motive : MotiveReading"])
        self.assertIn("reading : Reading", lines("Assessment"))
        self.assertEqual(lines("Stream"), ["structure Stream where", "assessor : Std.U8",
                                           "issue : Issue", "policy : Std.U8",
                                           "reading : Reading"])
        funs = declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)
        self.assertIn("same_reading", funs["in_stream"].text)
        self.assertIn("same_reading", funs["same_assessment"].text)

    def test_extra_commands_imports_and_renamed_or_opaque_declarations_are_rejected(self):
        for filename, name, kind in (("Types.lean", "Slot", "inductive"),
                                     ("Types.lean", "Assessment", "structure"),
                                     ("Types.lean", "mint.Signed", "def"),
                                     ("Types.lean", "StandingRecord", "structure"),
                                     ("Funs.lean", "eligible", "def"),
                                     ("Funs.lean", "heads", "def"),
                                     ("Funs.lean", "iterate", "def"),
                                     ("Funs.lean", "mint.examine", "def")):
            source = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            head = re.compile("(?m)^" + re.escape(kind + " " + name) + r"(?=\s)")
            variants = (source[:item.start] + source[item.end:],
                        head.sub("opaque " + name, source, count=1),
                        head.sub(kind + " nested." + name, source, count=1),
                        source.replace("namespace attribution\n", "axiom hidden : False\nnamespace attribution\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n"))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    pilot.check_local_declarations(changed, filename)

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Attribution")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("insert", "merge", "conflict", "conflicts",
                                           "mint::examine", "mint::unsigned", "mint::mark",
                                           "mint::assessment", "valid", "closure", "in_stream",
                                           "superseded", "heads", "profile", "profile_join",
                                           "label", "mint::examine_standing",
                                           "mint::mark_standing", "mint::standing",
                                           "standing_superseded", "standing_heads", "held",
                                           "standing_label", "eligible", "legitimacy",
                                           "verify", "commit")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
        self.assertEqual(extract.lane_key(lane), "attribution")
        with tempfile.TemporaryDirectory() as temporary:
            scratch = Path(temporary)
            def charon(command, **_kwargs):
                self.assertNotIn("--lib", command)
                self.assertEqual(command[command.index("--test") + 1], pilot.TARGET)
                self.assertEqual(command.count("--start-from-if-exists"), len(lane.roots))
                self.assertNotIn("--start-from", command)
                Path(command[command.index("--dest-file") + 1]).write_text("{}")
                return subprocess.CompletedProcess(command, 0)
            def emit(_aeneas, llbc, generated, _lane):
                self.assertEqual(llbc.name, "Attribution.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_attribution_llbc") as prepare, \
                    patch.object(extract, "prepare_pilot_llbc") as other, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()
            other.assert_not_called()

    def test_lane_keys_select_one_test_target_each(self):
        keys = [extract.lane_key(lane) for lane in extract.EXTRACTIONS]
        self.assertEqual(keys, ["count", "correction", "stock", "delayed-evidence", "attribution",
                                "channel", "observer", "linked-stance", "argument", "dokesis",
                                "register", "readings"])


if __name__ == "__main__":
    unittest.main()
