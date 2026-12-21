"""Reject wrong Cargo origins, omitted bodies and altered dokesis declarations."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import dokesis as pilot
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


class DokesisOrigin(unittest.TestCase):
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

    def test_every_helper_and_seating_function_requires_a_local_transparent_body(self):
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

    def test_names_outside_the_target_or_the_seating_module_are_rejected(self):
        original = self.llbc()
        index = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                     if item is not None and item["item_meta"]["name"] == helper_name("weighted"))
        minted = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                      if item is not None and item["item_meta"]["name"] == helper_name("seating.seated"))
        for position, name in ((index, [ident("ethos"), ident("weighted")]),
                               (index, [ident(pilot.TARGET), ident("nested"), ident("weighted")]),
                               (index, [ident(pilot.TARGET), ident("seating"), ident("weighted")]),
                               (index, [ident(pilot.TARGET), {"Ident": ["weighted", 1]}]),
                               (index, [ident(pilot.TARGET), ident("renamed")]),
                               (minted, [ident(pilot.TARGET), ident("seated")]),
                               (minted, [ident(pilot.TARGET), ident("other"), ident("seated")])):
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
            pilot.prepare_dokesis_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_dokesis_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_dokesis_llbc(original, self.base / "prepared.llbc", self.repo)


class DokesisDeclarations(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract/Dokesis"

    def sources(self, filename):
        return (self.root / "raw" / filename).read_text()

    def lines(self, name):
        found = declarations(self.sources("Types.lean"), scoped=True, namespace=pilot.TARGET)
        return [line.strip() for line in found[name].text.splitlines()[1:]
                if line.strip() and not line.startswith(("/-", "    Source", "    Visibility", "@["))]

    def funs(self):
        return declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)

    def test_tracked_outputs_hold_exactly_the_local_declarations(self):
        for filename in pilot.LOCAL:
            with self.subTest(filename=filename):
                source = self.sources(filename)
                self.assertEqual(pilot.check_local_declarations(source, filename), source)
                self.assertEqual((self.root / filename).read_text(), source)
                found = declarations(source, scoped=True, namespace=pilot.TARGET)
                self.assertEqual(found.keys(), pilot.LOCAL[filename].keys())
                self.assertNotIn("ethos.", source.split("namespace dokesis", 1)[1])

    def test_one_seat_per_party_and_dissent_apart_from_endorsement(self):
        self.assertEqual(self.lines("Seat"), ["inductive Seat where", "| Absent : Seat",
                                              "| Wise : Seat", "| Ordinary : Seat"])
        self.assertEqual(self.lines("seating.Roster"), ["structure seating.Roster where",
                                                        "seats : Array Seat 64#usize"])
        self.assertEqual(self.lines("Rule"), ["structure Rule where", "wise_weight : Std.U8",
                                              "ordinary_weight : Std.U8", "threshold : Std.U8",
                                              "min_wise : Std.U8"])
        self.assertEqual(self.lines("WiseArm"), ["inductive WiseArm where",
                                                 "| AllWise : WiseArm", "| MostWise : WiseArm",
                                                 "| Designated : Array Bool 64#usize → WiseArm"])
        self.assertEqual(self.lines("Dissent"), ["structure Dissent where",
                                                 "marks : Array Bool 64#usize"])
        self.assertEqual(self.lines("Class"), ["inductive Class where", "| Agree : Class",
                                               "| WeightedOnly : Class", "| DokesisOnly : Class"])
        funs = self.funs()
        # Only the seating module touches the seats; only nonopposed reads dissent.
        for name in pilot.FUNCTIONS - {"seating.empty", "seating.seated", "seating.seat"}:
            with self.subTest(name=name):
                self.assertNotIn(".seats", funs[name].text)
        for name in pilot.FUNCTIONS - {"nonopposed", "opposed_from"}:
            with self.subTest(name=name):
                self.assertNotIn("dissent", funs[name].text)
        self.assertIn("dissent.marks", funs["opposed_from"].text)

    def test_the_rule_reads_no_roster_size_and_the_disjunction_its_three_arms(self):
        funs = self.funs()
        self.assertIn("3#u8", funs["production"].text)
        self.assertIn("6#u8", funs["production"].text)
        weighted = funs["weighted"].text
        for step in ("Among.Wise", "Among.Ordinary", "rule.wise_weight", "rule.ordinary_weight",
                     "rule.threshold", "rule.min_wise"):
            with self.subTest(step=step):
                self.assertIn(step, weighted)
        # The weighted rule counts endorsers only; the arms compare against the whole.
        self.assertNotIn("Among.Present", weighted)
        self.assertNotIn("every1 every1", weighted)
        self.assertIn("tally roster every1 every1 Among.Present", funs["all"].text)
        self.assertIn("tally roster every1 every1 Among.Present", funs["most"].text)
        self.assertIn("2#u32 * endorsing", funs["most"].text)
        body = funs["dokesis"].text
        positions = [body.index(step) for step in ("all roster table", "most roster table",
                                                   "reputable roster table arm")]
        self.assertEqual(positions, sorted(positions))
        self.assertIn("weighted roster table rule", funs["compare"].text)
        self.assertIn("dokesis roster table arm", funs["compare"].text)

    def test_extra_commands_imports_and_renamed_or_opaque_declarations_are_rejected(self):
        for filename, name, kind in (("Types.lean", "Seat", "inductive"),
                                     ("Types.lean", "seating.Roster", "structure"),
                                     ("Types.lean", "Rule", "structure"),
                                     ("Types.lean", "WiseArm", "inductive"),
                                     ("Types.lean", "Dissent", "structure"),
                                     ("Types.lean", "Class", "inductive"),
                                     ("Funs.lean", "weighted", "def"),
                                     ("Funs.lean", "tally_from", "def"),
                                     ("Funs.lean", "reputable", "def"),
                                     ("Funs.lean", "dokesis", "def"),
                                     ("Funs.lean", "nonopposed", "def"),
                                     ("Funs.lean", "compare", "def"),
                                     ("Funs.lean", "seating.seated", "def")):
            source = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            head = re.compile("(?m)^" + re.escape(kind + " " + name) + r"(?=\s)")
            variants = (source[:item.start] + source[item.end:],
                        head.sub("opaque " + name, source, count=1),
                        head.sub(kind + " nested." + name, source, count=1),
                        source.replace("namespace dokesis\n",
                                       "axiom hidden : False\nnamespace dokesis\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n"))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    pilot.check_local_declarations(changed, filename)

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Dokesis")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("production", "seating::empty", "seating::seated",
                                           "seating::seat", "tally", "weighted", "all", "most",
                                           "reputable", "dokesis", "nonopposed", "compare")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
        self.assertEqual(extract.lane_key(lane), "dokesis")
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
                self.assertEqual(llbc.name, "Dokesis.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_dokesis_llbc") as prepare, \
                    patch.object(extract, "prepare_linked_stance_llbc") as other, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()
            other.assert_not_called()


if __name__ == "__main__":
    unittest.main()
