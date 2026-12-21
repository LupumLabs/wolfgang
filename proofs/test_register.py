"""Reject wrong Cargo origins, omitted bodies and altered register declarations."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import register as pilot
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


class RegisterOrigin(unittest.TestCase):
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

    def test_every_helper_and_enactment_function_requires_a_local_transparent_body(self):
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

    def test_names_outside_the_target_or_the_enactment_module_are_rejected(self):
        original = self.llbc()
        index = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                     if item is not None and item["item_meta"]["name"] == helper_name("prevails"))
        minted = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                      if item is not None and item["item_meta"]["name"] == helper_name("enactment.enact"))
        for position, name in ((index, [ident("ethos"), ident("prevails")]),
                               (index, [ident(pilot.TARGET), ident("nested"), ident("prevails")]),
                               (index, [ident(pilot.TARGET), ident("enactment"), ident("prevails")]),
                               (index, [ident(pilot.TARGET), {"Ident": ["prevails", 1]}]),
                               (index, [ident(pilot.TARGET), ident("renamed")]),
                               (minted, [ident(pilot.TARGET), ident("enact")]),
                               (minted, [ident(pilot.TARGET), ident("other"), ident("enact")])):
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
            pilot.prepare_register_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_register_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_register_llbc(original, self.base / "prepared.llbc", self.repo)


class RegisterDeclarations(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract/Register"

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
                self.assertNotIn("ethos.", source.split("namespace register", 1)[1])

    def test_one_slot_per_matter_and_the_register_written_only_by_enact(self):
        self.assertEqual(self.lines("Decree"), ["structure Decree where", "matter : Std.U8",
                                                "leading : Std.U8", "weight : Std.U8",
                                                "stamp : Std.U8", "«seal» : Std.U8",
                                                "wise : Std.U8", "many : Std.U8",
                                                "catalogue : Std.U8", "rule : Std.U8",
                                                "witnesses : Std.U8"])
        self.assertEqual(self.lines("enactment.Register"), [
            "structure enactment.Register where", "decrees : Array (Option Decree) 64#usize"])
        self.assertEqual(self.lines("Decrees"), ["structure Decrees where",
                                                 "decrees : Array Decree 16#usize",
                                                 "used : Std.U8"])
        self.assertEqual(self.lines("Accord"), ["inductive Accord where", "| Absent : Accord",
                                                "| Common : Accord", "| OnlyFirst : Accord",
                                                "| OnlySecond : Accord", "| Differ : Accord"])
        self.assertEqual(self.lines("Concord"), ["structure Concord where",
                                                 "common : Array Bool 64#usize",
                                                 "only_first : Array Bool 64#usize",
                                                 "only_second : Array Bool 64#usize",
                                                 "differ : Array Bool 64#usize"])
        funs = self.funs()
        # Only the enactment module touches the slots; only enact writes them.
        for name in pilot.FUNCTIONS - {"enactment.empty", "enactment.enact", "enactment.prevailing"}:
            with self.subTest(name=name):
                self.assertNotIn("register.decrees", funs[name].text)
                self.assertNotIn("first.decrees", funs[name].text)
                self.assertNotIn("second.decrees", funs[name].text)
        for name in pilot.FUNCTIONS - {"enactment.enact"}:
            with self.subTest(name=name):
                self.assertNotIn("Array.update register.decrees", funs[name].text)
        self.assertEqual(funs["enactment.enact"].text.count("Array.update register.decrees"), 2)
        self.assertIn("prevails decree held", funs["enactment.enact"].text)
        self.assertIn("same held decree", funs["enactment.enact"].text)

    def test_the_order_reads_the_eight_keys_in_ruling_order_and_never_the_matter(self):
        funs = self.funs()
        body = funs["prevails"].text
        keys = ("weight", "stamp", "«seal»", "wise", "many", "catalogue", "rule")
        positions = [body.index("a." + key + " != b." + key) for key in keys]
        positions.append(body.index("ok (a.witnesses > b.witnesses)"))
        self.assertEqual(positions, sorted(positions))
        for field in ("matter", "leading"):
            with self.subTest(field=field):
                self.assertNotIn(field, body)
        same = funs["same"].text
        for field in ("matter", "leading") + keys + ("witnesses",):
            with self.subTest(field=field):
                self.assertIn("a." + field + " = b." + field, same)
        agree = funs["agree"].text
        positions = [agree.index("any_from concord1." + table) for table in
                     ("common", "only_first", "only_second", "differ")]
        self.assertEqual(positions, sorted(positions))
        self.assertIn("same x y", funs["accord"].text)
        self.assertIn("enactment.enact register d", funs["fold_from"].text)
        self.assertIn("log.used", funs["fold_from"].text)

    def test_extra_commands_imports_and_renamed_or_opaque_declarations_are_rejected(self):
        for filename, name, kind in (("Types.lean", "Decree", "structure"),
                                     ("Types.lean", "enactment.Register", "structure"),
                                     ("Types.lean", "Decrees", "structure"),
                                     ("Types.lean", "Accord", "inductive"),
                                     ("Types.lean", "Concord", "structure"),
                                     ("Funs.lean", "same", "def"),
                                     ("Funs.lean", "prevails", "def"),
                                     ("Funs.lean", "fold_from", "def"),
                                     ("Funs.lean", "accord", "def"),
                                     ("Funs.lean", "concord_from", "def"),
                                     ("Funs.lean", "any_from", "def"),
                                     ("Funs.lean", "agree", "def"),
                                     ("Funs.lean", "enactment.enact", "def")):
            source = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            head = re.compile("(?m)^" + re.escape(kind + " " + name) + r"(?=\s)")
            variants = (source[:item.start] + source[item.end:],
                        head.sub("opaque " + name, source, count=1),
                        head.sub(kind + " nested." + name, source, count=1),
                        source.replace("namespace register\n",
                                       "axiom hidden : False\nnamespace register\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n"))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    pilot.check_local_declarations(changed, filename)

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Register")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("same", "prevails", "enactment::empty",
                                           "enactment::enact", "enactment::prevailing", "fold",
                                           "accord", "concord", "agree")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
        self.assertEqual(extract.lane_key(lane), "register")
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
                self.assertEqual(llbc.name, "Register.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_register_llbc") as prepare, \
                    patch.object(extract, "prepare_linked_stance_llbc") as other, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()
            other.assert_not_called()


if __name__ == "__main__":
    unittest.main()
