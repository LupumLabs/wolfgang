"""Reject wrong Cargo origins, omitted bodies and altered shared pilot code."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import delayed_evidence as pilot
import extract
import source_identity
from reuse_count_declarations import declarations
from test_source_identity import document, without_names, workspace


def shift_span(owner):
    """Move the first Τριάς source span down one line; the guard must reject it."""
    shifted = re.sub(r"(τριάς\.rs', lines )(\d+):", lambda m: f"{m[1]}{int(m[2]) + 1}:", owner, count=1)
    if shifted == owner:
        raise AssertionError("no Τριάς source span to shift")
    return shifted


class PilotOrigin(unittest.TestCase):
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
            "item_meta": {"name": [{"Ident": [pilot.TARGET, 0]}, {"Ident": [name, 0]}],
                          "is_local": True, "opacity": "Transparent",
                          "span": {"data": {"file_id": 0}}},
            "body": {"Structured": {"source_marker": name}}} for name in sorted(pilot.HELPERS)]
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

    def test_wrong_crate_empty_or_renamed_helper_and_opaque_body_are_rejected(self):
        original = self.llbc()
        pilot.check_target_document(original, self.source)
        variants = []
        changed = deepcopy(original); changed["translated"]["crate_name"] = "ethos"; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"] = []; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"].pop(); variants.append(changed)
        changed = deepcopy(original)
        changed["translated"]["fun_decls"][1]["item_meta"]["name"][1] = {"Ident": ["renamed", 0]}
        variants.append(changed)
        for body in (None, {"Opaque": None}, {"Structured": None}):
            changed = deepcopy(original); changed["translated"]["fun_decls"][1]["body"] = body; variants.append(changed)
        for changed in variants:
            with self.subTest(document=changed), self.assertRaises(ValueError):
                pilot.check_target_document(changed, self.source)

    def test_stale_source_duplicate_helpers_and_foreign_spans_are_rejected(self):
        original = self.llbc()
        variants = []
        changed = deepcopy(original); changed["translated"]["files"][0]["contents"] += "// stale\n"; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"].append(deepcopy(changed["translated"]["fun_decls"][1])); variants.append(changed)
        changed = deepcopy(original); changed["translated"]["fun_decls"][1]["item_meta"]["span"]["data"]["file_id"] = 1; variants.append(changed)
        for changed in variants:
            with self.subTest(document=changed), self.assertRaises(ValueError):
                pilot.check_target_document(changed, self.source)

    def test_coarse_and_regulation_helpers_require_local_transparent_bodies_in_exact_namespace(self):
        helpers = {"union_row", "union_belief", "forget_output", "update_sample", "consume_sample",
                   "regulate", "regulation_pull", "component", "family_initial", "family_update",
                   "family_consume", "family_update_sample", "family_consume_sample",
                   "family_nonempty", "family_current_possible", "identify", "family_current",
                   "report_index", "report_at", "sample_index", "sample_at", "claim_holds",
                   "successor_at", "claim_allowed", "terminal", "reached", "validate",
                   "branch", "forward", "backward", "check", "check_positive",
                   "check_annotated", "trap_cell", "trap_rows", "check_trap", "standing"}
        self.assertLessEqual(helpers, pilot.HELPERS)
        original = self.llbc()
        for helper in sorted(helpers):
            index = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                         if item is not None and item["item_meta"]["name"][1]["Ident"][0] == helper)
            variants = []
            changed = deepcopy(original); changed["translated"]["fun_decls"].pop(index); variants.append(changed)
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][index]["item_meta"]["is_local"] = False
            variants.append(changed)
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][index]["item_meta"]["opacity"] = "Opaque"
            variants.append(changed)
            changed = deepcopy(original); changed["translated"]["fun_decls"][index]["body"] = {"Opaque": None}
            variants.append(changed)
            for name in ([{"Ident": ["ethos", 0]}, {"Ident": [helper, 0]}],
                         [{"Ident": [pilot.TARGET, 0]}, {"Ident": ["nested", 0]}, {"Ident": [helper, 0]}],
                         [{"Ident": [pilot.TARGET, 0]}, {"Ident": [helper, 1]}]):
                changed = deepcopy(original)
                changed["translated"]["fun_decls"][index]["item_meta"]["name"] = name
                variants.append(changed)
            for changed in variants:
                with self.subTest(helper=helper, document=changed), self.assertRaises(ValueError):
                    pilot.check_target_document(changed, self.source)

    def test_only_target_filename_changes_and_original_bytes_are_retained(self):
        original = self.base / "original.llbc"; prepared = self.base / "prepared.llbc"
        value = self.llbc(); raw = json.dumps(value, ensure_ascii=False, indent=2).encode()
        original.write_bytes(raw)
        with patch.object(pilot, "target_source", return_value=self.source):
            pilot.prepare_pilot_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_pilot_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_pilot_llbc(original, self.base / "prepared.llbc", self.repo)


class PilotSharing(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract"

    def sources(self, filename):
        return ((self.root / "DelayedEvidence/raw" / filename).read_text(),
                (self.root / "Stock/raw" / filename).read_text())

    def test_complete_owner_declarations_match_and_every_local_body_is_preserved(self):
        for filename in pilot.SHARED:
            with self.subTest(filename=filename):
                source, owner = self.sources(filename)
                result = pilot.reuse_stock_declarations(source, owner, filename)
                before = declarations(source, scoped=True, namespace=pilot.TARGET)
                after = declarations(result, scoped=True, namespace=pilot.TARGET)
                self.assertEqual(after.keys(), pilot.LOCAL[filename].keys())
                for name in after:
                    self.assertEqual(after[name].text, before[name].text)
                self.assertEqual(result.count("import Correction."), 1)

    def test_changed_shared_code_attributes_and_source_metadata_are_rejected(self):
        source, owner = self.sources("Funs.lean")
        for index, (changed_source, changed_owner) in enumerate((
            (source, owner.replace(".θέσεις\n", ".θέσεις_changed\n", 1)),
            (source, shift_span(owner)),
            (source.replace("@[rust_fun", "@[irreducible, rust_fun", 1), owner),
            (source.replace("  := do\n  match self with\n", "  := do\n  let changed := true\n  match self with\n", 1), owner),
        )):
            with self.subTest(case=index), self.assertRaises(ValueError):
                pilot.reuse_stock_declarations(changed_source, changed_owner, "Funs.lean")

    def test_extra_commands_local_declarations_and_renamed_helpers_are_rejected(self):
        source, owner = self.sources("Funs.lean")
        for changed in (source.replace("namespace delayed_evidence\n", "axiom hidden : False\nnamespace delayed_evidence\n"),
                        source.replace("def query\n", "def renamed_query\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                pilot.reuse_stock_declarations(changed, owner, "Funs.lean")

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "DelayedEvidence")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("initial", "consume", "query", "contains",
                                           "consume_sample", "forget_output", "regulate",
                                           "regulation_pull", "component", "family_initial",
                                           "family_update", "family_consume", "family_update_sample",
                                           "family_consume_sample", "family_nonempty",
                                           "family_current_possible", "identify", "family_current",
                                           "report_index", "report_at", "sample_index", "sample_at",
                                           "claim_holds", "successor_at", "claim_allowed",
                                           "terminal", "check_positive", "check_annotated",
                                           "check_trap", "standing")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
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
                self.assertEqual(llbc.name, "DelayedEvidence.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "DelayedEvidence/raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_pilot_llbc") as prepare, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()


    def test_sample_and_regulation_carriers_and_helpers_cannot_be_missing_opaque_or_namespaced(self):
        for filename, name, kind in (("Types.lean", "Sample", "structure"),
                                     ("Funs.lean", "consume_sample", "def"),
                                     ("Types.lean", "Regulation", "inductive"),
                                     ("Funs.lean", "regulate", "def"),
                                     ("Funs.lean", "regulation_pull", "def"),
                                     ("Types.lean", "Family", "structure"),
                                     ("Types.lean", "Inquiry", "structure"),
                                     ("Types.lean", "Identification", "inductive"),
                                     ("Funs.lean", "family_consume", "def"),
                                     ("Funs.lean", "identify", "def"),
                                     ("Funs.lean", "family_current", "def"),
                                     ("Types.lean", "Claim", "inductive"),
                                     ("Types.lean", "Node", "structure"),
                                     ("Types.lean", "Certificate", "structure"),
                                     ("Types.lean", "Goal", "inductive"),
                                     ("Types.lean", "Context", "structure"),
                                     ("Types.lean", "Scratch", "structure"),
                                     ("Types.lean", "Verdict", "inductive"),
                                     ("Types.lean", "Step", "inductive"),
                                     ("Types.lean", "Trap", "structure"),
                                     ("Types.lean", "TrapVerdict", "inductive"),
                                     ("Types.lean", "Standing", "inductive"),
                                     ("Funs.lean", "branch", "def"),
                                     ("Funs.lean", "forward", "def"),
                                     ("Funs.lean", "backward", "def"),
                                     ("Funs.lean", "check_positive", "def"),
                                     ("Funs.lean", "check_trap", "def"),
                                     ("Funs.lean", "standing", "def")):
            source, owner = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            variants = (source[:item.start] + source[item.end:],
                        source.replace(kind + " " + name, "opaque " + name, 1),
                        source.replace(kind + " " + name, kind + " nested." + name, 1))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, changed=changed), self.assertRaises(ValueError):
                    pilot.reuse_stock_declarations(changed, owner, filename)


if __name__ == "__main__":
    unittest.main()
