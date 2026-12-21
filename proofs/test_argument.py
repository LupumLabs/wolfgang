"""Reject wrong Cargo origins, omitted bodies and altered argument declarations."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import argument as pilot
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


class ArgumentOrigin(unittest.TestCase):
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
                     if item is not None and item["item_meta"]["name"] == helper_name("labeling"))
        minted = next(index for index, item in enumerate(original["translated"]["fun_decls"])
                      if item is not None and item["item_meta"]["name"] == helper_name("minting.mint"))
        for position, name in ((index, [ident("ethos"), ident("labeling")]),
                               (index, [ident(pilot.TARGET), ident("nested"), ident("labeling")]),
                               (index, [ident(pilot.TARGET), ident("minting"), ident("labeling")]),
                               (index, [ident(pilot.TARGET), {"Ident": ["labeling", 1]}]),
                               (index, [ident(pilot.TARGET), ident("renamed")]),
                               (minted, [ident(pilot.TARGET), ident("mint")]),
                               (minted, [ident(pilot.TARGET), ident("other"), ident("mint")])):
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
            pilot.prepare_argument_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_argument_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_argument_llbc(original, self.base / "prepared.llbc", self.repo)


class ArgumentDeclarations(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract/Argument"

    def sources(self, filename):
        return (self.root / "raw" / filename).read_text()

    def found(self, filename):
        return declarations(self.sources(filename), scoped=True, namespace=pilot.TARGET)

    def constructors(self, name):
        text = self.found("Types.lean")[name].text
        return [line for line in text.splitlines() if line.startswith("| ")]

    def test_tracked_outputs_hold_exactly_the_local_declarations(self):
        for filename in pilot.LOCAL:
            with self.subTest(filename=filename):
                source = self.sources(filename)
                self.assertEqual(pilot.check_local_declarations(source, filename), source)
                self.assertEqual((self.root / filename).read_text(), source)
                self.assertEqual(self.found(filename).keys(), pilot.LOCAL[filename].keys())
                self.assertNotIn("ethos.", source.split("namespace argument", 1)[1])

    def test_the_docket_holds_three_record_kinds_and_three_statuses(self):
        self.assertEqual(self.constructors("Entry"),
                         ["| Vacant : Entry", "| Finding : Finding → Entry",
                          "| Argument : Argument → Entry", "| Attack : Attack → Entry"])
        self.assertEqual(self.constructors("Shown"),
                         ["| Supported : Shown", "| Contested : Shown", "| Undetermined : Shown"])
        self.assertEqual(self.constructors("Burden"),
                         ["| Proponent : Burden", "| Challenger : Burden", "| Exception : Burden"])
        self.assertEqual(self.constructors("Mark"),
                         ["| Unmarked : Mark", "| Accepted : Mark", "| Rejected : Mark",
                          "| Unresolved : Mark"])

    def test_the_certifier_reads_the_graph_and_no_status_reads_the_proof(self):
        funs = self.found("Funs.lean")
        for name in ("earlier", "pointed", "answered", "bounded", "obligation", "certified_from",
                     "certified"):
            for stage in ("docket", "validity", "eligib", "compile"):
                self.assertNotIn(stage, funs[name].text, name)
        for name in ("presentation", "raw_presentation", "status", "raw_status"):
            for proof in ("Proof", "marks", "order"):
                self.assertNotIn(proof, funs[name].text, name)

    def test_suspension_and_attacks_stay_outside_validity(self):
        funs = self.found("Funs.lean")
        self.assertNotIn("suspended", funs["admissible"].text)
        self.assertNotIn("suspended", funs["argument_admissible"].text)
        self.assertIn("suspended", funs["eligible_at"].text)
        for name in ("admissible", "argument_admissible", "round_from", "iterate", "validity"):
            for later in ("eligib", "compile", "labeling", "presentation"):
                self.assertNotIn(later, funs[name].text)
        self.assertNotIn("burden", self.sources("Funs.lean"))

    def test_locality_reruns_the_characteristic_function_and_never_the_docket(self):
        funs = self.found("Funs.lean")
        self.assertIn("seeds_from", funs["affected"].text)
        self.assertIn("reach_iterate", funs["affected"].text)
        self.assertIn("gained", funs["seed_at"].text)
        self.assertIn("attacked", funs["reach_at"].text)
        self.assertIn("retained_from", funs["relabel"].text)
        self.assertIn("labeling_iterate graph nodes seed 64#u8", funs["relabel"].text)
        for name in ("gained", "seed_at", "seeds_from", "reach_at", "reach_from", "reach_iterate",
                     "affected", "retained_from", "relabel"):
            for earlier in ("docket", "validity", "eligib", "compile", "presentation"):
                self.assertNotIn(earlier, funs[name].text, name)

    def test_extra_commands_imports_and_renamed_or_opaque_declarations_are_rejected(self):
        for filename, name, kind in (("Types.lean", "Entry", "inductive"),
                                     ("Types.lean", "Argument", "structure"),
                                     ("Types.lean", "minting.Minted", "def"),
                                     ("Funs.lean", "labeling", "def"),
                                     ("Funs.lean", "compile_from", "def"),
                                     ("Funs.lean", "minting.mint", "def")):
            source = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            head = re.compile("(?m)^" + re.escape(kind + " " + name) + r"(?=\s)")
            variants = (source[:item.start] + source[item.end:],
                        head.sub("opaque " + name, source, count=1),
                        head.sub(kind + " nested." + name, source, count=1),
                        source.replace("namespace argument\n", "axiom hidden : False\nnamespace argument\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n"))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    pilot.check_local_declarations(changed, filename)

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Argument")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("minting::mint", "minting::entry", "insert",
                                           "validity", "eligibility", "dependence", "compile",
                                           "characteristic", "labeling", "rejected",
                                           "presentation", "raw_presentation", "status",
                                           "raw_status", "affected", "relabel",
                                           "certified")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
        self.assertEqual(extract.lane_key(lane), "argument")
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
                self.assertEqual(llbc.name, "Argument.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_argument_llbc") as prepare, \
                    patch.object(extract, "prepare_attribution_llbc") as other, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()
            other.assert_not_called()


if __name__ == "__main__":
    unittest.main()
