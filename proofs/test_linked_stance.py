"""Reject wrong Cargo origins, omitted bodies and altered linked-stance declarations."""

from copy import deepcopy
import json
import re
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import linked_stance as pilot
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


class LinkedStanceOrigin(unittest.TestCase):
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
                      if item is not None and item["item_meta"]["name"] == helper_name("mint.insert"))
        for position, name in ((index, [ident("ethos"), ident("heads")]),
                               (index, [ident(pilot.TARGET), ident("nested"), ident("heads")]),
                               (index, [ident(pilot.TARGET), ident("mint"), ident("heads")]),
                               (index, [ident(pilot.TARGET), {"Ident": ["heads", 1]}]),
                               (index, [ident(pilot.TARGET), ident("renamed")]),
                               (minted, [ident(pilot.TARGET), ident("insert")]),
                               (minted, [ident(pilot.TARGET), ident("other"), ident("insert")])):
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
            pilot.prepare_linked_stance_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                pilot.prepare_linked_stance_llbc(original, original, self.repo)
        actual = source_identity.read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(pilot.SOURCE)})
        self.assertEqual(without_names(value), without_names(actual))

    def test_test_label_cannot_admit_a_different_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"; original.write_text(json.dumps(value))
        with patch.object(pilot, "target_source", return_value=self.source), self.assertRaises(ValueError):
            pilot.prepare_linked_stance_llbc(original, self.base / "prepared.llbc", self.repo)


class LinkedStanceDeclarations(unittest.TestCase):
    root = Path(__file__).resolve().parent / "EthosExtract/LinkedStance"

    def sources(self, filename):
        return (self.root / "raw" / filename).read_text()

    def lines(self, name):
        found = declarations(self.sources("Types.lean"), scoped=True, namespace=pilot.TARGET)
        return [line.strip() for line in found[name].text.splitlines()[1:]
                if line.strip() and not line.startswith(("/-", "    Source", "    Visibility", "@["))]

    def test_tracked_outputs_hold_exactly_the_local_declarations(self):
        for filename in pilot.LOCAL:
            with self.subTest(filename=filename):
                source = self.sources(filename)
                self.assertEqual(pilot.check_local_declarations(source, filename), source)
                self.assertEqual((self.root / filename).read_text(), source)
                found = declarations(source, scoped=True, namespace=pilot.TARGET)
                self.assertEqual(found.keys(), pilot.LOCAL[filename].keys())
                self.assertNotIn("ethos.", source.split("namespace linked_stance", 1)[1])

    def test_the_context_fuses_grammar_and_predecessor_and_the_store_holds_no_stamp_or_witness(self):
        self.assertEqual(self.lines("Context"), ["inductive Context where", "| Legacy : Context",
                                                 "| First : Context",
                                                 "| Successor : Std.U8 → Context"])
        self.assertEqual(self.lines("Stance"), ["structure Stance where", "body : Body"])
        self.assertEqual(self.lines("mint.Store"), ["structure mint.Store where",
                                                    "slots : Array Entry 64#usize"])
        self.assertEqual(self.lines("Naming"), ["inductive Naming where", "| BySeal : Naming",
                                                "| Hybrid : Naming"])
        self.assertIn("stamp : Std.U8", self.lines("Record"))
        self.assertIn("«seal» : Std.U8", self.lines("Record"))
        funs = declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)
        for name in pilot.FUNCTIONS - {"later", "lww_from", "lww", "priority"}:
            with self.subTest(name=name):
                self.assertNotIn("stamp", funs[name].text)
        # The witness enters only the rejected identity's key; the index keys by the digest.
        for name in pilot.FUNCTIONS - {"key_of"}:
            with self.subTest(name=name):
                self.assertNotIn("«seal»", funs[name].text)
        self.assertIn("digest naming s.body", funs["first_wins"].text)
        self.assertIn("first_wins out Digest.Exact s", funs["view_from"].text)
        self.assertIn("ident s.body", funs["admissible"].text)
        self.assertIn("ident record1.body", funs["verify"].text)
        self.assertIn("Defect.Unencodable", funs["verify"].text)
        self.assertIn("mint.insert", funs["deliver"].text)
        self.assertIn("verify", funs["deliver"].text)

    def test_the_store_keys_by_body_and_the_guard_runs_in_the_reports_order(self):
        self.assertEqual(self.lines("View"), ["structure View where", "slots : Array Entry 64#usize"])
        self.assertEqual(self.lines("Digest"), ["inductive Digest where", "| Exact : Digest",
                                                "| Aliased : Body → Body → Digest"])
        self.assertEqual(self.lines("Cause"), ["inductive Cause where",
                                               "| DigestCollision : Cause",
                                               "| GrammarInvariantFailure : Cause",
                                               "| TopologyInvariantFailure : Cause"])
        self.assertEqual(self.lines("Guarded"), ["inductive Guarded where",
                                                 "| Clean : Outcome → Option Std.U8 → Guarded",
                                                 "| Blocked : Cause → Guarded"])
        self.assertIn("| Full : Defect", self.lines("Defect"))
        funs = declarations(self.sources("Funs.lean"), scoped=True, namespace=pilot.TARGET)
        # The writer compares bodies and orders them canonically; no identifier enters it.
        for name in ("mint.insert", "mint.holds_from", "mint.position_from", "mint.place_from"):
            with self.subTest(name=name):
                self.assertNotIn("ident", funs[name].text)
                self.assertNotIn("digest", funs[name].text)
        self.assertIn("same_body s.body body", funs["mint.holds_from"].text)
        self.assertIn("less body s.body", funs["mint.position_from"].text)
        self.assertIn("Defect.Full", funs["mint.insert"].text)
        # Ambiguity is computed over all held bodies before any closure or head.
        self.assertIn("same_body a.body b.body", funs["clash"].text)
        self.assertIn("collisions store naming", funs["affected"].text)
        body = funs["guarded"].text
        steps = ("affected store naming", "Cause.DigestCollision", "admitted store naming",
                 "forked store table", "Cause.GrammarInvariantFailure", "member_from store table",
                 "tops_from store naming table", "first_from", "Cause.TopologyInvariantFailure",
                 "any_from", "legacy_rule store")
        positions = [body.index(step) for step in steps]
        self.assertEqual(positions, sorted(positions))
        self.assertEqual(body.count("legacy_rule"), 1)
        self.assertNotIn("effect", body)
        self.assertIn("| Outcome.Upheld => ok true", funs["positive"].text)
        self.assertEqual(funs["positive"].text.count("ok true"), 1)
        self.assertIn("| Guarded.Blocked _ => ok false", funs["positive"].text)

    def test_extra_commands_imports_and_renamed_or_opaque_declarations_are_rejected(self):
        for filename, name, kind in (("Types.lean", "Entry", "inductive"),
                                     ("Types.lean", "Stance", "structure"),
                                     ("Types.lean", "mint.Store", "structure"),
                                     ("Types.lean", "Naming", "inductive"),
                                     ("Types.lean", "View", "structure"),
                                     ("Types.lean", "Guarded", "inductive"),
                                     ("Funs.lean", "guarded", "def"),
                                     ("Funs.lean", "mint.place_from", "def"),
                                     ("Funs.lean", "ident", "def"),
                                     ("Funs.lean", "admissible", "def"),
                                     ("Funs.lean", "ref_heads", "def"),
                                     ("Funs.lean", "heads", "def"),
                                     ("Funs.lean", "effect", "def"),
                                     ("Funs.lean", "mint.insert", "def")):
            source = self.sources(filename)
            item = declarations(source, scoped=True, namespace=pilot.TARGET)[name]
            head = re.compile("(?m)^" + re.escape(kind + " " + name) + r"(?=\s)")
            variants = (source[:item.start] + source[item.end:],
                        head.sub("opaque " + name, source, count=1),
                        head.sub(kind + " nested." + name, source, count=1),
                        source.replace("namespace linked_stance\n",
                                       "axiom hidden : False\nnamespace linked_stance\n"),
                        source.replace("import Aeneas\n", "import Aeneas\nimport Other\n"))
            for changed in variants:
                self.assertNotEqual(changed, source)
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    pilot.check_local_declarations(changed, filename)

    def test_target_lane_uses_conditional_qualified_roots_and_checks_exact_outputs(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "LinkedStance")
        self.assertEqual(lane.roots, tuple(pilot.TARGET + "::" + name for name in
                                          ("ident", "verify", "deliver", "mint::empty",
                                           "mint::insert",
                                           "mint::slot", "admissible", "closure", "named",
                                           "heads", "linked_from", "withdrawn_from",
                                           "legacy_from", "effect", "later", "lww", "resolve",
                                           "ref_admissible", "ref_closure", "ref_named",
                                           "ref_heads", "first_wins", "view", "collisions",
                                           "affected", "admitted", "tops", "forked", "guarded",
                                           "positive")))
        self.assertEqual(lane.options, ("--include", "ethos"))
        self.assertEqual(lane.outputs, ("Types.lean", "Funs.lean"))
        self.assertEqual(lane.package, "ethos")
        self.assertIsNone(lane.namespace)
        self.assertEqual(lane.test_target, pilot.TARGET)
        self.assertEqual(extract.lane_key(lane), "linked-stance")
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
                self.assertEqual(llbc.name, "LinkedStance.llbc")
                for filename in lane.outputs:
                    (generated / filename).write_bytes((self.root / "raw" / filename).read_bytes())
            with patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "prepare_linked_stance_llbc") as prepare, \
                    patch.object(extract, "prepare_attribution_llbc") as other, \
                    patch.object(extract, "run_aeneas", side_effect=emit):
                result = extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
            self.assertEqual(len(result), 4)
            prepare.assert_called_once()
            other.assert_not_called()


if __name__ == "__main__":
    unittest.main()
