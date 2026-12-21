"""The infer lane shares only closed, parser-identical domain declarations."""

import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import extract
import stock_sharing as sharing


def declaration(name, body="0", type_name="Nat", kind="def"):
    return (f"/-- [fixture::{name}]\n    Source: 'fixture.rs', lines 1:0-1:1 -/\n"
            f"@[reducible]\n{kind} {name} : {type_name} := {body}\n")


def scoped(*blocks, lane="Stock"):
    return f"import {lane}.Types\nnamespace ethos\n\n" + "\n".join(blocks) + "\nend ethos\n"


def profile(source, owner, filename="Funs.lean"):
    source = sharing.normalize_qualification(source)
    actual = sharing.declarations(source, scoped=True)
    reference = sharing.declarations(owner, scoped=True)
    shared = actual.keys() & reference.keys()
    return {filename: {
        "header": sharing.digest(source[:min(d.start for d in actual.values())]),
        "shared": {name: {
            "kind": sharing.parts(actual[name])[0],
            "foreign_metadata": sharing.digest(sharing.parts(actual[name])[1]),
            "owner_metadata": sharing.digest(sharing.parts(reference[name])[1]),
        } for name in shared},
        "local": {name: sharing.parts(actual[name])[0] for name in actual.keys() - shared},
    }}


class StockSharing(unittest.TestCase):
    foreign = declaration("ethos.ἦθος.fixture")
    owner = declaration("ἦθος.fixture")
    local = declaration("Local", "1")
    source = scoped(foreign, local)
    reference = scoped(owner, lane="Correction")

    @classmethod
    def setUpClass(cls):
        variants = [cls.foreign, cls.foreign.replace(":= 0", ":=\n  0"),
                    cls.foreign.replace(":= 0", ":= 1"),
                    cls.foreign.replace(": Nat", ": Int"),
                    declaration("ethos.ἦθος.fixture", '"ethos.ἦθος one"', "String"),
                    declaration("ethos.ἦθος.fixture", '"ethos.ἦθος two"', "String")]
        codes = tuple(sharing.parts(next(iter(sharing.declarations(
            sharing.normalize_qualification(scoped(block)), scoped=True).values())))[2]
                      for block in variants)
        cls.trees = dict(zip(codes, sharing.syntax_trees(codes), strict=True))

    @classmethod
    def parse(cls, codes):
        return tuple(cls.trees[code] for code in codes)

    def reuse(self, source=None, owner=None, approved=None):
        return sharing.reuse_correction_declarations(
            self.source if source is None else source,
            self.reference if owner is None else owner, "Funs.lean",
            profile=profile(self.source, self.reference) if approved is None else approved,
            parse=self.parse)

    def test_exact_and_layout_only_bodies_reuse_the_owner(self):
        expected = scoped(self.local).replace("import Stock.Types\n",
                                              "import Stock.Types\nimport Correction.Funs\n")
        self.assertEqual(self.reuse(), expected)
        self.assertEqual(self.reuse(self.source.replace(":= 0", ":=\n  0")), expected)

    def test_changed_body_or_type_is_rejected_by_actual_lean_syntax(self):
        for changed in (self.source.replace(":= 0", ":= 1"),
                        self.source.replace(": Nat := 0", ": Int := 0")):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "syntax differs"):
                self.reuse(changed)

    def test_changed_string_literal_is_neither_rebased_nor_ignored(self):
        foreign = declaration("ethos.ἦθος.fixture", '"ethos.ἦθος one"', "String")
        owner = declaration("ἦθος.fixture", '"ethos.ἦθος one"', "String")
        source, reference = scoped(foreign), scoped(owner, lane="Correction")
        approved = profile(source, reference)
        sharing.reuse_correction_declarations(source, reference, "Funs.lean", profile=approved, parse=self.parse)
        with self.assertRaisesRegex(ValueError, "syntax differs"):
            sharing.reuse_correction_declarations(source.replace('one"', 'two"'), reference,
                                                  "Funs.lean", profile=approved, parse=self.parse)

    def test_changed_attributes_source_metadata_or_kind_are_rejected(self):
        for changed in (self.source.replace("reducible", "unknown_attribute", 1),
                        self.source.replace("fixture.rs", "other.rs", 1),
                        self.source.replace("Source:", "Unsupported:", 1),
                        self.source.replace("def ethos.ἦθος.fixture", "abbrev ethos.ἦθος.fixture", 1)):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                self.reuse(changed)
        approved = profile(self.source, self.reference)
        approved["Funs.lean"]["shared"]["ἦθος.fixture"]["unknown"] = "not allowed"
        with self.assertRaisesRegex(ValueError, "metadata profile"):
            self.reuse(approved=approved)

    def test_missing_extra_duplicate_and_undocumented_declarations_are_rejected(self):
        for changed in (scoped(self.local), self.source.replace(self.local, ""),
                        scoped(self.foreign, self.local, declaration("Extra")),
                        scoped(self.foreign, self.foreign, self.local),
                        self.source.replace("\nend ethos", "\ndef trailing : Nat := 1\nend ethos")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                self.reuse(changed)
        with self.assertRaises(ValueError):
            self.reuse(owner=scoped(self.owner, self.owner, lane="Correction"))

    def test_trailing_command_and_incomplete_lean_syntax_fail_closed(self):
        for code in ("def x : Nat := 0\n  def hidden : Nat := 1", "def x : Nat := ("):
            with self.subTest(code=code), self.assertRaisesRegex(ValueError, "syntax parser failed"):
                sharing.syntax_trees((code,))

    def test_changed_body_comments_and_preamble_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "body comments"):
            self.reuse(self.source.replace(":= 0", ":= 0 -- new comment"))
        for changed in (self.source.replace("import Stock.Types", "import Other.Types"),
                        self.source.replace("namespace ethos", "namespace another")):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                self.reuse(changed)

    def test_qualification_rebases_only_whole_code_paths(self):
        code = "ethos.ἦθος.x (ethos.ἦθος) myethos.ἦθος obj.ethos.ἦθος ethos.ἦθοςX x\u1ab0ethos.ἦθος"
        opaque = ' "ethos.ἦθος" «ethos.ἦθος» -- ethos.ἦθος\n/- ethos.ἦθος /- ethos.ἦθος -/ -/'
        expected = "ἦθος.x (ἦθος) myethos.ἦθος obj.ethos.ἦθος ethos.ἦθοςX x\u1ab0ethos.ἦθος"
        self.assertEqual(sharing.normalize_qualification(code + opaque), expected + opaque)
        for value in ('"unclosed', "«unclosed", "/- unclosed"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                sharing.normalize_qualification(value)

    def test_built_type_bridge_is_exact_and_cannot_add_unused_models_or_imports(self):
        sharing.check_type_bridge(sharing.TYPE_BRIDGE)
        for changed in (sharing.TYPE_BRIDGE + b"axiom unused : Type\n",
                        sharing.TYPE_BRIDGE + b"import Count.FunsExternal\n",
                        sharing.TYPE_BRIDGE.replace(b"Correction.Types", b"Correction.TypesExternal"),
                        sharing.TYPE_BRIDGE + b"\xff"):
            with self.subTest(changed=changed), self.assertRaisesRegex(ValueError, "type bridge"):
                sharing.check_type_bridge(changed)

    def test_external_type_obligations_are_exact_and_closed(self):
        source = "/-- [fixture] -/\naxiom ethos.ἦθος.Payload : Type\n"
        normalized = sharing.normalize_qualification(source)
        expected = {"TypesExternal_Template.lean": {name: sharing.digest(d.text) for name, d in
                    sharing.declarations(normalized, scoped=False).items()}}
        sharing.check_external_types(source, profile=expected)
        for changed in (source.replace(": Type", ": Nat"), source + source,
                        source + "/-- [extra] -/\naxiom Extra : Type\n"):
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                sharing.check_external_types(changed, profile=expected)

    def test_tracked_profile_matches_actual_raw_owner_declarations(self):
        root = Path(__file__).resolve().parent / "EthosExtract"
        for filename in ("Types.lean", "Funs.lean"):
            with self.subTest(filename=filename):
                sharing.reuse_correction_declarations((root / "Stock/raw" / filename).read_text(),
                    (root / "Correction/raw" / filename).read_text(), filename)
        sharing.check_external_types((root / "Stock/raw/TypesExternal_Template.lean").read_text())


class StockOrchestration(unittest.TestCase):
    def test_all_lanes_use_fresh_correction_before_any_owner_write(self):
        with tempfile.TemporaryDirectory() as temporary:
            proofs = Path(temporary) / "proofs"
            tracked = proofs / "EthosExtract/Correction/raw/Types.lean"
            tracked.parent.mkdir(parents=True)
            tracked.write_bytes(b"tracked owner")
            names = []

            def regenerate(_charon, _aeneas, _scratch, lane, count_raw, correction_raw, stock_raw):
                names.append(lane.name)
                self.assertEqual(tracked.read_bytes(), b"tracked owner")
                if lane.name == "Correction":
                    self.assertEqual(count_raw, {"Types.lean": b"fresh Count"})
                if lane.name == "Stock":
                    self.assertEqual(correction_raw, {"Types.lean": b"fresh Correction"})
                if lane.name in ("DelayedEvidence", "Channel"):
                    self.assertEqual(stock_raw, {"Types.lean": b"fresh Stock"})
                return {proofs / f"EthosExtract/{lane.name}/raw/Types.lean": f"fresh {lane.name}".encode()}

            with patch.object(extract, "PROOFS", proofs), \
                    patch.object(extract.sys, "argv", ["extract.py", "--write"]), \
                    patch.dict(extract.os.environ, {"ETHOS_AENEAS_ROOT": "fixture"}), \
                    patch.object(extract, "check_tools", return_value=(Path("charon"), Path("aeneas"))), \
                    patch.object(extract, "regenerate", side_effect=regenerate), \
                    patch.object(extract.sys, "stdout", io.StringIO()):
                extract.main()
            self.assertEqual(names, ["Count", "Correction", "Stock", "DelayedEvidence", "Attribution",
                                    "Channel", "Observer", "LinkedStance", "Argument", "Dokesis",
                                    "Register", "Readings"])
            self.assertEqual(tracked.read_bytes(), b"fresh Correction")

    def test_stock_only_reads_tracked_correction_and_rejects_extra_output(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Stock")
        for extra in (False, True):
            with self.subTest(extra=extra), tempfile.TemporaryDirectory() as temporary:
                root = Path(temporary)
                proofs, scratch = root / "proofs", root / "scratch"
                scratch.mkdir()
                bridge = proofs / "EthosExtract/Stock/TypesExternal.lean"
                bridge.parent.mkdir(parents=True)
                bridge.write_bytes(sharing.TYPE_BRIDGE)
                owner = proofs / "EthosExtract/Correction/raw"
                owner.mkdir(parents=True)
                for name in ("Types.lean", "Funs.lean"):
                    (owner / name).write_text("tracked " + name)

                def charon(command, **_kwargs):
                    self.assertEqual(command[command.index("-p") + 1], "ethos-infer")
                    Path(command[command.index("--dest-file") + 1]).write_text(json.dumps({"has_errors": False}))

                def emit(_aeneas, _llbc, generated, _lane):
                    for name in lane.outputs:
                        (generated / name).write_text("generated " + name)
                    if extra:
                        (generated / "FunsExternal_Template.lean").write_text("unexpected executable model")

                def reuse(source, reference, name):
                    self.assertEqual(reference, "tracked " + name)
                    return source

                with patch.object(extract, "PROOFS", proofs), \
                        patch.object(extract.subprocess, "run", side_effect=charon), \
                        patch.object(extract, "run_aeneas", side_effect=emit), \
                        patch.object(extract, "prepare_llbc", side_effect=lambda raw, target, _repo: target.write_bytes(raw.read_bytes())), \
                        patch.object(extract, "reuse_correction_declarations", side_effect=reuse), \
                        patch.object(extract, "check_external_types"):
                    if extra:
                        with self.assertRaisesRegex(ValueError, "generated file set"):
                            extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)
                    else:
                        self.assertEqual(len(extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)), 5)

    def test_stock_uses_strict_diagnostics_and_explicit_logical_namespace(self):
        lane = next(lane for lane in extract.EXTRACTIONS if lane.name == "Stock")
        with patch.object(extract.subprocess, "run") as run:
            extract.run_aeneas(Path("aeneas"), Path("stock.llbc"), Path("Generated"), lane)
        command = run.call_args.args[0]
        self.assertIn("-warnings-as-errors", command)
        self.assertEqual(command[command.index("-namespace") + 1], "ethos")
        self.assertTrue(run.call_args.kwargs["check"])


if __name__ == "__main__":
    unittest.main()
