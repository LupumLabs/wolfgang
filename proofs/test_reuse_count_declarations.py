"""Shared preparation accepts only complete, identical Count declarations."""

import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import extract
import reuse_count_declarations as reuse


def declaration(name: str, value: str = "0", kind: str = "def") -> str:
    return (f"/-- [fixture::{name}]\n    Source: 'fixture.rs', lines 1:0-1:1 -/\n"
            f"@[reducible]\n{kind} {name} : Nat := {value}\n")


def scoped(*blocks: str, imports: str = "import Correction.Types\n") -> str:
    return imports + "namespace ethos\n\n" + "\n".join(blocks) + "\nend ethos\n"


class CountDeclarationReuse(unittest.TestCase):
    key = declaration(reuse.KEY)
    seal = declaration(reuse.SEAL)
    equality = declaration(reuse.KEY_EQ)
    other = declaration("CorrectionOnly", "1")

    def test_exact_reordered_types_reuse_count_and_preserve_other_text(self):
        actual = scoped(self.other, self.seal, self.key)
        count = scoped(self.key, self.seal, declaration("CountOnly"))
        result = reuse.reuse_count_declarations(actual, count, "Types.lean")
        self.assertEqual(result, actual[:actual.index(self.seal)] + "\nend ethos\n")

    def test_exact_function_reuse_adds_its_defining_import(self):
        result = reuse.reuse_count_declarations(scoped(self.equality, self.other),
                                               scoped(self.equality), "Funs.lean")
        self.assertEqual(result, scoped(self.other, imports="import Correction.Types\nimport Count.Funs\n"))

    def test_changed_body_type_attribute_or_source_comment_is_rejected(self):
        count = scoped(self.key, self.seal)
        for key in (self.key.replace(":= 0", ":= 1"), self.key.replace(": Nat", ": Bool"),
                    self.key.replace("reducible", "irreducible"), self.key.replace("fixture.rs", "other.rs")):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "differs from Count"):
                reuse.reuse_count_declarations(scoped(key, self.seal), count, "Types.lean")

    def test_missing_and_extra_shared_declarations_are_rejected(self):
        extra = declaration("UnexpectedShared")
        for actual, count in (
            (scoped(self.seal), scoped(self.key, self.seal)),
            (scoped(self.key, self.seal), scoped(self.seal)),
            (scoped(self.key, self.seal, extra), scoped(self.key, self.seal, extra)),
        ):
            with self.subTest(actual=actual), self.assertRaisesRegex(ValueError, "shared declaration set"):
                reuse.reuse_count_declarations(actual, count, "Types.lean")

    def test_duplicate_declarations_in_either_input_are_rejected(self):
        good = scoped(self.key, self.seal)
        for actual, count in ((scoped(self.key, self.key, self.seal), good),
                              (good, scoped(self.key, self.seal, self.seal)),
                              (scoped(self.key, self.seal, self.other, self.other), good)):
            with self.subTest(actual=actual), self.assertRaisesRegex(ValueError, "duplicate generated"):
                reuse.reuse_count_declarations(actual, count, "Types.lean")

    def test_undocumented_declarations_and_changed_namespace_are_rejected(self):
        good = scoped(self.key, self.seal)
        for actual in (
            good.replace("namespace ethos", "namespace another"),
            good.replace("namespace ethos", "namespace extra\nnamespace ethos"),
            good.replace("namespace ethos\n", "namespace ethos\ndef hidden : Nat := 0\n"),
            good.replace("end ethos", "opaque hidden : Nat\nend ethos"),
            good.replace(self.key, self.key + "def hidden : Nat := 0\n"),
        ):
            with self.subTest(actual=actual), self.assertRaises(ValueError):
                reuse.reuse_count_declarations(actual, good, "Types.lean")

    def test_function_import_changes_are_rejected(self):
        good = scoped(self.equality)
        for actual in (good.replace("Correction.Types", "Other.Types"),
                       good.replace("import Correction.Types\n", "import Correction.Types\n" * 2),
                       good.replace("import Correction.Types\n", "import Correction.Types\nimport Count.Funs\n")):
            with self.subTest(actual=actual), self.assertRaisesRegex(ValueError, "function imports"):
                reuse.reuse_count_declarations(actual, good, "Funs.lean")

    def test_external_template_must_be_exactly_the_existing_key_model_obligation(self):
        key = declaration(reuse.EXTERNAL_KEY_EQ, kind="axiom")
        count = key + "\n" + declaration("OtherExternal", kind="axiom")
        reuse.check_external_template(key, count)
        for actual in (key.replace(": Nat", ": Bool"), key + "\n" + key,
                       key + "\n" + declaration("NewExternal", kind="axiom")):
            with self.subTest(actual=actual), self.assertRaises(ValueError):
                reuse.check_external_template(actual, count)

    def test_tracked_raw_profile_matches_count_exactly(self):
        root = Path(__file__).resolve().parent / "EthosExtract"
        for filename in ("Types.lean", "Funs.lean"):
            with self.subTest(filename=filename):
                reuse.reuse_count_declarations((root / "Correction/raw" / filename).read_text(),
                                               (root / "Count/raw" / filename).read_text(), filename)
        reuse.check_external_template((root / "Correction/raw/FunsExternal_Template.lean").read_text(),
                                      (root / "Count/raw/FunsExternal_Template.lean").read_text())

    def test_all_lane_adoption_compares_against_fresh_count_before_writing(self):
        def files(lane, version):
            return {
                "Types.lean": scoped(declaration(reuse.KEY, version), declaration(reuse.SEAL, version),
                                     declaration(lane + "Only"), imports=f"import {lane}.TypesExternal\n"),
                "Funs.lean": scoped(declaration(reuse.KEY_EQ, version), declaration(lane + "Function"),
                                    imports=f"import {lane}.Types\n"),
                "TypesExternal_Template.lean": "-- no fixture type obligations\n",
                "FunsExternal_Template.lean": declaration(reuse.EXTERNAL_KEY_EQ, version, "axiom"),
            }

        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            proofs = repo / "proofs"
            tracked = proofs / "EthosExtract/Count/raw"
            tracked.mkdir(parents=True)
            old_count, fresh_count = files("Count", "0"), files("Count", "1")
            for name, source in old_count.items():
                (tracked / name).write_text(source)

            def charon(command, **_kwargs):
                Path(command[command.index("--dest-file") + 1]).write_text(json.dumps({"has_errors": False}))
                return subprocess.CompletedProcess(command, 0)

            def emit(_aeneas, _llbc, generated, lane):
                if lane.name == "Correction":
                    self.assertEqual((tracked / "Types.lean").read_text(), old_count["Types.lean"])
                for name, source in files(lane.name, "1").items():
                    (generated / name).write_text(source)

            with patch.object(extract, "PROOFS", proofs), patch.object(extract, "REPO", repo), \
                    patch.object(extract, "EXTRACTIONS", extract.EXTRACTIONS[:2]), \
                    patch.object(extract.sys, "argv", ["extract.py", "--write"]), \
                    patch.dict(extract.os.environ, {"ETHOS_AENEAS_ROOT": "fixture"}), \
                    patch.object(extract, "check_tools", return_value=(Path("charon"), Path("aeneas"))), \
                    patch.object(extract.subprocess, "run", side_effect=charon), \
                    patch.object(extract, "run_aeneas", side_effect=emit), \
                    patch.object(extract, "prepare_llbc", side_effect=lambda raw, target, _repo: target.write_bytes(raw.read_bytes())), \
                    patch.object(extract.sys, "stdout", io.StringIO()):
                extract.main()

            self.assertEqual((tracked / "Types.lean").read_text(), fresh_count["Types.lean"])
            correction = files("Correction", "1")
            for name in ("Types.lean", "Funs.lean"):
                expected = extract.prepare(reuse.reuse_count_declarations(correction[name], fresh_count[name], name))
                self.assertEqual((proofs / "EthosExtract/Correction" / name).read_text(), expected)


if __name__ == "__main__":
    unittest.main()
