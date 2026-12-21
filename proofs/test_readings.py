"""Exercise the source and declaration boundary of the private readings lane."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import readings
from source_identity import read_llbc
from test_source_identity import document, without_names, workspace


def ident(name):
    return {"Ident": [name, 0]}


class ReadingsOrigin(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.base = Path(temporary.name).resolve()
        self.repo = workspace(self.base)
        self.source = self.repo / readings.SOURCE
        self.source.parent.mkdir()
        self.source.write_bytes(b"// current integration test\n")
        self.metadata = {"workspace_root": str(self.repo), "packages": [{
            "name": "ethos", "manifest_path": str(self.repo / "crates/ethos/Cargo.toml"),
            "targets": [{"name": readings.TARGET, "kind": ["test"], "crate_types": ["bin"],
                         "src_path": str(self.source)}],
        }]}

    def llbc(self):
        value = document((readings.TARGET, {"Local": str(self.source)}))
        translated = value["translated"]
        translated["crate_name"] = readings.TARGET
        translated["files"][0]["contents"] = self.source.read_bytes().decode("utf-8")
        translated["fun_decls"] = [None] + [{
            "item_meta": {"name": [ident(readings.TARGET), ident(name)], "is_local": True,
                          "opacity": "Transparent", "span": {"data": {"file_id": 0}}},
            "body": {"Structured": {"source_marker": name}},
        } for name in readings.FUNCTIONS]
        return value

    def test_cargo_target_matches_the_exact_package_and_source(self):
        with patch.object(readings.subprocess, "check_output",
                          return_value=json.dumps(self.metadata)) as command:
            self.assertEqual(readings.target_source(self.repo), self.source)
        self.assertIn("--offline", command.call_args.args[0])
        self.assertIn("--locked", command.call_args.args[0])

    def test_wrong_cargo_origin_is_rejected(self):
        target = ("packages", 0, "targets", 0)
        for path, replacement in (
            (("workspace_root",), str(self.base)),
            (("packages", 0, "name"), "other"),
            (("packages", 0, "manifest_path"), str(self.repo / "crates/ethos-infer/Cargo.toml")),
            (("packages", 0, "targets"), self.metadata["packages"][0]["targets"] * 2),
            (target + ("name",), "other"),
            (target + ("kind",), ["bin"]),
            (target + ("crate_types",), ["lib"]),
            (target + ("src_path",), str(self.repo / "crates/ethos/src/lib.rs")),
        ):
            changed = deepcopy(self.metadata)
            owner = changed
            for key in path[:-1]:
                owner = owner[key]
            owner[path[-1]] = replacement
            with self.subTest(path=path), self.assertRaises(ValueError):
                readings.target_source(self.repo, metadata=changed)

    def test_the_target_file_cannot_be_redirected(self):
        self.source.unlink()
        self.source.symlink_to(self.repo / "crates/ethos/src/lib.rs")
        with self.assertRaisesRegex(ValueError, "declared file"):
            readings.target_source(self.repo, metadata=self.metadata)

    def test_every_helper_must_have_a_local_transparent_structured_body(self):
        original = self.llbc()
        readings.check_target_document(original, self.source)
        for index, name in enumerate(readings.FUNCTIONS, start=1):
            changed = deepcopy(original)
            del changed["translated"]["fun_decls"][index]
            with self.subTest(name=name, defect="missing"), self.assertRaises(ValueError):
                readings.check_target_document(changed, self.source)

            for key, replacement in (("is_local", False), ("opacity", "Opaque")):
                changed = deepcopy(original)
                changed["translated"]["fun_decls"][index]["item_meta"][key] = replacement
                with self.subTest(name=name, field=key), self.assertRaises(ValueError):
                    readings.check_target_document(changed, self.source)

            for body in (None, {"Opaque": None}, {"Structured": None}):
                changed = deepcopy(original)
                changed["translated"]["fun_decls"][index]["body"] = body
                with self.subTest(name=name, body=body), self.assertRaises(ValueError):
                    readings.check_target_document(changed, self.source)

    def test_helper_names_and_source_spans_are_exact(self):
        original = self.llbc()
        helper = readings.FUNCTIONS[0]
        for name in ([ident("ethos"), ident(helper)],
                     [ident(readings.TARGET), ident("nested"), ident(helper)],
                     [ident(readings.TARGET), {"Ident": [helper, 1]}],
                     [ident(readings.TARGET), ident("other")]):
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][1]["item_meta"]["name"] = name
            with self.subTest(name=name), self.assertRaises(ValueError):
                readings.check_target_document(changed, self.source)

        for file_id in (1, False):
            changed = deepcopy(original)
            changed["translated"]["fun_decls"][1]["item_meta"]["span"]["data"]["file_id"] = file_id
            with self.subTest(file_id=file_id), self.assertRaises(ValueError):
                readings.check_target_document(changed, self.source)

        original["translated"]["fun_decls"].append(original["translated"]["fun_decls"][1])
        with self.assertRaises(ValueError):
            readings.check_target_document(original, self.source)

    def test_wrong_crate_or_stale_source_is_rejected(self):
        for text in ("// stale\n", "// current integration test\r\n"):
            changed = self.llbc()
            changed["translated"]["files"][0]["contents"] = text
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "current target source"):
                readings.check_target_document(changed, self.source)
        changed = self.llbc()
        changed["translated"]["crate_name"] = "ethos"
        with self.assertRaisesRegex(ValueError, "wrong crate"):
            readings.check_target_document(changed, self.source)

    def test_preparation_preserves_everything_except_the_logical_filename(self):
        original = self.base / "original.llbc"
        prepared = self.base / "prepared.llbc"
        value = self.llbc()
        raw = json.dumps(value, ensure_ascii=False, indent=2).encode("utf-8")
        original.write_bytes(raw)
        with patch.object(readings, "target_source", return_value=self.source):
            readings.prepare_readings_llbc(original, prepared, self.repo)
            with self.assertRaisesRegex(ValueError, "retain original"):
                readings.prepare_readings_llbc(original, original, self.repo)
        actual = read_llbc(prepared)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(actual["translated"]["files"][0]["name"], {"Local": str(readings.SOURCE)})
        self.assertEqual(without_names(actual), without_names(value))

    def test_the_crate_label_cannot_admit_another_file(self):
        value = self.llbc()
        value["translated"]["files"][0]["name"] = {"Local": str(self.repo / "crates/ethos/src/lib.rs")}
        original = self.base / "original.llbc"
        original.write_text(json.dumps(value), encoding="utf-8")
        with patch.object(readings, "target_source", return_value=self.source):
            with self.assertRaisesRegex(ValueError, "outside declared readings root"):
                readings.prepare_readings_llbc(original, self.base / "prepared.llbc", self.repo)


class ReadingsDeclarations(unittest.TestCase):
    raw = Path(__file__).resolve().parent / "EthosExtract/Readings/raw"

    def generated(self, filename):
        return (self.raw / filename).read_bytes().decode("utf-8")

    def with_extra_command(self, filename, command):
        source = self.generated(filename)
        tail = "\nend readings\n"
        self.assertTrue(source.endswith(tail))
        return source.removesuffix(tail) + "\n" + command + tail

    def test_approved_declarations_keep_their_emitted_text(self):
        for filename in readings.LOCAL:
            generated = self.generated(filename)
            self.assertEqual(readings.check_local_declarations(generated, filename), generated)

    def test_changed_imports_names_and_kinds_are_rejected(self):
        for filename, name, kind, different_kind in (
            ("Types.lean", "Scope", "structure", "inductive"),
            ("Types.lean", "Role", "inductive", "structure"),
            ("Funs.lean", "same_scope", "def", "opaque"),
        ):
            source = self.generated(filename)
            for changed in (
                source.replace("import Aeneas\n", "import Aeneas\nimport Register.Types\n"),
                source.replace(f"{kind} {name}", f"{different_kind} {name}"),
                source.replace(f"{kind} {name}", f"{kind} renamed"),
                source.replace("end readings\n", "end other\n"),
            ):
                with self.subTest(filename=filename, name=name), self.assertRaises(ValueError):
                    readings.check_local_declarations(changed, filename)

    def test_missing_duplicate_and_extra_declarations_are_rejected(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        first = source[source.index("/-- [readings::same_scope]"):
                       source.index("/-- [readings::same_proposition]")]
        for replacement in ("", first * 2, first + "/-- Unexpected -/\ndef extra : Bool := true\n\n"):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                readings.check_local_declarations(source.replace(first, replacement), filename)

    def test_hidden_trailing_commands_are_rejected_in_both_files(self):
        for filename in readings.LOCAL:
            for command in (
                "private def hidden := true\n",
                "  def hidden := true\n",
                "@[simp] theorem hidden : True := trivial\n",
                "set_option autoImplicit false\n",
                'syntax "hidden" : command\n',
            ):
                changed = self.with_extra_command(filename, command)
                with self.subTest(filename=filename, command=command), self.assertRaises(ValueError):
                    readings.check_local_declarations(changed, filename)

    def test_modified_and_wrapped_declarations_are_rejected(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        for wrapper in ("private\n", "set_option autoImplicit false in\n",
                        "section hidden\n"):
            changed = source.replace("def same_scope", wrapper + "def same_scope", 1)
            with self.subTest(wrapper=wrapper), self.assertRaises(ValueError):
                readings.check_local_declarations(changed, filename)

    def test_unexpected_inductive_attributes_are_rejected(self):
        filename = "Types.lean"
        source = self.generated(filename)
        for attributes in ("", "@[discriminant other]\n", "@[discriminant isize, simp]\n"):
            changed = source.replace("@[discriminant isize]\n", attributes, 1)
            with self.subTest(attributes=attributes), self.assertRaisesRegex(ValueError, "modifiers"):
                readings.check_local_declarations(changed, filename)

    def test_discriminant_attribute_is_rejected_on_fields_and_constructors(self):
        filename = "Types.lean"
        source = self.generated(filename)
        for anchor, decorated in (
            ("  deed : Std.U8\n", "  @[discriminant isize] deed : Std.U8\n"),
            ("| DeclarationMade : Role\n", "| @[discriminant isize] DeclarationMade : Role\n"),
        ):
            changed = source.replace(anchor, decorated, 1)
            self.assertNotEqual(changed, source)
            with self.subTest(anchor=anchor), self.assertRaisesRegex(
                ValueError, "unexpected generated syntax Lean.Parser.Term.attributes",
            ):
                readings.check_local_declarations(changed, filename)

    def test_unsigned_literals_require_the_emitted_numeric_form(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        for suffix in ("#u8", "#u16", "#u32", "#u64", "#usize"):
            number = "8" if suffix == "#usize" else "0"
            original = f"{number}{suffix}"
            self.assertIn(original, source)
            for literal in (number, f"outside_c{suffix}", f"{number} {suffix}"):
                changed = source.replace(original, literal, 1)
                with self.subTest(original=original, literal=literal), self.assertRaises(ValueError):
                    readings.check_local_declarations(changed, filename)

    def test_dotted_cast_targets_require_an_emitted_width(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        for primitive, target, operand, rejected in (
            ("UScalar.cast", ".U32", "allocation.first.weight", (".U8", ".«U32»")),
            ("IScalar.cast", ".I32", "neither", (".I16", ".I64", ".«I32»")),
        ):
            original = f"{primitive} {target} {operand}"
            self.assertIn(original, source)
            for width in rejected:
                changed = source.replace(original, f"{primitive} {width} {operand}", 1)
                with self.subTest(target=target, width=width), self.assertRaisesRegex(
                    ValueError, "unexpected generated syntax Lean.Parser.Term.dotIdent",
                ):
                    readings.check_local_declarations(changed, filename)

    def test_emitted_operators_still_check_their_operands(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        for original, replacement in (
            ("then ok 8#u8", "then ok (by exact 8#u8)"),
            ("¬ judgment.accepts", "¬ (by exact true)"),
            ("ok (b != b1)", "ok ((by exact false) != b1)"),
            ("ok (b != b1)", "ok (b != (by exact true))"),
            ("first_name && second_name", "(by exact first_name) && second_name"),
            ("first_name && second_name", "first_name && (by exact second_name)"),
            ("(¬ scope.unary) ||", "(by exact true) ||"),
            ("source.unary.first) || b)", "source.unary.first) || (by exact b))"),
            ("non_thesis &&& own", "(by exact non_thesis) &&& own"),
            ("non_thesis &&& own", "non_thesis &&& (by exact own)"),
            ("other ||| last", "(by exact other) ||| last"),
            ("other ||| last", "other ||| (by exact last)"),
            ("step ^^^ mask", "(by exact step) ^^^ mask"),
            ("step ^^^ mask", "step ^^^ (by exact mask)"),
            ("4294967295#u32,", "(by exact 4294967295#u32),"),
            ("Array.make 8#usize", "Array.make (by exact 8#usize)"),
            ("~~~ i1", "~~~ (by exact i1)"),
            ("let numerator ← i1 * i2", "let numerator ← (by exact i1) * i2"),
            ("let numerator ← i1 * i2", "let numerator ← i1 * (by exact i2)"),
            ("ok (numerator >= i5)", "ok ((by exact numerator) >= i5)"),
            ("ok (numerator >= i5)", "ok (numerator >= (by exact i5))"),
            ("correct <= incorrect", "(by exact correct) <= incorrect"),
            ("correct <= incorrect", "correct <= (by exact incorrect)"),
            ("UScalar.cast .U64 share.awards", "UScalar.cast .U64 (by exact share.awards)"),
            ("IScalar.cast .I32 neither", "IScalar.cast .I32 (by exact neither)"),
        ):
            self.assertIn(original, source)
            changed = source.replace(original, replacement, 1)
            with self.subTest(replacement=replacement), self.assertRaisesRegex(
                ValueError, "unexpected generated syntax Lean.Parser.Term.byTactic",
            ):
                readings.check_local_declarations(changed, filename)

    def test_nested_definitions_and_tactics_are_outside_the_emitted_forms(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        start = source.index("def same_scope")
        end = source.index("/-- [readings::same_proposition]")
        for body in ("true\nwhere\n  hidden := false", "by\n  exact true"):
            changed = source[:start] + f"def same_scope : Bool := {body}\n\n" + source[end:]
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, "generated syntax"):
                readings.check_local_declarations(changed, filename)

    def test_option_discard_is_admitted_only_in_a_match_pattern(self):
        filename = "Funs.lean"
        source = self.generated(filename)
        original = "| some _ => ok o\n"
        self.assertIn(original, source)
        for replacement in (
            "| none _ => ok o",
            "| _ => ok o",
            "| some _ => ok _",
            "| some _ => by exact o",
        ):
            changed = source.replace(original, replacement + "\n", 1)
            with self.subTest(replacement=replacement), self.assertRaisesRegex(
                ValueError, "unexpected generated syntax",
            ):
                readings.check_local_declarations(changed, filename)

    def test_content_outside_the_exact_namespace_end_is_rejected(self):
        for filename in readings.LOCAL:
            changed = self.generated(filename) + "  def hidden := true\n"
            with self.subTest(filename=filename), self.assertRaisesRegex(ValueError, "envelope"):
                readings.check_local_declarations(changed, filename)


if __name__ == "__main__":
    unittest.main()
