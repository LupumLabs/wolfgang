"""Regression tests for source-preserving Greek identifier preparation."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from quote_identifiers import prepare


SCRIPT = Path(__file__).with_name("quote_identifiers.py")


class PrepareTests(unittest.TestCase):
    def test_quotes_greek_and_mixed_identifier_segments(self):
        source = "def ἦθος.ἐπικύρωσις (x : TypeΣοφός) := x"
        expected = "def «ἦθος».«ἐπικύρωσις» (x : «TypeΣοφός») := x"

        self.assertEqual(prepare(source), expected)

    def test_ascii_identifiers_and_operators_are_unchanged(self):
        source = "def ratify_count (x : U32) : Bool := x + 1 ≤ 7 && true"

        self.assertEqual(prepare(source), source)

    def test_line_and_nested_block_comments_are_unchanged(self):
        source = (
            "-- ἦθος λ Π Σ\n"
            "/- outer ἦθος /- nested ἐν Π -/ still Σ -/\n"
            "def x := True\n"
        )

        self.assertEqual(prepare(source), source)

    def test_escaped_strings_and_quoted_identifiers_are_unchanged(self):
        source = (
            'def message := "quote: \\"ἦθος\\"; Greek: ἐν"\n'
            "def existing := «ΜixedΣ»\n"
        )

        self.assertEqual(prepare(source), source)

    def test_preparation_is_idempotent(self):
        source = (
            "def ἦθος.ἐπικύρωσις (TypeΣοφός : Type) :=\n"
            '  "quoted ἐν" -- ἀσχόλιον\n'
        )
        prepared = prepare(source)

        self.assertEqual(prepare(prepared), prepared)

    def test_unterminated_constructs_are_rejected(self):
        for source in ("/- unclosed", '"unclosed', "«unclosed"):
            with self.subTest(source=source):
                with self.assertRaises(ValueError):
                    prepare(source)

    def test_ambiguous_standalone_greek_syntax_tokens_are_rejected(self):
        for token in ("λ", "Π", "Σ"):
            with self.subTest(token=token):
                with self.assertRaisesRegex(ValueError, "ambiguous Greek syntax token"):
                    prepare(token)

    def test_cli_rejects_invalid_utf8_without_creating_output(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "invalid.lean"
            destination = Path(directory) / "prepared.lean"
            source.write_bytes(b"\xff")

            completed = subprocess.run(
                [sys.executable, str(SCRIPT), str(source), str(destination)],
                capture_output=True,
                check=False,
            )

            self.assertNotEqual(completed.returncode, 0)
            self.assertFalse(destination.exists())


if __name__ == "__main__":
    unittest.main()
