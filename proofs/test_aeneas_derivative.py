"""Exact derivative and Correction diagnostic guards reject unreviewed drift."""

import hashlib
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import aeneas_derivative as derivative
import extract


class DerivativeGuard(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name).resolve()
        self.root = self.directory / "aeneas"
        self.root.mkdir()
        charon = self.root / "charon"
        charon.mkdir()
        (charon / "library.ml").write_text("original\n")
        self.charon_commit = self.initialize(charon)
        (self.root / ".gitignore").write_text("/charon\n/bin\n")
        (self.root / "charon-pin").write_text(self.charon_commit + "\n")
        self.source = self.root / "source.ml"
        self.source.write_text("original\n")
        self.aeneas_commit = self.initialize(self.root)
        self.source.write_text("patched\n")
        patch_file = self.directory / "approved.patch"
        patch_file.write_bytes(derivative.git(self.root, "diff", "--binary", "--full-index", "HEAD"))
        patcher = patch.object(derivative, "PATCH", patch_file)
        patcher.start()
        self.addCleanup(patcher.stop)

    @staticmethod
    def initialize(root):
        def run(*args):
            subprocess.run(["git", "-C", str(root), *args], check=True, capture_output=True)
        run("init", "--quiet")
        run("config", "user.email", "fixture@example.invalid")
        run("config", "user.name", "Proof fixture")
        run("add", ".")
        run("commit", "--quiet", "-m", "fixture")
        return derivative.git(root, "rev-parse", "HEAD").decode().strip()

    def check(self):
        derivative.check_source(self.root, self.aeneas_commit, self.charon_commit)

    def test_exact_patch_accepts_staged_or_unstaged(self):
        self.check()
        derivative.git(self.root, "add", "source.ml")
        self.check()

    def test_wrong_base_is_rejected(self):
        for aeneas, charon in (("0" * 40, self.charon_commit), (self.aeneas_commit, "0" * 40)):
            with self.subTest(aeneas=aeneas, charon=charon), self.assertRaises(ValueError):
                derivative.check_source(self.root, aeneas, charon)

    def test_missing_or_different_patch_is_rejected(self):
        for value in ("original\n", "patched\nextra\n"):
            self.source.write_text(value)
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.check()

    def test_additional_source_or_charon_change_is_rejected(self):
        for relative in ("charon-pin", "charon/library.ml", ".gitignore"):
            source = self.root / relative
            original = source.read_bytes()
            source.write_bytes(original + b"extra\n")
            with self.subTest(path=relative), self.assertRaises(ValueError):
                self.check()
            source.write_bytes(original)

    def test_untracked_inputs_are_rejected(self):
        for relative in ("extra.ml", "charon/extra.ml"):
            source = self.root / relative
            source.write_text("unreviewed\n")
            with self.subTest(path=relative), self.assertRaises(ValueError):
                self.check()
            source.unlink()

    def test_response_lanes_require_explicit_derivative(self):
        for arguments in ([], ["--lane", "all"], ["--lane", "correction"], ["--lane", "stock"],
                          ["--lane", "delayed-evidence"], ["--lane", "attribution"],
                          ["--lane", "channel"], ["--lane", "observer"],
                          ["--lane", "linked-stance"], ["--lane", "argument"],
                          ["--lane", "dokesis"], ["--lane", "register"], ["--lane", "readings"]):
            with self.subTest(arguments=arguments), \
                    patch.dict(os.environ, {}, clear=True), \
                    patch.object(extract.sys, "argv", ["extract.py", *arguments]), \
                    patch.object(extract, "check_tools") as check_tools:
                with self.assertRaisesRegex(ValueError, "Correction, Stock, DelayedEvidence, Attribution, Channel, Observer, LinkedStance, Argument, Dokesis, Register and Readings require ETHOS_AENEAS_ROOT"):
                    extract.main()
                check_tools.assert_not_called()

    def test_count_retains_original_emitter_without_derivative(self):
        charon, aeneas = self.directory / "charon", self.directory / "original-aeneas"
        with patch.dict(os.environ, {}, clear=True), \
                patch.object(extract.sys, "argv", ["extract.py", "--lane", "count"]), \
                patch.object(extract, "check_base_tools", return_value=(charon, aeneas)) as check_base, \
                patch.object(extract, "check_derivative_source") as check_derivative, \
                patch.object(extract, "regenerate", return_value={}) as regenerate:
            extract.main()
        check_base.assert_called_once_with(False)
        check_derivative.assert_not_called()
        self.assertEqual(regenerate.call_count, 1)
        self.assertEqual(regenerate.call_args.args[:2], (charon, aeneas))
        self.assertEqual(regenerate.call_args.args[3].name, "Count")

    def test_source_built_waives_only_the_binary_hash(self):
        (self.root / "bin").mkdir()
        binary = self.root / "bin" / "aeneas"
        binary.write_bytes(b"independent build")
        with self.assertRaises(ValueError):
            derivative.check_binary(self.root, False)
        self.assertEqual(derivative.check_binary(self.root, True), binary)
        with patch.object(derivative, "PATCHED_SHA256", hashlib.sha256(binary.read_bytes()).hexdigest()):
            self.assertEqual(derivative.check_binary(self.root, False), binary)

        original = self.directory / "original"
        for relative in ("bin/aeneas", "charon/bin/charon", "charon/bin/charon-driver"):
            path = original / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(b"independent base build")
        (original / "charon-pin").write_text(self.charon_commit + "\n")
        with patch.dict(os.environ, {"AENEAS_ROOT": str(original), "ETHOS_AENEAS_ROOT": str(self.root)}), \
                patch.object(extract, "AENEAS_COMMIT", self.aeneas_commit), \
                patch.object(extract, "CHARON_COMMIT", self.charon_commit):
            def check_tools():
                with patch.object(extract, "read_command", side_effect=[
                        self.aeneas_commit, "", self.charon_commit, "", extract.CHARON_RUST]):
                    return extract.check_tools(True)
            self.assertEqual(check_tools(), (original / "charon/bin/charon", binary))
            self.source.write_text("unreviewed\n")
            with self.assertRaises(ValueError):
                check_tools()


class CorrectionDiagnostics(unittest.TestCase):
    diagnostics = ("[Info ] Imported: fixture.llbc\n[Warn ] " +
                   extract.ITERATOR_SIZE_HINT_WARNING + "\n\n[Info ] Generated: Funs.lean\n")

    def test_exact_plain_or_colored_warning_is_accepted(self):
        for text in (self.diagnostics, self.diagnostics.replace("Warn", "\x1b[93mWarn\x1b[39m")):
            with self.subTest(text=text):
                extract.check_correction_diagnostics(text)

    def test_missing_duplicate_changed_additional_and_malformed_diagnostics_are_rejected(self):
        for text in (
            "", "[Info ] Generated: Funs.lean\n",
            self.diagnostics + self.diagnostics,
            self.diagnostics.replace("size_hint", "next"),
            self.diagnostics.replace("lines 42:0-42:24", "lines 42:0-42:25"),
            self.diagnostics.replace("line 2868", "line 2869"),
            self.diagnostics.replace("Compiler source: extract/Extract.ml, line 2868\n", ""),
            self.diagnostics + "[Warn ] additional warning\n",
            self.diagnostics + "[Error] translation failed\n",
            self.diagnostics + "[Unknown] diagnostic\n",
            self.diagnostics.replace("[Warn ]", "[Warn"),
            self.diagnostics + "unclassified continuation\n",
            self.diagnostics + "[Info ] \x1b[2Junrecognized escape\n",
        ):
            with self.subTest(text=text), self.assertRaises(ValueError):
                extract.check_correction_diagnostics(text)

    def test_count_retains_warnings_as_errors(self):
        with patch.object(extract.subprocess, "run") as run, \
                patch.object(extract, "check_correction_diagnostics") as check:
            extract.run_aeneas(Path("aeneas"), Path("count.llbc"), Path("Generated"), extract.EXTRACTIONS[0])
        self.assertIn("-warnings-as-errors", run.call_args.args[0])
        self.assertTrue(run.call_args.kwargs["check"])
        check.assert_not_called()

    def test_correction_captures_replays_and_checks_diagnostics(self):
        result = subprocess.CompletedProcess(["aeneas"], 0, stdout=self.diagnostics)
        output = io.StringIO()
        with patch.object(extract.subprocess, "run", return_value=result) as run, \
                patch.object(extract.sys, "stdout", output):
            extract.run_aeneas(Path("aeneas"), Path("correction.llbc"), Path("Generated"), extract.EXTRACTIONS[1])
        self.assertNotIn("-warnings-as-errors", run.call_args.args[0])
        self.assertEqual(run.call_args.kwargs["stdout"], subprocess.PIPE)
        self.assertEqual(run.call_args.kwargs["stderr"], subprocess.STDOUT)
        self.assertEqual(output.getvalue(), self.diagnostics)

    def test_nonzero_exit_is_rejected_even_with_the_exact_warning(self):
        result = subprocess.CompletedProcess(["aeneas"], 2, stdout=self.diagnostics)
        with patch.object(extract.subprocess, "run", return_value=result), \
                patch.object(extract.sys, "stdout", io.StringIO()), \
                patch.object(extract, "check_correction_diagnostics") as check:
            with self.assertRaises(subprocess.CalledProcessError):
                extract.run_aeneas(Path("aeneas"), Path("correction.llbc"), Path("Generated"), extract.EXTRACTIONS[1])
        check.assert_not_called()

    def test_success_exit_does_not_waive_diagnostic_checks(self):
        result = subprocess.CompletedProcess(["aeneas"], 0, stdout="[Warn ] unreviewed\n")
        with patch.object(extract.subprocess, "run", return_value=result), \
                patch.object(extract.sys, "stdout", io.StringIO()):
            with self.assertRaises(ValueError):
                extract.run_aeneas(Path("aeneas"), Path("correction.llbc"), Path("Generated"), extract.EXTRACTIONS[1])


if __name__ == "__main__":
    unittest.main()
