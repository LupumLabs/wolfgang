"""Parser bootstrapping checks pins before a narrow build and fails closed."""

import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import lean_dependencies as dependencies
from lean_toolchain import AENEAS_COMMIT, LAKE_VERSION, LEAN_COMMIT, TOOLCHAIN
import stock_sharing as sharing
import verify


class ParserBootstrap(unittest.TestCase):
    def setUp(self):
        sharing.prepare_parser.cache_clear()
        sharing.syntax_trees.cache_clear()
        self.addCleanup(sharing.prepare_parser.cache_clear)
        self.addCleanup(sharing.syntax_trees.cache_clear)

    def test_pinned_module_build_precedes_parser_once_per_process(self):
        commands = []

        def run(command, **_kwargs):
            commands.append(command)
            return subprocess.CompletedProcess(command, 0, stdout="[]" if "build" in command else '["tree"]')

        with patch.object(sharing, "hydrate_packages", return_value=(b"manifest", {})) as hydrate, \
                patch.object(sharing, "check_unchanged") as unchanged, \
                patch.object(sharing.subprocess, "run", side_effect=run):
            self.assertEqual(sharing.syntax_trees(("def x := 0",)), ('"tree"',))
            self.assertEqual(sharing.syntax_trees(("def x := 1",)), ('"tree"',))
        self.assertEqual(commands[0], ["elan", "run", TOOLCHAIN, "lake", "build", "+Aeneas:olean"])
        self.assertEqual(sum("build" in command for command in commands), 1)
        self.assertTrue(all("--run" in command for command in commands[1:]))
        hydrate.assert_called_once_with(sharing.PROOFS)
        unchanged.assert_called_once_with(sharing.PROOFS, (b"manifest", {}))

    def test_failed_build_aborts_before_parser_and_does_not_cache_success(self):
        with patch.object(sharing, "hydrate_packages", return_value=(b"manifest", {})), \
                patch.object(sharing, "check_unchanged") as unchanged, \
                patch.object(sharing.subprocess, "run", return_value=
                             subprocess.CompletedProcess([], 1, stdout="missing dependency")) as run:
            for _ in range(2):
                with self.assertRaisesRegex(ValueError, "dependency build failed: missing dependency"):
                    sharing.syntax_trees(("def x := 0",))
        self.assertEqual(run.call_count, 2)
        self.assertTrue(all("build" in call.args[0] for call in run.call_args_list))
        unchanged.assert_not_called()

    def test_changed_cached_source_is_rejected_before_lake_configuration_runs(self):
        with patch.object(dependencies, "check_configuration", return_value=(b"manifest", {})), \
                patch.object(dependencies, "check_package_sources", side_effect=ValueError("changed source")), \
                patch.object(dependencies.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "changed source"):
                dependencies.hydrate_packages(Path("fixture"))
        run.assert_not_called()

    def test_hydration_rechecks_downloaded_sources_and_manifest(self):
        for mutate in (False, True):
            with self.subTest(mutate=mutate), tempfile.TemporaryDirectory() as temporary:
                proofs = Path(temporary)
                manifest = {"packages": [{"type": "git", "name": "fixture", "rev": "pinned"}]}
                encoded = json.dumps(manifest).encode()
                (proofs / "lake-manifest.json").write_bytes(encoded)
                checked = []

                def fetch(command, **_kwargs):
                    self.assertEqual(command[-3:], ["env", "lean", "--version"])
                    (proofs / ".lake/packages/fixture").mkdir(parents=True)
                    if mutate:
                        (proofs / "lake-manifest.json").write_bytes(b"changed")
                    return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

                def git(_proofs, *args):
                    checked.append(args[-1])
                    return "pinned" if args[-1] == "HEAD" else ""

                with patch.object(dependencies, "check_configuration", return_value=(encoded, manifest)), \
                        patch.object(dependencies.subprocess, "run", side_effect=fetch), \
                        patch.object(dependencies, "output", side_effect=git):
                    if mutate:
                        with self.assertRaisesRegex(ValueError, "changed the manifest"):
                            dependencies.hydrate_packages(proofs)
                        self.assertEqual(checked, [])
                    else:
                        dependencies.hydrate_packages(proofs)
                        self.assertEqual(checked, ["HEAD", "--untracked-files=all"])

    def test_package_sources_reject_wrong_revisions_dirty_and_symlinked_checkouts(self):
        with tempfile.TemporaryDirectory() as temporary:
            proofs = Path(temporary)
            checkout = proofs / ".lake/packages/fixture"
            checkout.mkdir(parents=True)
            manifest = {"packages": [{"type": "git", "name": "fixture", "rev": "pinned"}]}
            for answers in (["wrong"], ["pinned", "?? untracked.lean"]):
                with self.subTest(answers=answers), patch.object(dependencies, "output", side_effect=answers):
                    with self.assertRaises(ValueError):
                        dependencies.check_package_sources(proofs, manifest)
            checkout.rmdir()
            checkout.symlink_to(proofs, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "symlinked"):
                dependencies.check_package_sources(proofs, manifest, allow_missing=True)

    def test_verifier_hydrates_and_checks_packages_before_any_sharing_test(self):
        events = []
        with patch.object(verify.sys, "argv", ["verify.py"]), \
                patch.object(verify.sys, "stdout", io.StringIO()), \
                patch.object(verify, "check_configuration", return_value=(b"manifest", {})), \
                patch.object(verify, "check_minerva", side_effect=lambda: events.append("minerva")), \
                patch.object(verify, "hydrate_packages", side_effect=lambda _: events.append("hydrate")), \
                patch.object(verify, "check_unchanged", side_effect=lambda *_: events.append("checked")), \
                patch.object(verify.subprocess, "run", side_effect=lambda command, **_: events.append(command)):
            verify.main()
        self.assertEqual(events[:3], ["minerva", "hydrate", "checked"])
        sharing_index = next(index for index, value in enumerate(events)
                             if isinstance(value, list) and "test_stock_sharing.py" in value)
        self.assertGreater(sharing_index, 2)

    def test_configuration_rejects_pin_and_local_dependency_changes_before_hydration(self):
        sources = {name: (sharing.PROOFS / name).read_bytes() for name in
                   ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
        with tempfile.TemporaryDirectory() as temporary:
            proofs = Path(temporary)

            def tool(_proofs, *args):
                return (f"Lean (version 4.31.0, fixture, commit {LEAN_COMMIT}, Release)"
                        if args[-2:] == ("lean", "--version") else LAKE_VERSION)

            changes = [("lean-toolchain", b"wrong\n"),
                       ("lakefile.toml", sources["lakefile.toml"].replace(AENEAS_COMMIT.encode(), b"0" * 40)),
                       ("lake-manifest.json", sources["lake-manifest.json"].replace(AENEAS_COMMIT.encode(), b"0" * 40)),
                       ("lakefile.toml", sources["lakefile.toml"].replace(b"../../minerva/proofs", b"../../other/proofs"))]
            with patch.object(dependencies, "output", side_effect=tool):
                for name, source in sources.items():
                    (proofs / name).write_bytes(source)
                dependencies.check_configuration(proofs)
                for changed_name, changed in changes:
                    for name, source in sources.items():
                        (proofs / name).write_bytes(source)
                    (proofs / changed_name).write_bytes(changed)
                    with self.subTest(name=changed_name), self.assertRaises(ValueError):
                        dependencies.check_configuration(proofs)


if __name__ == "__main__":
    unittest.main()
