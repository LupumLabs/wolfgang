"""Reject RQ35 fixtures that drift from their digests, the bundle or `c1Rows`."""

import contextlib
import hashlib
import io
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import rq35_fixtures as fixtures


class TrackedFixtures(unittest.TestCase):
    def test_tracked_copies_carry_the_manifest_digests(self):
        tracked = fixtures.check_tracked()
        self.assertEqual(sorted(tracked), sorted(fixtures.FILES))
        self.assertEqual(len(tracked["correction_thresholds_w1.bin"]), 35528)
        self.assertEqual(len(tracked["correction_thresholds_w2.bin"]), 64963)
        self.assertEqual(len(tracked["plant_computed_w1.bin"]), 3348)

    def test_computed_plant_is_c1_rows(self):
        plant = fixtures.check_tracked()["plant_computed_w1.bin"]
        text = fixtures.LEAN.read_text(encoding="utf-8")
        self.assertEqual(fixtures.check_plant(plant, text), 25947)
        self.assertEqual(len(fixtures.lean_rows(text)), 279)
        self.assertEqual(sum(map(len, fixtures.decode_plant(plant).values())), 4423)


class Rejections(unittest.TestCase):
    def setUp(self):
        self.plant = fixtures.check_tracked()["plant_computed_w1.bin"]
        self.text = fixtures.LEAN.read_text(encoding="utf-8")

    def test_altered_tracked_copy_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory)
            shutil.copytree(fixtures.REPO / fixtures.FIXTURES, repo / fixtures.FIXTURES)
            path = repo / fixtures.FIXTURES / "correction_thresholds_w1.bin"
            data = bytearray(path.read_bytes()); data[-1] ^= 1; path.write_bytes(bytes(data))
            with self.assertRaisesRegex(ValueError, "correction_thresholds_w1.bin: SHA-256"):
                fixtures.check_tracked(repo)

    def test_flipped_successor_bit_is_named_by_its_row(self):
        changed = bytearray(self.plant)
        changed[(5 * 3 + 0) * 12] ^= 1 << 4  # state 5, mean target, successor 4 removed
        with self.assertRaisesRegex(ValueError, r"row \(5, Mean\)"):
            fixtures.check_plant(bytes(changed), self.text)

    def test_padding_bit_is_rejected(self):
        changed = bytearray(self.plant)
        changed[11] |= 0b1000_0000
        with self.assertRaisesRegex(ValueError, "padding bit"):
            fixtures.check_plant(bytes(changed), self.text)

    def test_altered_or_missing_lean_row_is_rejected(self):
        altered = self.text.replace("⟨3, .Mean, [2]⟩", "⟨3, .Mean, [1]⟩", 1)
        self.assertNotEqual(altered, self.text)
        with self.assertRaisesRegex(ValueError, r"row \(3, Mean\)"):
            fixtures.check_plant(self.plant, altered)
        missing = self.text.replace("  ⟨3, .Mean, [2]⟩,\n", "", 1)
        self.assertNotEqual(missing, self.text)
        with self.assertRaisesRegex(ValueError, "278 c1Rows rows"):
            fixtures.check_plant(self.plant, missing)


class Bundle(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.bundle = Path(self.temporary.name)
        (self.bundle / "data").mkdir()
        self.tracked = fixtures.check_tracked()
        files = []
        for name, data in self.tracked.items():
            (self.bundle / "data" / name).write_bytes(data)
            files.append({"path": f"data/{name}", "bytes": len(data),
                          "sha256": hashlib.sha256(data).hexdigest()})
        self.manifest = {"files": files}
        self.write_manifest()

    def write_manifest(self):
        (self.bundle / "manifest.json").write_text(json.dumps(self.manifest), encoding="utf-8")

    def test_matching_bundle_is_accepted(self):
        fixtures.check_bundle(self.bundle, self.tracked)

    def test_manifest_with_another_digest_is_rejected(self):
        self.manifest["files"][0]["sha256"] = "0" * 64
        self.write_manifest()
        with self.assertRaisesRegex(ValueError, "manifest.json"):
            fixtures.check_bundle(self.bundle, self.tracked)

    def test_bundle_file_off_its_manifest_is_rejected(self):
        path = self.bundle / "data" / "plant_computed_w1.bin"
        path.write_bytes(path.read_bytes() + b"\0")
        with self.assertRaisesRegex(ValueError, "differs from its manifest entry"):
            fixtures.check_bundle(self.bundle, self.tracked)

    def test_tracked_copy_off_the_bundle_is_rejected(self):
        tracked = dict(self.tracked, **{"plant_computed_w1.bin": b""})
        with self.assertRaisesRegex(ValueError, "differs from the bundle"):
            fixtures.check_bundle(self.bundle, tracked)

    def test_write_validates_the_whole_bundle_before_writing(self):
        repo = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, repo, True)
        (repo / fixtures.FIXTURES).mkdir(parents=True)
        for name, data in self.tracked.items():
            (repo / fixtures.FIXTURES / name).write_bytes(data)
        saved = fixtures.REPO
        fixtures.REPO = repo
        self.addCleanup(setattr, fixtures, "REPO", saved)
        for name in self.tracked:
            (repo / fixtures.FIXTURES / name).write_bytes(b"stale")
        last = list(self.tracked)[-1]
        path = self.bundle / "data" / last
        path.write_bytes(path.read_bytes() + b"\0")
        with self.assertRaisesRegex(ValueError, "differs from its manifest entry"):
            fixtures.main(["--write", "--bundle", str(self.bundle)])
        for name in self.tracked:
            self.assertEqual((repo / fixtures.FIXTURES / name).read_bytes(), b"stale", name)
        path.write_bytes(self.tracked[last])
        with contextlib.redirect_stdout(io.StringIO()) as out:
            fixtures.main(["--write", "--bundle", str(self.bundle)])
        self.assertIn("adopted", out.getvalue())
        for name, data in self.tracked.items():
            self.assertEqual((repo / fixtures.FIXTURES / name).read_bytes(), data, name)


class CommandLine(unittest.TestCase):
    """The default run needs no bundle; an explicit or written bundle must exist."""

    def setUp(self):
        self.saved = fixtures.BUNDLE
        fixtures.BUNDLE = Path("docs/lit-review/no-such-bundle")
        self.missing = Path(tempfile.mkdtemp()) / "absent"

    def tearDown(self):
        fixtures.BUNDLE = self.saved

    def test_default_run_without_the_bundle_checks_digests_and_plant(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            fixtures.main([])
        self.assertIn("match their digests, bundle absent", out.getvalue())
        self.assertIn("c1Rows", out.getvalue())

    def test_explicit_missing_bundle_is_refused(self):
        with self.assertRaisesRegex(FileNotFoundError, "no manifest.json"):
            fixtures.main(["--bundle", str(self.missing)])

    def test_write_without_a_bundle_is_refused(self):
        with self.assertRaisesRegex(FileNotFoundError, "--write needs the bundle"):
            fixtures.main(["--write"])


if __name__ == "__main__":
    unittest.main()
