"""Typed source identities preserve complete paths and all non-name data."""

from copy import deepcopy
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import extract
import source_identity as source


def workspace(base):
    repo = base / "workspace"
    repo.mkdir(parents=True)
    dependencies = []
    for package, logical in source.PATH_CRATES.items():
        dependencies.append(f'{package} = {{ path = "{logical}" }}')
        root = repo / logical
        (root / "src/a").mkdir(parents=True)
        (root / "src/b").mkdir(parents=True)
        (root / "Cargo.toml").write_text(f'[package]\nname = "{package}"\nversion = "0.1.0"\n')
        for relative in ("src/lib.rs", "src/a/mod.rs", "src/b/mod.rs"):
            (root / relative).write_text("pub fn value() -> u32 { 1 }\n")
    (repo / "Cargo.toml").write_text("[workspace.dependencies]\n" + "\n".join(dependencies) + "\n")
    return repo


def document(*entries):
    return {"charon_version": source.CHARON_VERSION, "has_errors": False, "translated": {
        "files": [{"id": index, "name": name, "crate_name": crate, "contents": "unaltered\nsource"}
                  for index, (crate, name) in enumerate(entries)],
        "options": {"dest_file": "/physical/scratch/unchanged.llbc"},
        "fun_decls": [{"span": {"file_id": 0, "beg": {"line": 7, "col": 3},
                                "end": {"line": 8, "col": 9}},
                       "body": {"literal": "/physical/minerva/src/lib.rs", "flag": True, "number": 1}}]}}


def without_names(value):
    value = deepcopy(value)
    for entry in value["translated"]["files"]:
        entry["name"] = None
    return json.dumps(value, ensure_ascii=False, sort_keys=True)


class SourceIdentity(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.repo = workspace(self.base / "one")
        self.roots = source.discover_roots(self.repo)

    def convert(self, *entries):
        return source.canonicalize(document(*entries), self.repo, self.roots)

    def test_absolute_relative_and_already_logical_paths_have_one_identity(self):
        for package, root in self.roots.items():
            expected = str(root.logical / "src/lib.rs")
            for name in (str(root.physical / "src/lib.rs"), expected):
                with self.subTest(package=package, name=name):
                    result = self.convert((package, {"Local": name}))
                    self.assertEqual(result["translated"]["files"][0]["name"], {"Local": expected})

    def test_distinct_checkout_roots_produce_identical_typed_sources(self):
        other = workspace(self.base / "elsewhere/with-another-name")
        def local(repo):
            return document(("ethos", {"Local": str(repo / "crates/ethos/src/a/mod.rs")}),
                            ("minerva", {"Local": str((repo / "../minerva/src/lib.rs").resolve())}))
        first = source.canonicalize(local(self.repo), self.repo, self.roots)
        second = source.canonicalize(local(other), other, source.discover_roots(other))
        self.assertEqual(first, second)

    def test_same_basenames_keep_crate_and_all_relative_components(self):
        result = self.convert(("ethos", {"Local": "crates/ethos/src/a/mod.rs"}),
                              ("ethos", {"Local": "crates/ethos/src/b/mod.rs"}),
                              ("minerva", {"Local": "../minerva/src/a/mod.rs"}))
        self.assertEqual([entry["name"]["Local"] for entry in result["translated"]["files"]],
                         ["crates/ethos/src/a/mod.rs", "crates/ethos/src/b/mod.rs", "../minerva/src/a/mod.rs"])

    def test_symlink_and_canonical_file_paths_match_but_root_escape_fails(self):
        alias = self.repo / "crates/ethos/src/alias.rs"
        alias.symlink_to(self.repo / "crates/ethos/src/a/mod.rs")
        self.assertEqual(self.convert(("ethos", {"Local": str(alias)}))["translated"]["files"][0]["name"],
                         {"Local": "crates/ethos/src/a/mod.rs"})
        alias.unlink()
        alias.symlink_to(self.roots["minerva"].physical / "src/lib.rs")
        with self.assertRaisesRegex(ValueError, "outside declared"):
            self.convert(("ethos", {"Local": str(alias)}))

    def test_workspace_directory_symlink_has_the_same_declared_root(self):
        alias = self.base / "linked-workspace"
        alias.symlink_to(self.repo, target_is_directory=True)
        result = source.canonicalize(document(("ethos", {"Local": str(alias / "crates/ethos/src/lib.rs")})),
                                     alias, source.discover_roots(alias))
        self.assertEqual(result["translated"]["files"][0]["name"], {"Local": "crates/ethos/src/lib.rs"})

    def test_audited_external_names_and_variants_remain_exact(self):
        entries = [(crate, {variant: str(root / "src/lib.rs")}) for crate, root in source.EXTERNAL_ROOTS.items()
                   for variant in ("Local",)]
        entries.append(("core", {"Virtual": "/rustc/library/core/src/option.rs"}))
        original = document(*entries)
        self.assertEqual(source.canonicalize(original, self.repo, self.roots), original)

    def test_unknown_roots_wrong_crates_and_noncanonical_external_paths_fail(self):
        for crate, path in (("other", str(self.repo / "crates/ethos/src/lib.rs")),
                            ("ethos", str(self.roots["minerva"].physical / "src/lib.rs")),
                            ("core", "/some/host/library/core/src/lib.rs"),
                            ("core", "/rustc/library/core/src/../lib.rs"),
                            ("core", "/rustc/library/coreish/src/lib.rs"),
                            ("ed25519_dalek", str(source.EXTERNAL_ROOTS["ed25519_dalek"]).replace("2.2.0", "2.2.1") + "/src/lib.rs")):
            with self.subTest(crate=crate, path=path), self.assertRaises(ValueError):
                self.convert((crate, {"Local": path}))

    def test_duplicate_ids_or_canonical_alias_collisions_fail(self):
        original = document(("ethos", {"Local": "crates/ethos/src/lib.rs"}),
                            ("ethos", {"Local": str(self.roots["ethos"].physical / "src/lib.rs")}))
        with self.assertRaisesRegex(ValueError, "colliding"):
            source.canonicalize(original, self.repo, self.roots)
        original["translated"]["files"][1]["id"] = 0
        with self.assertRaisesRegex(ValueError, "record"):
            source.canonicalize(original, self.repo, self.roots)

    def test_version_error_state_and_closed_file_schema_fail(self):
        original = document(("ethos", {"Local": "crates/ethos/src/lib.rs"}))
        variants = []
        changed = deepcopy(original); changed["charon_version"] = "future"; variants.append(changed)
        changed = deepcopy(original); changed["has_errors"] = True; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["files"][0]["id"] = False; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["files"][0]["extra"] = 1; variants.append(changed)
        changed = deepcopy(original); changed["translated"]["files"] = []; variants.append(changed)
        changed = deepcopy(original); changed["extra"] = 1; variants.append(changed)
        for changed in variants:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                source.canonicalize(changed, self.repo, self.roots)

    def test_unsupported_filename_variants_and_characters_fail(self):
        for name in ({"NotReal": "macro"}, {"Local": "one", "Virtual": "two"},
                     {"Virtual": "crates/ethos/src/lib.rs"}, {"Local": "bad\x00path"}, {"Local": ""}):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.convert(("ethos", name))

    def test_declared_roots_and_package_names_are_bound(self):
        manifest = self.repo / "Cargo.toml"
        original = manifest.read_text()
        manifest.write_text(original.replace('"../minerva"', '"../other"'))
        with self.assertRaisesRegex(ValueError, "declared"):
            source.discover_roots(self.repo)
        manifest.write_text(original)
        package = self.roots["minerva"].physical / "Cargo.toml"
        package.write_text(package.read_text().replace('"minerva"', '"other"'))
        with self.assertRaisesRegex(ValueError, "package name"):
            source.discover_roots(self.repo)

    def test_unicode_relative_components_are_preserved(self):
        path = self.roots["ethos"].physical / "src/ἦθος/σ.rs"
        path.parent.mkdir(); path.write_text("pub fn value() {}\n")
        self.assertEqual(self.convert(("ethos", {"Local": str(path)}))["translated"]["files"][0]["name"],
                         {"Local": "crates/ethos/src/ἦθος/σ.rs"})

    def test_roundtrip_preserves_every_other_field_and_does_not_mutate_input(self):
        original = document(("minerva", {"Local": str(self.roots["minerva"].physical / "src/lib.rs")}))
        before = json.dumps(original, ensure_ascii=False, sort_keys=True)
        mapped = source.canonicalize(original, self.repo, self.roots)
        self.assertIs(original["translated"]["fun_decls"], mapped["translated"]["fun_decls"])
        self.assertIs(original["translated"]["options"], mapped["translated"]["options"])
        self.assertEqual(before, json.dumps(original, ensure_ascii=False, sort_keys=True))
        self.assertEqual(without_names(original), without_names(json.loads(json.dumps(mapped))))

    def test_raw_charon_bytes_are_retained_and_no_inplace_write_is_allowed(self):
        original = self.base / "original.llbc"; target = self.base / "canonical.llbc"
        raw = json.dumps(document(("minerva", {"Local": str(self.roots["minerva"].physical / "src/lib.rs")})), indent=4).encode()
        original.write_bytes(raw)
        source.prepare_llbc(original, target, self.repo)
        self.assertEqual(original.read_bytes(), raw)
        self.assertEqual(source.read_llbc(target)["translated"]["files"][0]["name"], {"Local": "../minerva/src/lib.rs"})
        with self.assertRaisesRegex(ValueError, "retain original"):
            source.prepare_llbc(original, original, self.repo)

    def test_duplicate_json_keys_and_non_json_numbers_are_rejected(self):
        target = self.base / "invalid.llbc"
        for raw in ('{"translated": 1, "translated": 2}', '{"value":NaN}'):
            target.write_text(raw)
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                source.read_llbc(target)

    def test_pipeline_normalizes_typed_input_before_backend(self):
        lane = extract.EXTRACTIONS[0]
        scratch = self.base / "scratch"; scratch.mkdir()
        produced = document(("minerva", {"Local": str(self.roots["minerva"].physical / "src/lib.rs")}))
        def charon(command, **_kwargs):
            Path(command[command.index("--dest-file") + 1]).write_text(json.dumps(produced))
            return subprocess.CompletedProcess(command, 0)
        def aeneas(_binary, llbc, generated, _lane):
            self.assertEqual(source.read_llbc(llbc)["translated"]["files"][0]["name"], {"Local": "../minerva/src/lib.rs"})
            self.assertEqual(source.read_llbc(scratch / "count.charon.llbc"), produced)
            for name in lane.outputs: (generated / name).write_text("-- fixture\n")
        with patch.object(extract, "REPO", self.repo), patch.object(extract.subprocess, "run", side_effect=charon), \
                patch.object(extract, "run_aeneas", side_effect=aeneas):
            self.assertEqual(len(extract.regenerate(Path("charon"), Path("aeneas"), scratch, lane)), 6)


if __name__ == "__main__":
    unittest.main()
