"""The local proof dependency is an exact exception, not an open path policy."""

from copy import deepcopy
import unittest
from unittest.mock import patch

from verify import MINERVA_COMMIT, MINERVA_PACKAGE, check_minerva, check_path_packages


class ProofDependencies(unittest.TestCase):
    def test_exact_sibling_is_accepted(self):
        check_path_packages([{"type": "git", "name": "aeneas"}, deepcopy(MINERVA_PACKAGE)])

    def test_unexpected_local_dependencies_are_rejected(self):
        for field, value in (
            ("dir", "../../other/proofs"),
            ("name", "Other"),
            ("configFile", "alternative.lean"),
            ("type", "git"),
        ):
            package = deepcopy(MINERVA_PACKAGE)
            package[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                check_path_packages([package])
        for packages in ([], [MINERVA_PACKAGE, MINERVA_PACKAGE],
                         [MINERVA_PACKAGE, {"name": "Other", "type": "path"}]):
            with self.subTest(packages=packages), self.assertRaises(ValueError):
                check_path_packages(packages)

    def test_clean_pinned_source_is_required(self):
        with patch("verify.output", side_effect=[MINERVA_COMMIT, ""]):
            check_minerva()
        for responses in (["0" * 40], [MINERVA_COMMIT, " M proofs/MinervaExtract/Ideal/FunsExternal.lean"]):
            with self.subTest(responses=responses), patch("verify.output", side_effect=responses):
                with self.assertRaises(ValueError):
                    check_minerva()


if __name__ == "__main__":
    unittest.main()
