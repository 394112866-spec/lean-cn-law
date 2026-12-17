"""AI: Protect the local preflight scope and the distinction between local and CI."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import author_preflight as preflight


class AuthorPreflightChecks(unittest.TestCase):
    def test_lean_modules_and_regressions_are_checked_separately(self):
        modules, tests = preflight.check_scope({
            "CnLaw/Semantics/CivilCommercial/Example.lean", "Tests/TerminologyCatalogue.lean",
            "docs/authoring.md", "CnLawNormVerify/Inventory.lean",
        })
        self.assertEqual(modules, ["CnLaw.Semantics.CivilCommercial.Example", "CnLawNormVerify.Inventory"])
        self.assertEqual(tests, ["Tests/TerminologyCatalogue.lean"])
        self.assertEqual(preflight.quick_commands(modules, tests), [
            ["lake", "build", *modules], ["lake", "env", "lean", tests[0]],
        ])

    def test_invalid_module_name_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unsupported Lean module"):
            preflight.check_scope({"CnLaw/Semantics/Invalid Name.lean"})

    def test_many_build_targets_are_split_below_windows_limit(self):
        modules = ["CnLaw.Semantics." + "A" * 105 + str(i) for i in range(600)]
        batches = preflight.quick_commands(modules, [])
        self.assertGreater(len(batches), 1)
        self.assertEqual([module for batch in batches for module in batch[2:]], modules)

    @patch.object(preflight, "run")
    @patch.object(preflight, "baseline_sha", return_value="base")
    @patch.object(preflight, "changed_files", return_value={"CnLaw/Changed.lean"})
    def test_quick_does_not_run_full_or_fetch_artifacts(self, _changed, _base, run):
        self.assertEqual(preflight.main([]), 0)
        run.assert_called_once_with("lake", "build", "CnLaw.Changed")

    @patch.object(preflight, "run")
    @patch.object(preflight, "baseline_sha", return_value="base")
    @patch.object(preflight, "changed_files", return_value=set())
    def test_empty_quick_check_cannot_pass(self, _changed, _base, run):
        self.assertEqual(preflight.main([]), 1)
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
