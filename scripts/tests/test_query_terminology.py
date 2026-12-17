"""AI: The author lookup reads only the exported index."""
import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location(
    "query_terminology", Path(__file__).parents[1] / "query_terminology.py"
)
assert SPEC and SPEC.loader
MODULE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MODULE)


class TerminologyLookup(unittest.TestCase):
    def setUp(self):
        self.index = {"commit": "fixed-revision", "dirty": False, "modules": ["CnLaw"], "entries": [
            {"id": "first.term", "term": "同名", "models": [{"model": "A"}, {"model": "B"}]},
            {"id": "second.term", "term": "同名", "models": []},
        ]}

    def test_homonyms_and_competing_models_are_not_merged(self):
        result = MODULE.lookup(self.index, "同名")
        self.assertEqual([2, 0], [term["candidateCount"] for term in result["matches"]])
        self.assertEqual([{"model": "A"}, {"model": "B"}], result["matches"][0]["models"])

    def test_missing_term_is_not_a_registered_term_with_no_model(self):
        self.assertFalse(MODULE.lookup(self.index, "未登记")["found"])
        self.assertTrue(MODULE.lookup(self.index, "second.term")["found"])

    def test_lookup_exposes_index_origin(self):
        result = MODULE.lookup(self.index, "first.term")
        self.assertEqual("fixed-revision", result["commit"])
        self.assertEqual(["CnLaw"], result["modules"])
        self.assertFalse(result["dirty"])

    def test_a_new_model_can_cite_just_the_closest_candidate(self):
        row = self.index["entries"][0]
        model = {"model": "C", "comparedWith": ["A"], "distinction": "Different evidence requirement"}
        proposed = {**self.index, "entries": [{**row, "models": [*row["models"], model]}]}
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))
        model["comparedWith"] = ["unregistered"]
        self.assertEqual(["C: comparison refers to unknown candidates: unregistered"],
                         MODULE.check_new_models(self.index, proposed))
        model["comparedWith"] = []
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))
        model["distinction"] = " "
        self.assertEqual(["C: explain why the existing models do not suffice"],
                         MODULE.check_new_models(self.index, proposed))

    def test_first_candidate_requires_no_imaginary_predecessor(self):
        row = self.index["entries"][1]
        proposed = {**self.index, "entries": [{**row, "models": [{"model": "first"}]}]}
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))

    def test_comparison_needs_a_clean_baseline_for_same_module_set(self):
        with self.assertRaisesRegex(ValueError, "clean commit"):
            MODULE.check_new_models({**self.index, "dirty": True}, self.index)
        with self.assertRaisesRegex(ValueError, "same module set"):
            MODULE.check_new_models({**self.index, "modules": ["CnLaw.Kernel"]}, self.index)

    def test_review_packet_lists_real_baseline_candidates_not_the_claimed_subset(self):
        row = self.index["entries"][0]
        proposed = {**self.index, "commit": "new-revision", "entries": [
            {**row, "models": [*row["models"], {"model": "C", "comparedWith": ["A"]}]}
        ]}
        report = MODULE.review_new_models(self.index, proposed)
        self.assertEqual("fixed-revision", report["baseCommit"])
        self.assertEqual("new-revision", report["proposedCommit"])
        added, = report["newModels"]
        self.assertEqual(["A", "B"], [candidate["model"] for candidate in added["priorCandidates"]])
        self.assertEqual("C", added["newCandidate"]["model"])
