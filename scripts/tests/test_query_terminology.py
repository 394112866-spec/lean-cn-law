"""AI: The author lookup reads only the exported index."""
import importlib.util
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).parents[1]))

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

    def test_one_case_can_support_separate_pairwise_proofs_without_manual_names(self):
        row = self.index["entries"][0]
        model = {"model": "C", "distinction": "Different evidence requirement", "differenceProofs": [
            {"baseline": baseline, "proposed": "C", "term": "first.term"} for baseline in ("A", "B")
        ]}
        proposed = {**self.index, "entries": [{**row, "models": [*row["models"], model]}]}
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))
        model["distinction"] = " "
        self.assertEqual(["C: explain why the existing models do not suffice"],
                         MODULE.check_new_models(self.index, proposed))

    def test_competing_model_needs_a_proof_against_each_prior_candidate(self):
        row = self.index["entries"][0]
        model = {"model": "C", "distinction": "Different threshold", "differenceProofs": [
            {"baseline": "A", "proposed": "C", "term": "first.term"}]}
        proposed = {**self.index, "entries": [{**row, "models": [*row["models"], model]}]}
        self.assertEqual(["C: missing typed counterexamples against: B"],
                         MODULE.check_new_models(self.index, proposed))
        model["differenceProofs"].append({"baseline": "B", "proposed": "C", "term": "wrong.term"})
        self.assertEqual(["C: counterexample must name this term, this model and a real candidate",
                          "C: missing typed counterexamples against: B"],
                         MODULE.check_new_models(self.index, proposed))

    def test_two_new_candidates_in_one_batch_need_one_pairwise_proof(self):
        row = self.index["entries"][1]
        first = {"model": "A"}
        second = {"model": "B", "distinction": "Different threshold"}
        proposed = {**self.index, "entries": [{**row, "models": [first, second]}]}
        self.assertEqual(["second.term: missing typed counterexample between A and B"],
                         MODULE.check_new_models(self.index, proposed))
        second["differenceProofs"] = [{"baseline": "A", "proposed": "B", "term": "second.term"}]
        self.assertEqual([], MODULE.check_new_models(self.index, proposed))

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

    def test_lookup_uses_half_open_windows_and_keeps_historical_candidates(self):
        row = self.index["entries"][0]
        row["models"][0]["recordedWindows"] = [
            {"edition": "2004", "window": {"from": 20040314, "until": 20180311}}
        ]
        row["models"][1]["recordedWindows"] = [
            {"edition": "2018", "window": {"from": 20180311, "until": None}}
        ]
        before = MODULE.lookup(self.index, "first.term", "2018-03-10")["matches"][0]
        after = MODULE.lookup(self.index, "first.term", "2018-03-11")["matches"][0]
        self.assertEqual(2, after["candidateCount"])
        self.assertEqual(1, after["inForceSourceCandidateCount"])
        self.assertEqual(["recorded-in-force", "outside-recorded-windows"],
                         [m["recordedSourceStatus"] for m in before["models"]])
        self.assertEqual(["outside-recorded-windows", "recorded-in-force"],
                         [m["recordedSourceStatus"] for m in after["models"]])

    def test_combined_scope_uses_each_candidate_origin_and_keeps_date(self):
        row = self.index["entries"][0]
        row["source"] = "cn_01_001:2018:1:2"
        row["models"][0]["source"] = "cn_03_001:2020:10:1"
        row["models"][1]["source"] = "cn_01_001:2018:1:2"
        result = MODULE.lookup(self.index, "同名", "2020-03-01", country="cn", department="民法商法")
        hit, = result["matches"]
        self.assertEqual(("CN", "CivilCommercial", "2020-03-01"),
                         (result["country"], result["department"], result["effectiveOn"]))
        self.assertEqual(["A"], [model["model"] for model in hit["models"]])
        self.assertEqual((1, 2), (hit["candidateCount"], hit["totalCandidateCount"]))
        self.assertFalse(MODULE.lookup(self.index, "同名", country="JP", department="03")["found"])

    def test_pending_source_is_not_assigned_a_country_or_department(self):
        row = self.index["entries"][0]
        row["source"] = 'pending "cn_01_001":edition:1:1'
        self.assertTrue(MODULE.lookup(self.index, "first.term")["found"])
        self.assertFalse(MODULE.lookup(self.index, "first.term", country="CN")["found"])

    def test_missing_evidence_cannot_decide_invalidity(self):
        result = MODULE.lookup(self.index, "first.term", "2020-02-29")["matches"][0]
        self.assertEqual("unknown", result["recordedSourceStatus"])
        self.assertEqual(["unknown", "unknown"], [m["recordedSourceStatus"] for m in result["models"]])
        with self.assertRaises(ValueError):
            MODULE.date_key("2019-02-29")
