from __future__ import annotations

import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from export_review_comparison_examples import segment_what, source_coverage


class ReviewComparisonExamplesTests(unittest.TestCase):
    def test_segments_preserve_marker_and_every_character(self):
        what = "设人民调解、治安保卫、公共卫生等委员会，办理公益事业，调解民间纠纷"
        spans = segment_what(what)
        self.assertEqual("".join(span["text"] for span in spans), what)
        self.assertEqual([span["text"] for span in spans if span["role"] == "open-marker"], ["等"])
        for i, span in enumerate(spans):
            self.assertEqual(what[span["start"]:span["end"]], span["text"])
            self.assertEqual(span["start"], 0 if i == 0 else spans[i - 1]["end"])

    def test_changed_extraction_is_not_silently_segmented(self):
        with self.assertRaises(ValueError):
            segment_what("设人民调解、治安保卫、公共卫生委员会，办理公益事业")

    def test_coverage_keeps_unmapped_punctuation_and_legal_status(self):
        row = {"spans": [[0, 1], [2, 4]], "unmappedClauses": []}
        result = source_coverage(row, "等、职责。")
        self.assertEqual((result["covered"], result["denominator"]), (3, 5))
        self.assertEqual([s["text"] for s in result["unmappedCharacters"]], ["、", "。"])
        self.assertEqual(result["legalReview"], "not-reviewed")

    def test_coverage_rejects_duplicate_and_out_of_bounds_spans(self):
        for spans in ([[0, 2], [1, 3]], [[0, 9]], [[1, 1]]):
            with self.subTest(spans=spans), self.assertRaises(ValueError):
                source_coverage({"spans": spans, "unmappedClauses": []}, "原始文本")


if __name__ == "__main__":
    unittest.main()
