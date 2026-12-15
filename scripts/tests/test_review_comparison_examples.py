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

    def test_preview_is_plain_first_and_escapes_source(self):
        from export_review_comparison_examples import render_html

        cards = [{
            "article": 116, "paragraph": "1",
            "original": {"text": "批准", "start": 0, "end": 2, "url": "https://example.test"},
            "plain": {"modelReading": "批准不是备案", "reviewQuestion": "有没有替换原词？",
                      "verbatimModelIdentifiers": [".approve"]},
            "technical": {"source": 'def x := "<script>"', "sourceUrl": "https://example.test"},
        }]
        page = render_html({
            "edition": "2018-03-11", "cards": cards,
            "article111Paragraph2": {"coverage": {"covered": 1, "denominator": 2, "unmappedCharacters": []},
                                     "segmentation": {"segments": [{"text": "等"}]}},
        })
        self.assertIn("<mark>批准</mark>", page)
        self.assertLess(page.index("<code>.approve</code>"), page.index("<details>"))
        self.assertIn("&lt;script&gt;", page)
        self.assertNotIn("<script>", page)
        self.assertNotIn("<details open", page)
        self.assertIn("不是法律语义覆盖", page)


    def test_questions_are_selected_from_compiled_evidence(self):
        from export_review_comparison_examples import select_exported_question

        compare = {"controls": [{"id": "x", "question": "compiled counterexample"}],
                   "segmentation": {"question": "compiled segmentation"},
                   "coverage": {"question": "compiled coverage"}}
        self.assertEqual(select_exported_question("x", None, compare), "compiled counterexample")
        self.assertEqual(select_exported_question("source-coverage", None, compare), "compiled coverage")
        self.assertEqual(select_exported_question("model", {"reviewQuestion": "source changed"}, compare),
                         "source changed")
        with self.assertRaises(ValueError):
            select_exported_question("model", None, compare)

    def test_compiled_reading_must_match_source_and_revision(self):
        from export_review_comparison_examples import check_reading

        seed = {"instrument": "test", "edition": "2026", "source_commit": "fixed"}
        card = {"id": "example", "article": 1, "paragraph": "2"}
        model = {"source": {"provision": {"instrument": "test", "edition": "2026", "article": 1,
                                         "paragraph": "2"}, "quotation": "条文"},
                 "revision": "fixed", "conclusion": "读法"}
        check_reading(card, model, seed, "原始条文")
        for edit in ({"revision": "stale"}, {"conclusion": ""}):
            with self.assertRaises(ValueError):
                check_reading(card, {**model, **edit}, seed, "原始条文")
        with self.assertRaises(ValueError):
            check_reading(card, model, {**seed, "edition": "2027"}, "原始条文")



if __name__ == "__main__":
    unittest.main()
