from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import export_review_comparison_examples as export


class ReviewExportTests(unittest.TestCase):
    def test_real_unchanged_constitution_leaks_section_heading(self):
        rows = export.heading_intrusions(export.ROOT)
        row, = [r for r in rows if (r["law"], r["edition"], r["article"]) ==
                ("cn_01_001", "2018-03-11", 94)]
        self.assertEqual((row["layer"], row["line"], row["paragraph"]), ("source-parser", 309, "2"))
        self.assertTrue(row["heading"].startswith("第五节"))

    def test_generic_classification_keeps_open_issues_and_norm_reviews_distinct(self):
        article = {"law": "law", "edition": "v", "article": 1, "suffix": 0, "status": "partial",
                   "readableRecords": True, "normExtractionReview": [{"reason": "scope"}],
                   "definiteOmissions": [{"text": "缺"}], "uncheckedRecords": [{"quote": "待查"}]}
        layers = [r["layer"] for r in export.compile_findings({"articles": [article]}, [])]
        self.assertEqual(layers, ["norm-review", "semantics", "coverage"])

    def test_unknown_source_status_is_evidence_not_error(self):
        article = {"law": "law", "edition": "v", "article": 1, "suffix": 0, "status": "sourceUnavailable"}
        row, = export.compile_findings({"articles": [article]}, [])
        self.assertEqual((row["layer"], row["status"]), ("coverage", "sourceUnavailable"))

    def test_checks_generated_bytes_and_rejects_tracked_location(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch.object(export, "BUILD", root / "build"):
                path = root / "build" / "review.json"
                export.output_file(path, "{}", check=False)
                export.output_file(path, "{}", check=True)
                with self.assertRaises(ValueError):
                    export.output_file(path, "edited", check=True)
                with self.assertRaises(ValueError):
                    export.output_file(root / "tracked.json", "{}", check=False)

    def test_heading_scan_rejects_mismatched_source_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            corpus = root / "corpus"
            corpus.mkdir()
            raw = b"contents"
            (corpus / "edition.txt").write_bytes(raw)
            row = {"law_id": "law", "edition": "v", "kind": "consolidated_edition",
                   "file": "edition.txt", "body_sha256": sha256(raw + b"x").hexdigest()}
            (corpus / "sources.json").write_text(json.dumps([row]), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "digest mismatch"):
                export.heading_intrusions(root)

    def test_html_escapes_actual_model_values(self):
        packet = {"findings": [], "readings": [{
            "source": {"law": "law", "edition": "v", "article": 1, "suffix": 0, "paragraph": "1",
                       "quotation": "原文"},
            "conclusion": "正式读法", "scopeNote": "范围", "reviewQuestion": "核对？",
            "declaration": "Example.model", "type": "Action", "mappings": [],
            "expectedExpression": '".approve <script>"',
        }]}
        page = export.render_html(packet)
        self.assertIn(".approve &lt;script&gt;", page)
        self.assertNotIn("<script>", page)

    def test_packet_writer_is_deterministic(self):
        self.assertEqual(export.dump({"b": 2, "a": 1}), export.dump({"a": 1, "b": 2}))


if __name__ == "__main__":
    unittest.main()
