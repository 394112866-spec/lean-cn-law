from pathlib import Path
import json
import unittest
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from formalization_review import ROOT, SNAPSHOT, anchors_for, canonical, render_outputs, unique_span


class FormalizationReviewTest(unittest.TestCase):
    def test_repeated_terms_only_map_within_unique_enclosing_quote(self):
        term = "批准"
        reading = {"declaration": "A", "source": {
            "registration": "registered", "paragraph": "1", "quotation": "乙批准"},
            "mappings": [{"declaration": "Map", "target": "A",
                          "entries": [{"term": term, "values": ["actualValue"]}]}]}
        result = anchors_for(reading, [{"number": "1", "text": "甲批准、乙批准"}])
        self.assertEqual((result[0]["start"], result[0]["end"]), (5, 7))
        self.assertEqual(result[0]["values"], ["actualValue"])
        reading["source"]["quotation"] = term
        self.assertEqual(anchors_for(reading, [{"number": "1", "text": "甲批准、乙批准"}]), [])
        self.assertIsNone(unique_span("aaa", "aa"))

    def test_published_snapshot_spans_and_values(self):
        raw = (ROOT / SNAPSHOT).read_bytes()
        s = json.loads(raw)
        self.assertEqual(raw, canonical(s).encode("utf-8"))
        self.assertEqual(s["conclusionsStatus"], "not-loaded")
        count = 0
        for g in s["groups"]:
            source = g["source"] or {}
            for reading in g["readings"]:
                self.assertEqual(reading["anchors"], anchors_for(reading, source.get("paragraphs", [])))
                for a in reading["anchors"]:
                    self.assertTrue(a["values"])
                    count += 1
        self.assertGreater(count, 0)

    def test_constitution_election_roles_have_independent_checked_spans(self):
        snapshot = json.loads((ROOT / SNAPSHOT).read_bytes())
        group = next(g for g in snapshot["groups"] if
                     (g["location"]["article"], g["location"]["edition"]) == (111, "2018-03-11"))
        actual = next(r for r in group["readings"] if r["declaration"].endswith(".grassrootsSeats"))
        spans = {a["term"]: (a["start"], a["end"], a["values"][0].split(".")[-1])
                 for a in actual["anchors"] if a.get("subjectProjection")}
        self.assertEqual(spans, {"主任": (50, 52, "chair"), "副主任": (53, 56, "deputyChair"),
                                 "委员": (57, 59, "member")})

    def test_online_and_portable_routes(self):
        live = dict(render_outputs(ROOT))
        self.assertIn(ROOT / "site/formalization-evidence.json", live)
        self.assertIn('href="../assets/formalization-review.css"',
                      live[ROOT / "site/en/formalization-review.html"])
        portable = dict(render_outputs(ROOT, Path("preview")))
        page = portable[Path("preview/formalization-review.html")]
        self.assertIn('id="formalization-data"', page)
        self.assertNotIn('src="assets/formalization-review.js"', page)
