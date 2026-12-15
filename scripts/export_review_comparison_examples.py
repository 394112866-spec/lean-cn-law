#!/usr/bin/env python3
"""Export a pinned, unlinked set of review evidence for workbench prototyping."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SEED = ROOT / "docs/review/comparison-examples.json"
CORPUS = "corpus/constitution-history/edition-2018.txt"
NORM = "CnLawNational/N/Constitution/S001/Part002.lean"
COVERAGE = "CnLaw/Generated/Constitution/NormVerify.lean"
SEMANTICS = "CnLaw/Semantics/Constitution/"
UPSTREAM = "https://github.com/lean-cn-law/lean-cn-law/blob/"


def read_at(commit: str, path: str) -> str:
    return subprocess.check_output(
        ["git", "show", f"{commit}:{path}"], cwd=ROOT,
    ).decode("utf-8")


def url(commit: str, path: str, start: int, end: int | None = None) -> str:
    return f"{UPSTREAM}{commit}/{path}#L{start}" + (f"-L{end}" if end is not None else "")


def segment_what(what: str) -> list[dict]:
    # This pilot is pinned to one known projection, not a general tokenizer.
    prefix = "设人民调解、治安保卫、公共卫生等委员会"
    if not what.startswith(prefix + "，"):
        raise ValueError("Art. 111(2) extraction changed: recheck segmentation")
    tokens = ["设", "人民调解", "、", "治安保卫", "、", "公共卫生", "等", "委员会"]
    suffix = what[len(prefix):].split("，")
    for clause in suffix[1:]:
        tokens.extend(("，", clause))
    at = 0
    result = []
    for text in tokens:
        end = at + len(text)
        role = "open-marker" if text == "等" else (
            "separator" if text in {"、", "，"} else "text"
        )
        result.append({"start": at, "end": end, "text": text, "role": role})
        at = end
    if "".join(span["text"] for span in result) != what:
        raise ValueError("Segmentation dropped or introduced characters")
    return result


def source_coverage(row: dict, quote: str) -> dict:
    seen: set[int] = set()
    spans = []
    for start, end in row["spans"]:
        if not 0 <= start < end <= len(quote) or seen.intersection(range(start, end)):
            raise ValueError("Invalid or overlapping coverage spans")
        seen.update(range(start, end))
        spans.append({"start": start, "end": end, "text": quote[start:end]})
    gaps = [
        {"offset": offset, "text": char}
        for offset, char in enumerate(quote) if offset not in seen
    ]
    return {
        "unit": "Unicode code point", "covered": len(seen), "denominator": len(quote),
        "spans": spans, "unmappedCharacters": gaps, "unmappedClauses": row["unmappedClauses"],
        "legalReview": "not-reviewed",
    }


def build(seed: dict, read=read_at) -> dict:
    commit = seed["source_commit"]
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("Expected a pinned commit")
    source = read(commit, CORPUS).splitlines()
    norm_lines = read(commit, NORM).splitlines()
    norm_index, norm_line = next(
        (i, line) for i, line in enumerate(norm_lines, 1) if line.startswith("def i_237 : Item")
    )
    if 's_111, "2", some 1' not in norm_line or '[⟨.duty,' not in norm_line:
        raise ValueError("Unexpected Norm location or kind")
    strings = [json.loads(s) for s in re.findall(r'"(?:[^"\\]|\\.)*"', norm_line)]
    part, who, what, when, amount, scope, quote = strings
    if part != "2" or quote != source[341]:
        raise ValueError("Norm quotation does not match pinned original paragraph")
    mapping_lines = read(commit, COVERAGE).splitlines()
    marker = "-- @norm-verify-text-mapping "
    key = [seed["instrument"], seed["edition"], 111, 0, "2", quote]
    rows = [
        (i, row) for i, line in enumerate(mapping_lines, 1) if line.startswith(marker)
        if (row := json.loads(line[len(marker):]))["key"] == key
    ]
    (mapping_index, mapping), = rows
    comparison = {
        "baseline": {
            "kind": "duty", "who": who, "what": what, "when": when, "amount": amount,
            "scope": scope, "quote": quote, "sourceUrl": url(commit, NORM, norm_index),
        },
        "controls": [
            {"id": "committee-enumeration", "field": "what", "original": what,
             "replacement": what.replace("等委员会", "委员会", 1),
             "expected": "disagreement", "status": "injected-control"},
            {"id": "committee-duty-actor", "field": "who", "original": who,
             "replacement": "人民调解委员会",
             "expected": "disagreement", "status": "injected-control"},
        ],
        "segmentation": {
            "basis": "existing clause and enumeration decoder, not NLP output",
            "field": "what", "unit": "Unicode code point", "segments": segment_what(what),
        },
        "coverage": {
            **source_coverage(mapping, quote), "sourceUrl": url(commit, COVERAGE, mapping_index),
        },
    }
    cards = []
    ids = set()
    for card in seed["cards"]:
        if card["id"] in ids:
            raise ValueError(f"Duplicate card: {card['id']}")
        ids.add(card["id"])
        file = SEMANTICS + card["module"] + ".lean"
        lines = read(commit, file).splitlines()
        start, end = card["start"], card["end"]
        if not 0 < start <= end <= len(lines):
            raise ValueError(f"Invalid source range for {card['id']}")
        excerpt = "\n".join(lines[start - 1:end])
        original = source[card["source_line"] - 1]
        if original.count(card["highlight"]) != 1:
            raise ValueError(f"Missing or ambiguous text anchor for {card['id']}")
        if not all(identifier in excerpt for identifier in card["identifiers"]):
            raise ValueError(f"Missing Lean identifier for {card['id']}")
        begin = original.index(card["highlight"])
        cards.append({
            "exampleId": card["id"], "association": "unlinked",
            "article": card["article"], "paragraph": card["paragraph"],
            "original": {
                "text": original, "start": begin, "end": begin + len(card["highlight"]),
                "url": url(commit, CORPUS, card["source_line"]),
            },
            "plain": {
                "modelReading": card["reading"], "reviewQuestion": card["question"],
                "evidenceLevel": card["status"], "reviewStatus": "not-reviewed",
                # Deliberately visible even when the entire source panel is collapsed.
                "verbatimModelIdentifiers": card["identifiers"],
            },
            "technical": {
                "shapes": card["shapes"], "language": "lean",
                "source": excerpt, "sourceUrl": url(commit, file, start, end),
                "startLine": start, "endLine": end,
            },
        })
    return {
        "kind": seed["kind"], "sourceCommit": commit, "edition": seed["edition"],
        "instrument": seed["instrument"], "defaultView": seed["display_default"],
        "availableViews": ["plain", "lean"], "cards": cards,
        "article111Paragraph2": comparison,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", "--output", type=Path, required=True)
    args = parser.parse_args()
    packet = build(json.loads(SEED.read_text(encoding="utf-8")))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", encoding="utf-8", newline="\n") as output:
        json.dump(packet, output, ensure_ascii=False, indent=2)
        output.write("\n")


if __name__ == "__main__":
    main()
