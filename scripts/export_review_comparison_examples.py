#!/usr/bin/env python3
"""Export a pinned, unlinked set of review evidence for workbench prototyping."""
from __future__ import annotations

import argparse
from html import escape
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



def export_readings(commit: str, norm_statement: str, mapped: int, total: int) -> dict:
    """Evaluate compiled Semantics rather than parsing declarations as text."""
    # The pilot deliberately rejects mixed source versions, even for unrelated
    # Semantics edits, rather than treating the checkout as the evidence pin.
    subprocess.run(["git", "diff", "--quiet", commit, "--", "CnLaw"], cwd=ROOT, check=True)
    payload = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/ExportReviewComparisonReadings.lean", commit, norm_statement, str(mapped), str(total)],
        cwd=ROOT,
    )
    return json.loads(payload.decode("utf-8"))


def select_exported_question(card_id: str, reading: dict | None, comparison: dict) -> str:
    # This helper chooses existing exported data, never composes questions.
    for control in comparison["controls"]:
        if card_id == control["id"]:
            return control["question"]
    if card_id == "norm-segments":
        return comparison["segmentation"]["question"]
    if card_id == "source-coverage":
        return comparison["coverage"]["question"]
    if reading is None:
        raise ValueError(f"No compiled review target for {card_id}")
    return reading["reviewQuestion"]


def check_reading(card: dict, reading: dict, seed: dict, source_line: str) -> None:
    p = reading["source"]["provision"]
    if (p["instrument"], p["edition"], p["article"], p["paragraph"]) != (
        seed["instrument"], seed["edition"], card["article"], card["paragraph"],
    ):
        raise ValueError(f"Compiled source location mismatch: {card['id']}")
    if (not reading["conclusion"].strip() or reading["revision"] != seed["source_commit"]
            or reading["source"]["quotation"] not in source_line):
        raise ValueError(f"Missing or unpinned Reading: {card['id']}")


def build(seed: dict, read=read_at, readings_from=export_readings) -> dict:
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
    coverage = source_coverage(mapping, quote)
    formal = readings_from(commit, what, coverage["covered"], coverage["denominator"])
    readings = formal["readings"]
    projection = formal["projection"]
    if projection["actor"] != who:
        raise ValueError("Norm actor does not match the compiled baseline projection")
    (marker_control,) = (x for x in projection["negativeStatementVariants"]
                         if x["replacement"] == what.replace("等委员会", "委员会", 1)
                         and x["replacement"] != what)
    (actor_control,) = projection["negativeActorVariants"]
    if marker_control["disagrees"] is not True or actor_control["disagrees"] is not True:
        raise ValueError("Compiled comparison failed to distinguish a negative control")
    comparison = {
        "baseline": {
            "kind": "duty", "who": who, "what": what, "when": when, "amount": amount,
            "scope": scope, "quote": quote, "sourceUrl": url(commit, NORM, norm_index),
        },
        "controls": [
            {"id": "committee-enumeration", "field": "what", "original": what,
             "replacement": marker_control["replacement"], "question": marker_control["question"],
             "observed": "disagreement", "status": "injected-control"},
            {"id": "committee-duty-actor", "field": "who", "original": who,
             "replacement": actor_control["replacement"], "question": actor_control["question"],
             "observed": "disagreement", "status": "injected-control"},
        ],
        "unlistedScopeWithNoExternalBasis": projection["scopeNoExternalBasis"],
        "segmentation": {
            "basis": "existing clause and enumeration decoder, not NLP output",
            "field": "what", "unit": "Unicode code point", "segments": segment_what(what),
            "question": projection["segmentationQuestion"],
        },
        "coverage": {
            **coverage, "sourceUrl": url(commit, COVERAGE, mapping_index),
            "question": projection["coverageQuestion"],
        },
    }
    cards = []
    ids = set()
    for card in seed["cards"]:
        if set(card) != {"id", "shapes", "article", "paragraph", "source_line", "highlight",
                         "module", "start", "end", "identifiers", "status"}:
            raise ValueError("Card registry must not supply model readings or review questions")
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
        compiled = readings.get(card["id"])
        if compiled is not None:
            check_reading(card, compiled, seed, original)
        statement = compiled["conclusion"] if compiled else ""
        question = select_exported_question(card["id"], compiled, comparison)
        begin = original.index(card["highlight"])
        cards.append({
            "exampleId": card["id"], "association": "unlinked",
            "article": card["article"], "paragraph": card["paragraph"],
            "original": {
                "text": original, "start": begin, "end": begin + len(card["highlight"]),
                "url": url(commit, CORPUS, card["source_line"]),
            },
            "plain": {
                "modelReading": statement, "reviewQuestion": question,
                "scopeNote": compiled["scopeNote"] if compiled else None,
                "evidenceLevel": card["status"], "reviewStatus": "not-reviewed",
                # Deliberately visible even when the entire source panel is collapsed.
                "verbatimModelIdentifiers": card["identifiers"],
            },
            "technical": {
                "shapes": card["shapes"], "language": "lean", "reading": compiled,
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



def render_html(packet: dict) -> str:
    """Read-only local preview; no external resources or executable scripts."""
    lang = 'zh-CN'
    chunks = [
        f'<!doctype html><html lang="{lang}"><meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width,initial-scale=1">',
        '<title>法学复核对照样例</title>',
        '<style>body{font:1rem/1.55 system-ui;max-width:64rem;margin:1.5rem auto;padding:0 1rem}'
        'article,aside{border:1px solid #888;border-radius:.5rem;padding:1rem;margin:1rem 0}'
        'h2{font-size:1.2rem}h3{font-size:1rem;margin-bottom:.2rem}'
        'pre{white-space:pre-wrap;overflow-wrap:anywhere;padding:.5rem;background:#eee;color:#222}'
        'summary{cursor:pointer}.compare{display:grid;gap:.75rem;grid-template-columns:repeat(2,minmax(0,1fr))}'
        '@media(max-width:36rem){.compare{grid-template-columns:1fr}}'
        'code{overflow-wrap:anywhere}a:focus-visible,summary:focus-visible{outline:3px solid}</style>',
        '<main><h1>法学复核对照样例</h1>',
        f'<p>固定语料版 {escape(packet["edition"])}。未关联题包、未经人工审定。</p>',
    ]
    for number, card in enumerate(packet["cards"], 1):
        original, plain, tech = card["original"], card["plain"], card["technical"]
        text, start, end = original["text"], original["start"], original["end"]
        cite = escape(original["url"], quote=True)
        link = escape(tech["sourceUrl"], quote=True)
        tokens = " ".join(f'<code>{escape(token)}</code>' for token in plain["verbatimModelIdentifiers"])
        highlighted = escape(text[:start]) + '<mark>' + escape(text[start:end]) + '</mark>' + escape(text[end:])
        chunks.append(
            f'<article><h2>{number}. 第 {card["article"]} 条 · {escape(card["paragraph"])}</h2>'
            f'<div class="compare"><section><h3>原文</h3><p>{highlighted}</p>'
            f'<a href="{cite}">固定版原文</a></section>'
            f'<section><h3>Semantics 读法</h3><p>{escape(plain["modelReading"] or "无对应 Reading")}</p>'
            f'<p>{escape(plain.get("scopeNote") or "")}</p></section></div>'
            f'<p><strong>待核：</strong>{escape(plain["reviewQuestion"])}</p>'
            f'<p>源码原标识：{tokens}</p><details><summary>切换查看 Lean 源码</summary>'
            f'<p><a href="{link}">固定提交与行号</a></p>'
            f'<pre><code>{escape(tech["source"])}</code></pre></details></article>'
        )
    evidence = packet["article111Paragraph2"]
    coverage, segmentation = evidence["coverage"], evidence["segmentation"]
    cooked = " ｜ ".join(escape(s["text"]) for s in segmentation["segments"])
    gaps = "、".join(f'{g["offset"]}: {escape(repr(g["text"]))}' for g in coverage["unmappedCharacters"])
    chunks.append(
        '<aside><h2>第111条第二款：抽取切分和文字覆盖</h2>'
        f'<p>Norm 字段按既有解码边界切分：{cooked}</p>'
        f'<p>原文字符覆盖：{coverage["covered"]}/{coverage["denominator"]}。不是法律语义覆盖。</p>'
        f'<p>未计入字符（零起点）：{gaps}</p></aside></main></html>'
    )
    return "\n".join(chunks) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-o", "--output", type=Path, required=True)
    parser.add_argument("--html", type=Path, help="Also render a read-only local preview")
    args = parser.parse_args()
    packet = build(json.loads(SEED.read_text(encoding="utf-8")))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w", encoding="utf-8", newline="\n") as output:
        json.dump(packet, output, ensure_ascii=False, indent=2)
        output.write("\n")
    if args.html is not None:
        args.html.parent.mkdir(parents=True, exist_ok=True)
        with args.html.open("w", encoding="utf-8", newline="\n") as output:
            output.write(render_html(packet))


if __name__ == "__main__":
    main()
