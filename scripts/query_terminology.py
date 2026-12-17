"""AI: Refresh the terminology index explicitly; querying it never starts Lean."""
from __future__ import annotations

import argparse
from datetime import date
import json
from pathlib import Path
import re
import subprocess
import sys

from law_departments import DEPT_SPECS


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], text=True, encoding="utf-8").strip()


def refresh(path: Path, modules: list[str], *, from_compiled: bool = False) -> None:
    if any(not re.fullmatch(r"CnLaw(?:\.[A-Za-z_][A-Za-z0-9_]*)*", m) for m in modules):
        raise ValueError("expected a CnLaw module name")
    revision = git("rev-parse", "HEAD")
    dirty = bool(git("status", "--porcelain", "--", "CnLaw", "CnLaw.lean", "lakefile.toml", "lake-manifest.json"))
    if not from_compiled:
        subprocess.run(["lake", "build", *modules], check=True, stdout=sys.stderr)
    source = "".join(f"import {m}\n" for m in modules) + (
        "import CnLaw.Syntax.Article\nopen CnLaw.Syntax\n"
        "#eval IO.println (Terminology.toJson terminology_index).compress\n"
    )
    output = subprocess.check_output(
        ["lake", "env", "lean", "-Dlinter.deprecated.module=false", "--stdin"],
        input=source, encoding="utf-8",
    )
    entries = json.loads(output)
    if not isinstance(entries, list):
        raise ValueError("Lean returned an invalid terminology index")
    ids = [entry["id"] for entry in entries]
    if len(ids) != len(set(ids)):
        raise ValueError("duplicate terminology identity")
    for entry in entries:
        names = [model["model"] for model in entry["models"]]
        if len(names) != len(set(names)):
            raise ValueError(f"{entry['id']}: duplicate candidate identity")
        if any(not model["proposal"].strip() for model in entry["models"]):
            raise ValueError(f"{entry['id']}: candidate without a proposal")
    if git("rev-parse", "HEAD") != revision:
        raise ValueError("HEAD changed while exporting")
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(
        json.dumps({"commit": revision, "dirty": dirty, "modules": modules, "entries": entries},
                   ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    tmp.replace(path)


def date_key(value: str) -> int:
    day = date.fromisoformat(value)
    if day.isoformat() != value:
        raise ValueError("date must be in YYYY-MM-DD format")
    return day.year * 10000 + day.month * 100 + day.day


def source_status(row: dict, day: int) -> str:
    windows = [record["window"] for record in row.get("recordedWindows", [])]
    active = [window for window in windows if window is not None
              and window["from"] <= day and (window["until"] is None or day < window["until"])]
    if len(active) > 1:
        return "ambiguous"
    if len(active) == 1:
        return "recorded-in-force"
    return "unknown" if not windows or None in windows else "outside-recorded-windows"


# AI: Decode only the registered PRC identifier format; pending sources stay unclassified.
REGISTERED_CN_SOURCE = re.compile(r"cn_([0-9]{2})_[0-9]{3}:")
DEPARTMENTS_BY_CODE = {code: english for _, english, code in DEPT_SPECS}
DEPARTMENT_FILTERS = {name.casefold(): english for zh, english, code in DEPT_SPECS
                      for name in (zh, english, code)}


def source_scope(row: dict) -> tuple[str | None, str | None]:
    match = REGISTERED_CN_SOURCE.match(row.get("source", ""))
    return ("CN", DEPARTMENTS_BY_CODE.get(match[1])) if match else (None, None)


def lookup(index: dict, term: str, effective_on: str | None = None, *,
           country: str | None = None, department: str | None = None) -> dict:
    matches = [entry for entry in index["entries"] if entry["term"] == term or entry["id"] == term]
    filters = {}
    if country is not None:
        country = country.upper()
        filters["country"] = country
    if department is not None:
        department = DEPARTMENT_FILTERS.get(department.casefold(), department)
        filters["department"] = department
    if filters:
        def matches_scope(row: dict) -> bool:
            registered_country, registered_department = source_scope(row)
            return ((country is None or country == registered_country)
                    and (department is None or department == registered_department))

        scoped = []
        for row in matches:
            models = [model for model in row["models"] if matches_scope(model)]
            if matches_scope(row) or models:
                scoped.append({**row, "models": models, "totalCandidateCount": len(row["models"])})
        matches = scoped
    result = {"commit": index["commit"], "dirty": index["dirty"], "modules": index["modules"],
              "query": term, "found": bool(matches), **filters}
    if effective_on is None:
        return {**result, "matches": [{**row, "candidateCount": len(row["models"])} for row in matches]}
    day = date_key(effective_on)
    dated = []
    for row in matches:
        models = [{**m, "recordedSourceStatus": source_status(m, day)} for m in row["models"]]
        # Keep the full catalogue, including unknowns and inactive origins. Publication
        # provenance is not an applicability decision at a different occurrence.
        dated.append({**row, "recordedSourceStatus": source_status(row, day), "models": models,
                      "candidateCount": len(models),
                      "inForceSourceCandidateCount": sum(
                          m["recordedSourceStatus"] == "recorded-in-force" for m in models)})
    return {**result, "effectiveOn": effective_on, "matches": dated}


def check_new_models(base: dict, proposed: dict) -> list[str]:
    """Require comparison only for newly published models, not historical registrations."""
    if base["modules"] != proposed["modules"]:
        raise ValueError("compare indexes exported from the same module set")
    if base["dirty"]:
        raise ValueError("the comparison baseline must be a clean commit")
    prior = {entry["id"]: {m["model"] for m in entry["models"]} for entry in base["entries"]}
    problems = []
    for entry in proposed["entries"]:
        existing = prior.get(entry["id"], set())
        names = [m["model"] for m in entry["models"]]
        if len(names) != len(set(names)):
            problems.append(f"{entry['id']}: duplicate candidate identity")
        fresh = set(names) - existing
        compared_pairs: set[frozenset[str]] = set()
        for model in entry["models"]:
            key = model["model"]
            if key not in fresh:
                continue
            proofs = model.get("differenceProofs", [])
            available = existing | (fresh - {key})
            if unknown := sorted(set(model.get("comparedWith", [])) - available):
                problems.append(f"{key}: comparison refers to unknown candidates: {', '.join(unknown)}")
            if (existing or proofs) and not model.get("distinction", "").strip():
                problems.append(f"{key}: explain why the existing models do not suffice")
            covered = set()
            for proof in proofs:
                older = proof.get("baseline")
                if (older not in available or proof.get("proposed") != key
                        or proof.get("term") != entry["id"]):
                    problems.append(f"{key}: counterexample must name this term, this model and a real candidate")
                else:
                    covered.add(older)
                    compared_pairs.add(frozenset((key, older)))
            if missing := sorted(existing - covered):
                problems.append(f"{key}: missing typed counterexamples against: {', '.join(missing)}")
        for i, left in enumerate(sorted(fresh)):
            for right in sorted(fresh)[i + 1:]:
                if frozenset((left, right)) not in compared_pairs:
                    problems.append(f"{entry['id']}: missing typed counterexample between {left} and {right}")
    return problems


def review_new_models(base: dict, proposed: dict) -> dict:
    """Build the independent review packet from the baseline, not an author's checklist."""
    prior = {row["id"]: row["models"] for row in base["entries"]}
    rows = []
    for row in proposed["entries"]:
        earlier = prior.get(row["id"], [])
        known_ids = {model["model"] for model in earlier}
        for model in row["models"]:
            if model["model"] not in known_ids:
                rows.append({
                    "term": row["term"], "termId": row["id"],
                    "priorCandidates": earlier, "newCandidate": model,
                })
    return {"baseCommit": base["commit"], "proposedCommit": proposed["commit"],
            "proposedDirty": proposed["dirty"], "modules": proposed["modules"], "newModels": rows}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, default=Path(".lake/terminology.json"))
    parser.add_argument("--refresh", action="store_true", help="rebuild and export an index")
    parser.add_argument("--module", action="append", help="limit the refresh to named modules")
    parser.add_argument("--from-compiled", action="store_true",
                        help="skip building only after verification has built this exact checkout")
    parser.add_argument("--check-new-against", type=Path, help="check new models against a clean baseline index")
    parser.add_argument("--expected-base", help="reject a baseline with a different commit SHA")
    parser.add_argument("--at", help="legal date (YYYY-MM-DD); report recorded source validity")
    parser.add_argument("--country", help="country code of the registered source, e.g. CN")
    parser.add_argument("--department", help="legal department of the source, e.g. 宪法, Constitution or 01")
    parser.add_argument("term", nargs="?")
    args = parser.parse_args()
    if (args.at or args.country or args.department) and args.term is None:
        parser.error("date and scope filters require a term")
    if args.at:
        try:
            date_key(args.at)
        except ValueError as error:
            parser.error(str(error))
    if args.refresh:
        refresh(args.index, args.module or ["CnLaw"], from_compiled=args.from_compiled)
    if args.expected_base and not args.check_new_against:
        parser.error("--expected-base requires --check-new-against")
    if args.check_new_against:
        if args.term:
            parser.error("run the review comparison separately from a term lookup")
        base = json.loads(args.check_new_against.read_text(encoding="utf-8"))
        proposed = json.loads(args.index.read_text(encoding="utf-8"))
        if args.expected_base and base["commit"] != args.expected_base:
            parser.error("the baseline index does not match the expected commit")
        errors = check_new_models(base, proposed)
        print(json.dumps(review_new_models(base, proposed), ensure_ascii=False, indent=2))
        if errors:
            parser.exit(1, "\n".join(errors) + "\n")
    if args.term is not None:
        if not args.index.is_file():
            parser.error("index not found; run once with --refresh")
        print(json.dumps(lookup(json.loads(args.index.read_text(encoding="utf-8")), args.term, args.at,
                                country=args.country, department=args.department),
                         ensure_ascii=False, indent=2))
    elif not args.refresh and not args.check_new_against:
        parser.error("provide a term or --refresh")


if __name__ == "__main__":
    main()
