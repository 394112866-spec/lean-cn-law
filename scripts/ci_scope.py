#!/usr/bin/env python3
"""Fail-safe changed-file scope detector for the docs-only CI fast path.

Only returns ``docs_only=true`` on ``pull_request`` events when the diff against
the merge commit's first parent (``HEAD^1``) is non-empty and every touched path
falls strictly inside the documentation, static site, or agent-skill allowlist.
All other events (``push``, ``workflow_dispatch``) and any error or unknown path
fall back to ``docs_only=false`` so full Lean + Z3 verification always runs.
"""

from __future__ import annotations

import argparse
import os
import subprocess
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parents[1]

DOCS_ONLY_EXACT_FILES = frozenset(
    {
        "README.md",
        "README_EN.md",
        "CONTRIBUTING.md",
        "CONTRIBUTING_EN.md",
        "AGENTS.md",
        "CLAUDE.md",
        "LICENSE",
        "NOTICE",
        ".github/PULL_REQUEST_TEMPLATE.md",
    }
)

DOCS_ONLY_PREFIXES = (
    "docs/",
    "site/",
    ".agents/skills/",
    ".github/ISSUE_TEMPLATE/",
)

# Machine-verified ledgers and generated/cross-checked docs under allowlisted
# directories; touching them always falls back to full CI.
DOCS_ONLY_EXCLUDED_FILES = frozenset(
    {
        "site/assets/defects_ledger.json",
        "docs/review/proof-scope.jsonl",
        "docs/mapping/administrative/fine-bands.md",
        "docs/en/mapping/administrative/fine-bands.md",
        "docs/guiding-case-calibration.md",
        "docs/en/guiding-case-calibration.md",
    }
)


def _normalize_relpath(raw: str) -> str | None:
    if not raw or raw != raw.strip() or "\\" in raw:
        return None
    if any(ord(ch) < 32 or 0x7F <= ord(ch) <= 0x9F for ch in raw):
        return None
    if raw.startswith("/") or raw.startswith("./"):
        return None
    parts = raw.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None
    return raw


def is_docs_only_path(raw: str) -> bool:
    """Return True iff *raw* is strictly within the docs-only allowlist."""
    path = _normalize_relpath(raw)
    if path is None or path in DOCS_ONLY_EXCLUDED_FILES:
        return False
    if path.startswith("docs/review/") and path.endswith(".jsonl"):
        return False
    if path in DOCS_ONLY_EXACT_FILES:
        return True
    return any(path.startswith(prefix) for prefix in DOCS_ONLY_PREFIXES)


def is_docs_only(paths: Iterable[str]) -> bool:
    """Return True iff *paths* is non-empty and every entry is docs-only."""
    items = list(paths)
    if not items:
        return False
    return all(is_docs_only_path(item) for item in items)


def resolve_pr_base(root: Path = ROOT) -> str | None:
    """Resolve ``HEAD^1`` only when ``HEAD`` is a PR merge commit (has ``HEAD^2``)."""
    try:
        subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", "HEAD^2^{commit}"],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        )
        return subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", "HEAD^1^{commit}"],
            cwd=root,
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def list_changed_files(base: str, root: Path = ROOT) -> list[str]:
    """Return repo-relative paths changed between *base* and ``HEAD`` without rename elision."""
    output = subprocess.check_output(
        ["git", "-c", "diff.renames=false", "diff", "--name-only", "--no-renames", "-z", base, "HEAD", "--"],
        cwd=root,
    )
    if not output:
        return []
    return [entry.decode("utf-8", errors="strict") for entry in output.split(b"\x00") if entry]


def write_github_output(docs_only: bool, changed_count: int) -> None:
    output_path = os.environ.get("GITHUB_OUTPUT")
    if not output_path:
        return
    with Path(output_path).open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(f"docs_only={'true' if docs_only else 'false'}\n")
        handle.write(f"changed_count={changed_count}\n")


def write_step_summary(docs_only: bool, changed_files: list[str], job_label: str) -> None:
    summary_path = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_path or not docs_only:
        return
    preview = ", ".join(f"`{p}`" for p in changed_files[:8])
    if len(changed_files) > 8:
        preview += f" (+{len(changed_files) - 8} more)"
    with Path(summary_path).open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(
            f"### Docs-only CI fast path ({job_label})\n"
            f"Skipped Lean 4 compilation and Z3 sweeps because all {len(changed_files)} changed file(s) "
            f"are strictly within the documentation/site allowlist: {preview}.\n"
        )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ci", action="store_true", help="evaluate GitHub Actions PR scope")
    parser.add_argument("--base", help="explicit base commit ref to diff against HEAD")
    parser.add_argument("--job", default="verify", help="job label for GitHub step summary")
    args = parser.parse_args(argv)

    docs_only = False
    changed: list[str] = []

    if args.ci:
        event = os.environ.get("GITHUB_EVENT_NAME", "")
        if event == "pull_request":
            base = resolve_pr_base(ROOT)
            if base:
                try:
                    changed = list_changed_files(base, ROOT)
                    docs_only = is_docs_only(changed)
                except (OSError, subprocess.CalledProcessError, UnicodeDecodeError):
                    docs_only = False
    elif args.base:
        changed = list_changed_files(args.base, ROOT)
        docs_only = is_docs_only(changed)

    write_github_output(docs_only, len(changed))
    write_step_summary(docs_only, changed, args.job)
    print(f"docs_only={'true' if docs_only else 'false'} (changed_files={len(changed)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
