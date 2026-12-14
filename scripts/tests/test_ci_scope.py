"""Unit tests for the fail-safe docs-only CI scope detector."""

from __future__ import annotations

import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import ci_scope  # noqa: E402


class CiScopeTests(unittest.TestCase):
    def test_pure_docs_and_static_assets_allow_fast_path(self) -> None:
        self.assertTrue(ci_scope.is_docs_only(["README.md", "README_EN.md"]))
        self.assertTrue(
            ci_scope.is_docs_only(
                [
                    "README.md",
                    "CONTRIBUTING.md",
                    "CONTRIBUTING_EN.md",
                    "AGENTS.md",
                    "CLAUDE.md",
                    "LICENSE",
                    "NOTICE",
                    "docs/ROADMAP.md",
                    "docs/en/ROADMAP.md",
                    "docs/review/README.md",
                    "site/docs/roadmap.html",
                    "site/assets/badges/gigalean-zh-light.svg",
                    "site/assets/style.css",
                    ".agents/skills/lean-cn-law-start/SKILL.md",
                    ".github/ISSUE_TEMPLATE/legal_review.yml",
                    ".github/PULL_REQUEST_TEMPLATE.md",
                ]
            )
        )

    def test_any_non_doc_or_sensitive_path_disables_fast_path(self) -> None:
        sensitive = [
            "CnLaw/Semantics/LaborContract.lean",
            "CnLawNational/Stats.lean",
            "CnLaw.lean",
            "Main.lean",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "scripts/ci_scope.py",
            "scripts/build_site.py",
            "corpus/civil_code.md",
            "data/semantic_coverage/registry.json",
            "results/unified_defects_ledger.json",
            "reports/peer_ecosystem_integration.md",
            "site/assets/defects_ledger.json",
            "docs/review/proof-scope.jsonl",
            "docs/review/links/2026-12-13.jsonl",
            "docs/mapping/administrative/fine-bands.md",
            "docs/en/mapping/administrative/fine-bands.md",
            "docs/guiding-case-calibration.md",
            "docs/en/guiding-case-calibration.md",
            ".github/workflows/ci.yml",
            ".github/CODEOWNERS",
        ]
        for path in sensitive:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.is_docs_only(["README.md", path]))

    def test_empty_or_malformed_paths_fail_safe_to_full_ci(self) -> None:
        bad = [
            "",
            "README.md ",
            " README.md",
            "README.md\n",
            "README.md\x7f",
            "docs/\x85ROADMAP.md",
            "docs\\ROADMAP.md",
            "/README.md",
            "./README.md",
            "docs/../Main.lean",
            "site/./index.html",
            "docs//ROADMAP.md",
        ]
        self.assertFalse(ci_scope.is_docs_only([]))
        for path in bad:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.is_docs_only([path]))

    def test_git_rename_from_lean_to_docs_cannot_bypass_full_ci(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args: str) -> str:
                return subprocess.check_output(
                    ["git", *args],
                    cwd=root,
                    text=True,
                    stderr=subprocess.DEVNULL,
                ).strip()

            git("init")
            git("config", "user.email", "ci-scope-test@example.invalid")
            git("config", "user.name", "CI Scope Test")
            git("config", "diff.renames", "true")

            (root / "CnLaw").mkdir()
            (root / "docs").mkdir()
            (root / "CnLaw" / "Model.lean").write_text("theorem t : True := trivial\n", encoding="utf-8")
            git("add", "CnLaw/Model.lean")
            git("commit", "-m", "baseline")
            base = git("rev-parse", "HEAD")

            git("mv", "CnLaw/Model.lean", "docs/moved.md")
            git("commit", "-m", "rename lean file into docs")

            changed = ci_scope.list_changed_files(base, root)
            self.assertIn("CnLaw/Model.lean", changed)
            self.assertIn("docs/moved.md", changed)
            self.assertFalse(ci_scope.is_docs_only(changed))

    def test_non_pull_request_events_always_run_full_ci(self) -> None:
        for event in ("push", "workflow_dispatch", "schedule", ""):
            with self.subTest(event=event):
                with tempfile.TemporaryDirectory() as tmp:
                    out_file = Path(tmp) / "gh_out.txt"
                    with (
                        patch.dict(
                            os.environ,
                            {"GITHUB_EVENT_NAME": event, "GITHUB_OUTPUT": str(out_file)},
                            clear=False,
                        ),
                        patch.object(ci_scope, "resolve_pr_base") as mock_base,
                        contextlib.redirect_stdout(io.StringIO()),
                    ):
                        self.assertEqual(ci_scope.main(["--ci"]), 0)
                        mock_base.assert_not_called()
                    self.assertIn("docs_only=false\n", out_file.read_text(encoding="utf-8"))

    def test_pull_request_writes_true_only_when_all_files_are_docs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "gh_out.txt"
            sum_file = Path(tmp) / "gh_sum.md"
            with (
                patch.dict(
                    os.environ,
                    {
                        "GITHUB_EVENT_NAME": "pull_request",
                        "GITHUB_OUTPUT": str(out_file),
                        "GITHUB_STEP_SUMMARY": str(sum_file),
                    },
                    clear=False,
                ),
                patch.object(ci_scope, "resolve_pr_base", return_value="a" * 40),
                patch.object(
                    ci_scope,
                    "list_changed_files",
                    return_value=["README.md", "site/assets/badges/momentum-zh-light.svg"],
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(ci_scope.main(["--ci", "--job", "verify-core"]), 0)
            self.assertIn("docs_only=true\n", out_file.read_text(encoding="utf-8"))
            self.assertIn("Docs-only CI fast path (verify-core)", sum_file.read_text(encoding="utf-8"))

    def test_pull_request_without_merge_parent_falls_back_safely(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "gh_out.txt"
            with (
                patch.dict(
                    os.environ,
                    {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_OUTPUT": str(out_file)},
                    clear=False,
                ),
                patch.object(ci_scope, "resolve_pr_base", return_value=None),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                self.assertEqual(ci_scope.main(["--ci"]), 0)
            self.assertIn("docs_only=false\n", out_file.read_text(encoding="utf-8"))

    def test_ci_workflow_wires_scope_and_fetch_depth_across_all_worker_jobs(self) -> None:
        wf = (ci_scope.ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        self.assertEqual(wf.count("fetch-depth: 2"), 4)
        for job in ("verify-core", "verify-regressions", "verify-advisory", "verify-national"):
            self.assertIn(f"python3 scripts/ci_scope.py --ci --job {job}", wf)
        self.assertIn("steps.scope.outputs.docs_only == 'true'", wf)
        self.assertIn("steps.scope.outputs.docs_only != 'true'", wf)
        self.assertIn("scripts/tests/test_review_ledger.py", wf)
        self.assertIn("scripts/tests/test_sync_contributors.py", wf)


if __name__ == "__main__":
    unittest.main()
