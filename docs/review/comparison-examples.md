# 法学复核对照出口 / Source-driven legal review comparison export

关联 [#1966](https://github.com/lean-cn-law/lean-cn-law/issues/1966) 与 [T02.1 #2148](https://github.com/lean-cn-law/lean-cn-law/pull/2148/files)。

**正式读法和争点不由前端另写。** 本试点编译并读取现有 Semantics 的 `LegalModel.reading`、法源、解释结论和范围；争点按已导出的证据生成。第111条两个负向对照取自真实 Norm 和 Semantics 投影本来声明的语句变异、主体反例。纯切分和覆盖数据无对应法律 Reading 时不补造。JSON 标记未关联，既不是 T01 题包，也未进行人工审定。

No parallel front-end readings or independently authored points: the pilot evaluates existing Semantics models, including the source, conclusion and scope of their `LegalModel.reading`. The Article 111 controls are derived from the real Norm and the statement/actor counterexamples declared by its projection. Pure segmentation and coverage carry no invented reading. The export is unlinked and not a T01 packet or a completed legal review.

```sh
lake build +CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization +CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousLegislation +CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers +CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission +CnLaw.Kernel.InterpretationReview
python scripts/export_review_comparison_examples.py -o build/review-comparison-examples.json --html build/review-comparison-preview.html
```

[Lean 导出入口](../../scripts/ExportReviewComparisonReadings.lean)通过具名常量读取现有模型。 [清单](comparison-examples.json)只选定试点、区间和展示所需的原标识，不含释义和问题；它不是覆盖表。必须从包含该清单所指 Semantics 版本的工作区执行，源码版本不同就拒绝，不混用已有构建产物。

The Lean entry point evaluates named declarations. The manifest selects examples, source ranges and verbatim identifiers; it is not a coverage registry. A checkout whose law source tree differs from the evidence pin is rejected.

## 前端契约 / Display contract

- 默认显示条文原文、Semantics 原样导出的读法（或明确无对应读法）和由对照证据派生的问题。可逐卡展开固定版 Lean 源码。法条「批准」和模型 `.approve` 并列保留。
- 原文与 Norm 的严格字段互相独立。第111条第二款留出两个独立负向对照：只改变 `what`，或只改变 `who`。分别显示源记录和变异，不把测试样例写成生产缺陷。
- 展示真实 Norm 片段、重建顺序及原文覆盖区间。未覆盖字符单列。覆盖字符数不代表结构、行为或实体法律含义已经审定。
- 试点包括枚举、记录、列表、积、可选值、自然数与布尔值、命题、函数、三态和版别选择等。不是任意 Lean 类型的翻译器。脱离可追溯模型、原文版本不符或者解释字段无值时，不给默认解释。

Default to the original passage, the exact exported reading (or a clear absence), and a question derived from the comparison evidence. The user may expand commit-pinned Lean, and verbatim labels such as `.approve` remain visible next to original terms. Article 111(2) exposes two separate injected controls. Norm segments, source spans and unmapped characters are shown separately, without implying legal review or semantic completeness. The selection samples common representation shapes; it is not a universal translator.

预览是只读 HTML，不保存或提交意见。此 PR 不实现入队、可信题包匹配或律师审定。 / The HTML is read-only: it does not save or submit opinions, assign packets or pronounce on the law.
