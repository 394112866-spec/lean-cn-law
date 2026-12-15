# 对形式化本身的法学复核 / Legal review of the formalization

关联 [#1966](https://github.com/lean-cn-law/lean-cn-law/issues/1966) 和 [#2148](https://github.com/lean-cn-law/lean-cn-law/pull/2148/files)。

这里要核对的是**既有模型是否忠实表达现行版或指定历史版的条文**，不是认定法律本身有漏洞。Lean 可以验证模型内的推导；法律复核另问模型的主体、前提、范围和结论是否有法源支持。以下材料均来自没有人为改写的原文、Semantics 模型及已有抽取。它们是待核问题，不是错误结论、人工表决或已分配的 T01 题包。

This pilot asks whether existing models faithfully capture their version-bound sources, not whether the legislation itself is defective. It uses unmodified source text, Semantics and existing Norm records. The cards are questions for review, not confirmed errors, opinions or assigned T01 packets.

| 复核类型 / Dimension | 真实条文与需要区分的语义 / Source and review question |
| --- | --- |
| 枚举范围扩大或缩小 / Enumeration scope | 第96条的「县级以上」在映射里分为县级与县级以上；第111条的明列项及「等」是否保留开放范围？ |
| 主体、角色、动作 / Subject, role, action | 第57条的最高机关与常设机关；第116条的批准与备案是否各有正确主体，是否还有未表达的生效条件？ |
| 条件、例外和未知 / Preconditions, exceptions, unknown | 第74条「非经许可」的方向和会期；第116条批准机关的所属地域及证据缺失时如何处理。 |
| 比较边界与分母 / Threshold and denominator | 第64条「以上」与「过」对等号的处理不同；是否都以全体代表而非出席者为分母？ |
| 期限和法源版本 / Duration and edition | 第60条通常选举与紧急情况下的起算、期间是否区分；第93条届期相同是否被扩大为个案起止日相同；第111条历史版与当前结构化对照是否分别保留。 |
| 抽取和覆盖 / Extraction and coverage | 第74条条件字段和原文的否定方向；第64条第一款真实抽取只结构化提议不等于已经抽出表决门槛；第111条列举标记、切分和固定原文覆盖。 |

## 重现 / Reproduce

```sh
lake build +CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization +CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousLegislation +CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers +CnLaw.Semantics.Constitution.StateInstitutions.CentralMilitaryCommission +CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.DeputyProtection +CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.LegislativePowers +CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress +CnLaw.Kernel.InterpretationReview
python scripts/export_review_comparison_examples.py -o build/review-comparison-examples.json --html build/review-comparison-preview.html
```

[Lean 入口](../../scripts/ExportReviewComparisonReadings.lean)读取实际的 `LegalModel.reading`、法源和枚举映射条目，产生待核题面；[样例选择清单](comparison-examples.json)只提供定位和展示信息，不写读法和问题。没有 Reading 的纯抽取或覆盖卡不补造一个。若本地法源树和固定提交不一致，则拒绝导出。题包未匹配时保持未关联。

The Lean entry point produces questions from actual models and their mapping entries; the selection manifest only locates examples. Pure extraction or coverage cards do not acquire an invented Reading. The exporter rejects mixed source revisions and leaves unmatched examples unlinked.

默认并排看原文与模型读法；真实映射行和原标识可见，例如「批准」和 `.approve` 都保留。可单独展开固定版 Lean 与 Norm 来源。第111条的分片可还原真实 `what` 字段，文字覆盖单列未覆盖字符，不冒充法律意义完整。预览只读，不提交意见。

The default view shows the original and model reading side by side, including actual mapping entries and verbatim identifiers. Pinned Lean and Norm sources are expandable. Article 111’s segments reconstruct the actual `what` field; source coverage separately reports unmapped characters and is not legal completeness. The preview never submits opinions.

[完整形式化与 Norm 错误分类 / Full error taxonomy](formalization-error-taxonomy.md)
