# 法学复核对照卡：宪法样例 / Legal review comparison cards: Constitution pilot

关联 [#1966](https://github.com/lean-cn-law/lean-cn-law/issues/1966) 与 [T02.1 #2148](https://github.com/lean-cn-law/lean-cn-law/pull/2148)。以下是可供工作台试读的**公开证据样例**，不是 `review-points/1` 题包，不是律师意见，也不是已审定结论。没有可信题包时保持未关联，不编造题号。没有实现自动导入或改动现有工作台。

Public evidence examples for testing the existing review interface, not review packets, lawyer opinions, or verified legal conclusions. Unmatched evidence stays unlinked. This draft does not implement automatic import or change the workbench.

### 展示规则 / Display contract

- 默认看固定版本原文、模型白话、问题。法条原词与模型原标识可并排，如 **批准 ↔ `.approve`**；两者不可被译文覆盖。审阅者可展开精确版本、行号及源码。展开源码不改变争点，不重置意见，也不是看过 AI 意见。
- 白话为可检查的试读说明；编辑后必须仍指到同一实际模型和语料。技术证据必须是提交固定的源码，普通说明不是 Lean 输出。未知、不适用、否定，分别显示。
- 本轮按实际法律模型的有限表示形态选样，不声称穷举 Lean 的全部类型或任意依赖类型。新形态未经专门说明，不从类型名猜法律含义；标待核，并允许切换到源码。
- 原文对照、Norm 抽取／切分、模型行为和人工判断不合并为一个通过状态。下列“变异”是对已存在真记录的负对照，不冒充生产缺陷。

Show the pinned passage and plain-language reading by default. Keep statutory words and raw identifiers side by side, e.g. **批准 ↔ `.approve`**. Users can expand exact pinned Lean source without changing the review point or its opinion. The pilot samples a finite set of model shapes, not every possible Lean type. Unknown, not applicable, and false remain distinct. Text alignment, fragmentation, model behavior and legal review have separate statuses; injected mutations are not production defects.

```sh
python scripts/export_review_comparison_examples.py -o build/review-comparison-examples.json --html build/review-comparison-preview.html
```

直接打开导出的 HTML 可试用默认白话视图和逐卡展开 Lean 源码。无登录、无网络依赖（除非点击来源链接）、不暂存或提交意见。Open the exported HTML to try the default view and expand the Lean source for each card; the preview neither stores nor transmits opinions.

固定输入是 [人工编写的试读说明](comparison-examples.json)。输出带实际原文、模型源码、源码标识，以及第111条第二款的真实抽取记录、按解码规则切分和生成覆盖区间。文件用于前端试读，不能直接交给 T01 校验。若本地是浅检出，需先取得样例指定提交；脚本不会自行联网。

The export includes original text, pinned Lean source and raw identifiers, plus the real extraction, decoder-oriented segments and generated coverage spans for Article 111(2). The exporter is offline; the pinned commit must be present locally.

### 对照卡 / Cards

#### 第 111 条 2 · committee-enumeration

原文选区：**人民调解、治安保卫、公共卫生等委员会**。模型列出人民调解、治安保卫、公共卫生三类，并保留列举以外的范围。

**待核：**三个明列项和「等」是否都表达到了？有没有添入原文没列明的第四类？ / Are the three named committees and the open marker all represented?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`inductive`, `list`；原标识 `.establish`、`.otherCommittees`。 [Lean 源码 L294–321](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L294-L321) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

#### 第 111 条 2 · committee-open-scope

原文选区：**等委员会**。明列的治安保卫委员会直接认定在列；其他种类没有已核实依据时待核，不判为排除。

**待核：**原文保留「等」后，模型是否仍把未列明的类别一律排除？ / Does the model incorrectly exclude every unlisted kind?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`function`, `option`, `three-state`；原标识 `.explicit`、`.undetermined`。 [Lean 源码 L356–378](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L356-L378) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

#### 第 111 条 2 · committee-duty-actor

原文选区：**调解民间纠纷**。该款的职责主体是居民委员会、村民委员会；人民调解委员会承担何种具体职能须另核法源。

**待核：**「调解民间纠纷」是否被错误挪给本款列出的下属委员会？ / Were the duties assigned to a subordinate committee instead of the residents’ or villagers’ committee?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`function`, `list`, `inductive`；原标识 `.mediateDisputes`、`.mediate`。 [Lean 源码 L307–354](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L307-L354) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

#### 第 111 条 1 · organization-class

原文选区：**基层群众性自治组织**。把居民委员会、村民委员会归入基层群众性自治组织；没有据此建立具体机关身份或授权。

**待核：**这项分类有没有被当成某个具体组织已成立，或已获得某项职权？ / Was an institutional class mistaken for an existing entity or a grant of powers?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`structure`；原标识 `grassrootsAutonomyType`。 [Lean 源码 L108–136](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L108-L136) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L341)

</details>

#### 第 96 条 2 · standing-scope

原文选区：**县级以上**。县级和县级以上的地方人大纳入常委会设立规则；机关类别和层级分别保留。

**待核：**模型是否漏了县级本身，或把县级以下也算进去？ / Does the county-level boundary include counties and exclude lower levels?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`product`, `list`；原标识 `.county`、`.aboveCounty`。 [Lean 源码 L417–428](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L417-L428) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L314)

</details>

#### 第 95 条 2 · classification-not-inferred

原文选区：**地方各级人民代表大会和地方各级人民政府的组织由法律规定**。不把「自治机关」自动归成一个独立的第四类实体；这里没有一个可据此直接返回的机关类别。

**待核：**这里的「未给出分类」有没有被误读成「自治机关不存在」？ / Was an unset classification mistaken for nonexistence?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`option`, `function`；原标识 `.autonomousOrgan`、`none`。 [Lean 源码 L384–399](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L384-L399) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L311)

</details>

#### 第 57 条 1 · highest-organ

原文选区：**中华人民共和国全国人民代表大会是最高国家权力机关**。全国人大是最高国家权力机关。全国人大常委会是其常设机关，不与全国人大等同。

**待核：**模型是否保留了「最高」和「常设」的区别？ / Are the supreme organ and its standing organ kept distinct?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`proposition`, `function`, `product`；原标识 `highestOrganOfStatePower`、`npcIdentity.expected`。 [Lean 源码 L30–49](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/InstitutionalPowers.lean#L30-L49) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L164)

</details>

#### 第 93 条 7 · military-term

原文选区：**中央军事委员会每届任期同全国人民代表大会每届任期相同**。给定两项届期长度，模型只核对相等；不推算某一届的起止日。

**待核：**是否只表达了同届期长度，还是额外推定了起止日或其他资格？ / Does the model assert equal terms without inventing start or end dates?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`natural-number`, `boolean`, `function`；原标识 `Nat → Nat → Bool`、`sameTerm`。 [Lean 源码 L90–100](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/CentralMilitaryCommission.lean#L90-L100) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L307)

</details>

#### 第 116 条 1 · approval-translation

原文选区：**报全国人民代表大会常务委员会批准后生效**。自治区的自治条例、单行条例报全国人大常委会批准后生效；「批准」对应源码值 `.approve`。

**待核：**「批准」是否被错译成「备案」？批准机关和「批准后生效」的条件是否都保留？ / Are approval, the approving body, and effectiveness after approval preserved separately from filing?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`inductive`, `product`, `list`；原标识 `.approve`。 [Lean 源码 L56–70](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/AutonomousLegislation.lean#L56-L70) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L349)

</details>

#### 第 111 条 2 · edition-boundary

原文选区：**公共卫生等委员会**。模型对照分别绑定各版原文；此卡只使用2018版结构化Norm，不把后版结果传播给早期版本。

**待核：**版别切换后，是否仍能回到相应原文，而不是把2018年的结构化核验当成历史版核验？ / Does each edition retain its own source and verification status?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

`parameterized-type`, `version-selection`；原标识 `LegalModel.Versioned.fromEditions`、`.amended2018`。 [Lean 源码 L364–375](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L364-L375) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

#### 第 111 条 2 · norm-segments

原文选区：**设人民调解、治安保卫、公共卫生等委员会**。按该处正式解码规则显示列举切分；「等」单列为开放标记。这不是通用分词器的输出。

**待核：**原词和分隔符能否回拼？「等」有没有被吞进机构名称？ / Can the fragments reconstruct the source field without swallowing the open marker?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

原标识 `decodeCoveredClauses`。 [Lean 源码 L325–332](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L325-L332) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

#### 第 111 条 2 · source-coverage

原文选区：**等委员会**。原文区间从已生成映射记录读取。文字映射、结构对照、法律人工审定分别显示。

**待核：**覆盖分母是否取固定原文字符而不是切词数？是否把未映射标点或未审核语义藏在一个百分比里？ / Is the denominator fixed to source characters, with gaps and semantic review shown separately?

<details>
<summary>展开 Lean 技术出处 / Show Lean source</summary>

原标识 `.otherCommittees`。 [Lean 源码 L313–321](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/CnLaw/Semantics/Constitution/StateInstitutions/LocalOrgans/Organization.lean#L313-L321) · [固定版原文](https://github.com/lean-cn-law/lean-cn-law/blob/ae294bfe238434684d751a78e55c028d985aba6f/corpus/constitution-history/edition-2018.txt#L342)

</details>

### 第111条第二款：两条负对照 / Article 111(2): two separate controls

用仓库真实抽取 `i_237` 作基线。只删除 `what` 的「等」，保留 `quote` 和主体，应由列举对照报告差异；只把 `who` 换成人民调解委员会、保持文字不变，应由主体检查报告差异。两者复用现有 Lean 回归声明，不新增业务规则。仍需另外核对：若原文和 Norm 都有「等」，但模型在无外部依据时把未知类别判为排除，则属于模型行为问题，不是漏字。

Use the actual extracted record `i_237` as the baseline. Remove only the open-list marker from `what`, or change only `who` to the subordinate mediation committee; these are distinct controls already declared in the Lean projection. If both source layers retain the marker but the model rejects an unlisted kind without evidence, that is a behavior problem rather than a missing character.
