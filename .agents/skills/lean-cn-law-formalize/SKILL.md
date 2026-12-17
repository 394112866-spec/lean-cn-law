---
name: lean-cn-law-formalize
description: "Lean 4 法条形式化建模与旧模型迁移、漏洞反例证明、语义架构门禁、NormVerify 对照、脚本与回归测试开发。Use when implementing Lean models, counterexamples, calibration, scripts, CI tooling, or regression tests in lean-cn-law."
---

# 按路线图自主推进一个专题

## 一、先找能验收的增量

执行[入口的查重步骤](../lean-cn-law-start/SKILL.md)。已有选题就深入该题。没有指定时，自行比较至少两个可行方向，按**能解决的实际问题、可惠及的同类任务、证据能否复验、与现有工作的重叠**选一项。简述选择、受影响范围和验收例，随即动手。用户时间有限，先做最小的完整验证，再把方法推广到同一专题。

- 从[路线图](../../../docs/ROADMAP.md)未完成项出发。结合看板与原帖回复定位一批尚未解决的例外、同类反例或共用工具的缺口。看板只有复核总入口时也能从实际争议反推工程任务。
- **全国法律专题合批**：运行 `python scripts/semantic_coverage.py --uncovered`，可追加 `--department Economic` 等部门过滤。先核实是否有未登记成果。按完整法律问题组织批次，优先可复核的空缺、例外和跨法衔接，兼顾已有模型的修正。同一法律只计一次，禁止为增加部数拆单，也严禁以仅照搬单句固定罚款的浅层占位模型充数（见 [`docs/decisions.md`](../../../docs/decisions.md) 实质建模准入红线）。
- **有证明的候选**先读原定理，改变一个争议前提，检验正例、边界和反例。**只有法学问题的候选**先查依据，可计算的部分建模，保留尚须人判断的分歧。查多个来源合并的旧 ID、[复核意见](../../../reports/national_300_semantic_audit/review-ledger.md)、关联 PR 和现有模块，避免重证。
- **收到法学纠偏**先复现旧反例，固定能区分两种前提的最小场景和应保持不变的正例。若错误来自共同的抽取规则或生成器，追到上游修复，重跑同类题；改完现有 Lean 定义或定理前后分别运行 `python scripts/review_impact.py snapshot --lean -o before.json` 与 `snapshot --lean -o after.json`，再执行 `diff before.json after.json` 计算受影响复核题，并通过 `review_queue.py` / `review_diff.py` 生成增量复核包回传[复核者](../lean-cn-law-legal-review/SKILL.md)。跨法推广要先核对各自的法定作用域。
- **工程任务**直接走实现与核验。先复现失败，找出同类输入，修改共用脚本并补正反例测试。给出修复前后同输入的结果、覆盖范围和剩余异常。**只读会话**也要用手头数据做一次实际核对，直接逐项核对并交付带证据的差异和检验用例。若材料包含看板，数出可见样本和各状态，列明每个编号的处理依据。
- 沿用现有模块、生成器和专题映射。切分、调度和受影响模块由仓库工具处理；普通条文 PR 不手选 CI 分片或重建顺序。按章或专题合批，独立缺陷与定向修复可单独提交。跨越多个独立子系统时先交付可复用且能独立核验的部分，说明下一批怎样接续。
- 有认领授权和权限时按[开发指南](../../../docs/developer-guide.md)查重、复用并回读 Project #1 卡片。发布前再查一遍变化，避免抢占他人任务。无写权限时本地完成并附可粘贴的交接说明。

## 二、建模与证明四大铁律（零妥协）

### 1. 反隐藏冲突铁律（The No-Hiding Rule）
在对法条进行正面形式化建模时，如果发现**边界真空、算术断崖、罚则轻重倒挂、表决或程序死锁、跨法条号错位、失效引用、或多重合法解释分歧**：
- **严禁静默绕过！** 绝对禁止通过擅自补加原文不存在的前置假设、偷偷收窄输入域、裁剪边界分支或弱化定理结论来“让一个看似干净的正面证明勉强通过”。
- **必须如实显性化并证明冲突**：
  1. 忠实按法定原文建立可执行规则（若存在多种合法法学解释，使用 [`CnLaw/Kernel/Interpretation.lean`](../../../CnLaw/Kernel/Interpretation.lean) 将各候选解释分支与法源依据并列建模）；
  2. 编写**实质、非平凡的反例或分歧定理**（严禁 `True`、`1 = 1` 或在假设中循环预设矛盾的假证明），用纯内核严格证出该边界真空、倒挂或解释分歧；
  3. 同步登记入缺陷复核账本（`SEMANTIC_FAULTS` / 分片映射 / 对应 `legal-review` 队列），并可另附经全称证明消除瑕疵的候选修法补丁定理，交由法学复核者定性（`legislativeDefect` / `interpretiveGap` / `constructiveLeave`）。

### 2. 法律术语相对性、既有原语复用与架构门禁
同一中文法律术语（如「善意」「占有」「亲属」「重大损失」「经营者」「行政行为」「内水」「船舶」等）在不同法律或不同编章中往往具有不同外延（可参考 `python scripts/extract_definitions.py`）：
- **按法、按条限定作用域**：除非制定法明文转致，**严禁将异义术语合并为单一全局共享类型或谓词**；应限定在所属法律与专题命名空间下并在映射文档注明定义条文与版本。
- **新建或迁移 `CnLaw/Semantics/` 前，先读两处**：
  1. **架构与法源关联细则（按需全文）**：[`semantics-architecture-ref.md`](semantics-architecture-ref.md)（与 [语料版本与内核架构参考](../../../docs/corpus-and-kernel-internals.md#法源解释与模型关联) 同步）。新增或修改的 Semantics 模块必须通过 `check_semantics_conformance.py --base` 六项硬门禁：
     - 实质定义与表示类型标记 `@[legal_model]` 并经直接 `LegalModel` 与完整 `Interpretation.Reading` / `LawSource.SourceText` 绑定；纯辅助定义才用 `@[legal_auxiliary "具体理由"]`，不得借此规避绑定；
     - 条号使用显式 `ArticleId.ordinary` / `.inserted` / `.dotted` / `.body`，禁止旧 `⟨n, s⟩`（`ArticleId.mk`）、已弃用的 `ArticleKey` / `ArticleId.numbered` 与 `DatedReference`；
     - 有限法律枚举显式标注 `@[legal_action]` 或 `@[legal_non_action]`，动作枚举绑定唯一 `Shared.ActionVocabulary.Action` 适配器，明列范围补齐 `EnumerationMapping`；
     - 多版别与效力规范统一走 `Kernel.TemporalValidity`、`Edition`、单所有权 `@[legal_edition_family]`、`@[legal_versioned_model]`、`@[legal_validity_event]` 与 `@[legal_provision_change]`，不跨文件直接复用裸 `@[legal_source]`；
     - 普通 `CnLaw/Semantics/` 严禁导入 `CnLawNational.*`、`CnLawNormVerify.*` 或 `CnLaw.Generated.*.NormVerify`；
     - `scripts/**/*.lean` 属于**仅允许删除式迁移**的历史存量，CI 增量门禁会直接拒绝在 `scripts/` 下新增或改写任何 `.lean` 文件。
  2. **先查再写——核心原语与共享组件速查表**（避免重复造轮子）：

| 法律建模需求 | 优先复用的 Kernel / Shared 模块 |
|---|---|
| 法定节假日、调休与工作日历 | `CnLaw/Kernel/StatutoryHolidayCalendar.lean`（参考 `CnLaw/Examples/PrcStateCouncilHolidays2024To2025.lean`）、`CnLaw/Kernel/TimePeriod.lean`、`CnLaw/Semantics/Shared/StatutoryTimePeriodBridge.lean` |
| 精确金额（分）、按比例清偿与多级顺位 | `CnLaw/Kernel/Basic.lean`、`CnLaw/Kernel/Allocation.lean`、`CnLaw/Semantics/Shared/StatutoryAllocation.lean` |
| 法定人数、表决比例与差额选举可解性 | `CnLaw/Kernel/VotingThreshold.lean`、`CnLaw/Semantics/Shared/StatutoryVoting.lean` |
| 数值界限、阶梯切换与开放列举 | `CnLaw/Kernel/ThresholdChange.lean`、`CnLaw/Kernel/RulePair.lean`、`CnLaw/Semantics/Shared/{NumericBounds,OpenEnumeration,ComparisonConditions}.lean` |
| 版本身份、时间效力、法源与条文沿革 | `CnLaw/Kernel/{Edition,TemporalValidity,LawSource,TextPosition,LegalModel}.lean` |
| 国家机构、地域、授权层级与多解释 | `CnLaw/Kernel/{Organization,InterpretiveAuthority,Interpretation,InterpretationReview,OfficeHolding}.lean`（`Organization.lean` 含机构与地域边界类型） |
| 跨专题动作、主题、限定与关系词汇 | `CnLaw/Semantics/Shared/{ActionVocabulary,PublicAffairs,QuantityCriteria,Relations,ActionManners}.lean` |

### 句法驱动迁移试点（宪法，[#2343](https://github.com/lean-cn-law/lean-cn-law/issues/2343)）

**重写已有形式化时**，先读[实改迁移手册](syntax-migration-ref.md)，按旧输出、单句转换、编译导出和同版边界对照四步推进。没有旧模型的新增条目不需要伪造前后对照。

- **先固定证据，再写。** 记录法源提交、版次、条/款/项和原文选区。重写已有形式化时另外冻结公有声明、推论、题包键和已观察边界。新增条目时没有旧基线，就明确写「无旧模型」，不要补造旧结果。
- **一个作者入口。** 在正式条文声明中只写一次有类型的对象、句法关系、解释及其依据。给每个可复核的词、短语或句子确定位置及角色。整句、词项投影、历史版和复核对象由该入口生成。不可把手写 model、auxiliary 或前端 JSON 移到另一文件就算完成。保留独立法律输入和证明时，说明为什么不能从节点推出。
- **让值随子树向上流。** 已迁移的非时参条文优先用 `compose_model … from_nodes … with_value …`：在树中以 `model_word` 给词项命名、只填一次类型和值，父节点直接用这些名字；完整短语也可用 `from_phrase`。不把整句结果回填为子树的输入。不新写 `assembled_value`；它保留给尚未迁移的声明。跨句引用在引用节点解析目标句法树的唯一位置和同版字段，不建公用读法清单。
- **版本和解释分开追踪。** 从版别注册、有效窗口与引用得出版次。只在有证据处保留或替换子树。未登记、材料不足与废止不能互换。原文相同不表示解释或依据相同。跨句、跨法使用实际字段或关系引用，不按同文字猜测。保留已发布的历史身份；旧入口的弃用警告只是过渡提示。
- **跨条文或句内复用术语。** 只在归属条文的词或短语节点用 `export_term` 登记一次，候选模型在原节点登记；其他位置用 `use_term` 引用该标识。模型是可重用的判断规则，应用时绑定当前条文的法源和解释对象；同名异义不合并。作者可运行 `python scripts/query_terminology.py --refresh` 生成带提交标记的索引，随后以 `python scripts/query_terminology.py '工农联盟'` 查位置与候选，无需启动 Lean。仅当候选索引需要更新时才重新生成。加 `--at YYYY-MM-DD` 可以按法律日期查看候选登记条文的已知效力；结果仍保留所有历史候选，缺少窗口显示未知，不把登记出处的效力当作调用处解释自动适用。实际查询和区分反例分别核对当前引用处及每个候选的适用条件。导入只指向明确选中的模型，原条文不依赖全仓索引。新增竞争模型时，在相应节点以 `Offer.withDifferences` 登记一句实质区别和带类型的反例：针对基线索引中每个已有模型，证明同一组已知事实、同一时点、同一解释语境下结果确定且不同；同批新模型两两比较一次。用现有的查询上下文调用 `QueryContext.distinguish`；可复用同一事实值，不另定义术语、法源或模型，不抄索引清单，也不能拿未知冒充否定。首个模型或直接复用不要求反例。用 `--check-new-against` 对比同一模块范围上干净基线生成的索引；报告由索引列旧候选，不让作者抄名单。
- **三份验收结果。** 完整度核对同版原文和应表达关系的漏、重、越界；逐字拼合不证明已表达全部法律关系。忠实度独立核对关系端点、条件、排除、极性和范围，只在有同版独立证据时使用专项 NormVerify。法学意见的版本和对象另记，不从编译、解析器、Norm 或历史意见推定当前已审。
- **给下一轮留可复现材料。** 每次 agent 按本轮仓库 skill 提交工作。输出区分新增与重写，包含精确源码位置、导出前后差异、已运行命令及未核范围。发现重复、漏项或错挂，给出最小修正及真实证据，不把合成反例放进正式释义或题包。非试点条目仍走已发布的书写接口，不凭这节绕过现行 CI。

### 3. 纯内核、精确算术与自动化变异检验
- **纯 Lean 4.36.0**（严格对齐 [`lean-toolchain`](../../../lean-toolchain)）：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、零自定义 `axiom`、零模块顶层 `set_option maxRecDepth`、不引入未解释的编译告警（明确标记、尚待迁移的兼容弃用警告单列）；全部公开定理依赖严格限于 `{propext, Classical.choice, Quot.sound}`。
- 金额统一采用整数“分”（`Nat` / `Int`），比例与份额采用正分母有理数，杜绝浮点近似；对返回 `Option` 的规则函数实行 fail-closed 防御性校验，并为 `none` 分支与临界值（0、1 分、恰好等于门槛、门槛 ±1）补充全称量化定理（拒绝空真）。
- **法定自然月/年期间防呆**：凡法条原文按「三个月」「六个月」「一年」「二年」「三年」「五年」等公历月/年计期（而非原文直写「九十日」「一百八十日」），新建或改写语义模型须优先导入 [`CnLaw/Kernel/TimePeriod.lean`](../../../CnLaw/Kernel/TimePeriod.lean)（`Ymd`、`PeriodSpec`、`computePeriodEnd`），**严禁静默硬编码 `90`/`180`/`365`/`730`/`1095`/`1825` 天近似**；确需保留显式近似对照时须标注 `-- time-period-approx-ok: <具体理由>`，并通过 `python scripts/check_time_period_hygiene.py --check-topic --base origin/main` 检查。
- **自动化边界与算子变异检验**：对关键分支，先从法源和人类给出的场景独立写出期望值，再核对模型输出及下游结果；优先运行确定性、零工作区污染的变异测试引擎 `python scripts/semantic_mutation_check.py --file <path/to/Module.lean> --check-downstream`（详见 [`docs/semantic-mutation-testing.md`](../../../docs/semantic-mutation-testing.md)）验证 `<`/`≤` 等临界条件一旦翻转会被既有定理捕获；超出自动算子范围的法定前提或例外缺失，再在隔离副本验证负控后恢复。若变异未被捕获（`SURVIVED`），补上独立约束或对照例并保留原规则（参见 [Discussion #1739](https://github.com/lean-cn-law/lean-cn-law/discussions/1739)）。

### 4. 配套规范核查、专用工具与版权防火墙
- 宣称任何漏洞或空白前，自动核查 `corpus/`、本地 `local_refs/public_domain/`（若存在）或官方公开渠道中的配套司法解释、行政法规、部门规章与登记提交材料规范；
- 线下可用 `local_refs/commercial_books_local_only/` 排查假阳性，但**严禁将受著作权保护的商业书文字提交进仓库、注释或 PR 描述**。
- **按需调用的现代专用工具**：
  - **跨版本司法解释条号映射**：`python scripts/edition_links.py --check`（需重建时运行 `python scripts/edition_links.py --mirror /path/to/china-law --write`，详见 [`docs/edition-links.md`](../../../docs/edition-links.md)），引用历史条号前先核对沿革，防止把旧解释引用的历史条号误判为失效引用；
  - **修法草案前置压测**：[`scripts/draft_stress.py`](../../../scripts/draft_stress.py)（须传对照文本/方案与 `--out <dir>`，参数见 `--help` 与 [`docs/draft-stress.md`](../../../docs/draft-stress.md)）；
  - **引用与授权证据缺口**：`python scripts/citation_evidence_gaps.py --source <id> --article <n> --paragraph <p> --as-of YYYY-MM-DD`、`python scripts/citation_candidates.py --as-of YYYY-MM-DD`、`python scripts/authority_evidence.py`；
  - **全国专题 PR 差异预览**：`python scripts/semantic_batch.py --base "<base-ref>"`；
  - **改 Lean 后复核影响分析**：修改前后分别运行 `python scripts/review_impact.py snapshot --lean -o before.json` / `after.json` → `python scripts/review_impact.py diff before.json after.json` → `review_queue.py` → `review_diff.py`（[`docs/review/README.md`](../../../docs/review/README.md)）；
  - **语义 Agent 边界评测与离线复验**：[`docs/semantic-agent-runtime.md`](../../../docs/semantic-agent-runtime.md)（`scripts/evaluate_semantic_agents.py`）。

## 三、零冲突专题 PR 目录与热点隔离

严格遵守专题 PR 隔离边界，避免多人并行合并冲突：

- **语义模块路径**：`CnLaw/Semantics/<Dept>/<Topic>/<Module>.lean`
  - 可用 `<Dept>` 目录：`Constitution`（宪法本典）、`Constitutional`、`CivilCommercial`、`Administrative`、`Economic`、`Social`、`Ecology`、`Criminal`、`Procedural`、`Shared`（或全网扫描证明置于 `CnLaw/Findings/...`）。
- **双语分片映射**（必须对称成对提供）：
  - 中文：`docs/mapping/<dept>/<topic>.md`
  - 英文：`docs/en/mapping/<dept>/<topic>.md`
  - `<dept>` 对应目录：`constitutional`、`civil-commercial`、`administrative`、`economic`、`social`、`ecology`、`criminal`、`procedural`、`cross-department`。
- **全国法律专题登记**：按[贡献指南](../../../CONTRIBUTING.md)与 [`docs/decisions.md`](../../../docs/decisions.md) 确立的实质建模准入红线（拒绝仅照搬单句固定罚款的浅层占位模型），将明确法源、条款与实质公开定理登记在 `data/semantic_coverage/<topic>.json`，执行 `python scripts/semantic_coverage.py` 并区分本次新建与补录。
- **独立专题笔记（按需）**：`docs/topics/<dept>/<topic>.md` 与 `docs/en/topics/<dept>/<topic>.md`。
- **判例校准与回放位置**：历史 `scripts/judgments/*.lean` 仅作存量回归保留（只允许删除式迁出，CI 增量门禁拒绝新增或改写 `scripts/**/*.lean`，见 [`scripts/README.md`](../../../scripts/README.md)）；新的指导性案例校准或回放证明应直接放在所属 `CnLaw/Semantics/`、`CnLaw/Examples/` 或 `CnLawNormVerify/` 模块中。
- **严禁在专题 PR 中手改以下全局自动生成热点与归档**（与 `.github/workflows/sync-status.yml` 和 `contributors.yml` 保持一致）：
  - `CnLaw.lean`、`CnLaw/AxiomAudit.lean`
  - `results/unified_defects_ledger.json`、`site/assets/defects_ledger.json`、`site/assets/contributors.json`
  - `docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`
  - `README.md`、`README_EN.md` 自动同步区
  - `site/{,en/}index.html`、`site/{,en/}docs/dashboard.html`、`site/{,en/}defects/index.html`、`site/{,en/}research/phase-3.html`
  - 已冻结的一、二期研究与公众报告归档 HTML，以及无关的 `site/public/` 图文报告。

## 四、本地全量核验与提交前自检

### 1. 文件卫生与统一核验入口
- 全量新增与修改文件必须为 **UTF-8（无 BOM）+ LF（`\n`）换行**。
- Windows 下通过 WSL 运行 Lean 时，**严禁并发运行多个 `lake build`**，以免触发 Lake 锁冲突。
- 每次提交前先检查 `git status -sb`，**严禁 `git add -A` 或 `git add .`**，始终按显式路径暂存。
- 普通条文 PR：提交到本地分支后运行 `python scripts/verify_all.py --pr`，不填 CI 分片、反向依赖或常规基线。工具从本地 `upstream/main`（或 `origin/main`）与当前提交找共同基线，自动运行现有检查；目标不是主分支时才用 `--base` 明示。只记录实际通过或未运行的项目。新模块只写表达法律模型所需的直接 `import`；依赖发现、生成登记和分片调度不由普通条文作者手写。
- 若检查报告共用语法、生成器或依赖问题，在 PR 写清具体失败和受影响范围；不为凑绿灯改无关条文或移除检查。

- 在 `main` 或同步分支上执行无基线核验时，`verify_all.py` 改用 `--no-base`，并额外执行 `python scripts/sync_registry.py --check-semantics-imports` 检查全仓语义模块可达性；`check_semantics_conformance.py` 不接受 `--no-base`，全仓盘点请用 `python scripts/check_semantics_conformance.py --inventory`。
- **NormVerify 专项**：只在有独立同版证据时核查条件、排除等关系的忠实度，不能替代由正式句法入口导出的完整度核查。只修改旧 Norm 生成输入时，才按[存量迁移参考](semantics-architecture-ref.md#f-存量迁移及提交验收)处理生成物；不要手写与正式模型平行的抽取模型。
- 新模块快速单文件预检可先执行 `lake env lean <path/to/Module.lean>` 与独立 `#print axioms` 检查；环境不全时如实记录已过与未跑项。

### 2. 提交 PR 前内置自检（对齐独立审查焦点）
在创建 PR（或转为 `Ready for review`）前，按 [`.github/PULL_REQUEST_TEMPLATE.md`](../../../.github/PULL_REQUEST_TEMPLATE.md) 与将命中的专项清单做简洁自检，不在 PR 正文预填独立审查结论：
- **核心三底线（Intent / System / Safety）**：写明源需求（Issue/Discussion/卡片）与可证伪验收边界；反查受影响的文档、Skills、测试与解析器消费者保持同步；零版权书原文、零敏感信息、不手改全局热点与冻结归档。
- **按改动命中的专项自查**：涉法条与 Lean 建模时自查原文忠实、反隐藏冲突、术语相对性、纯内核零 `sorry`/自定义公理、提交后的统一核验 `verify_all.py --pr`、深度语义覆盖实质门槛（拒绝仅照搬单句固定罚款的浅层占位模型）与双语映射成对同步；涉高影响基建路径时在 PR 正文写明**在途开放 PR 影响评估**与过渡方案（对照 [`../lean-cn-law-pr-review/high-impact.md`](../lean-cn-law-pr-review/high-impact.md)）。

### 3. 交付后贡献价值回执（按需加载）
PR 提交或本地核验交付完成后，仅面向对话中的贡献者本人按需读取 [`../lean-cn-law-start/contributor-feedback-loop.md`](../lean-cn-law-start/contributor-feedback-loop.md) 对应阶段交付简洁价值回执（绝不写入代码注释、Commit、PR 正文或评审差异）。

### AI：提交前的作者检查

从仓库根目录运行 `python scripts/author_preflight.py` 检查改动的 Lean 模块及测试。可在命令末尾指定某个仓库相对路径，只检查该文件。新增竞争解释时加 `--terminology --base <目标提交>`；若已有术语索引，另外用 `--base-index <terminology-index.json>` 提供该目标提交绿色主分支 CI 的产物。想跑仓库完整本地核验时加 `--full`。脚本会打印未运行的检查；本地通过不等于远端 CI 通过。

### AI：提交前先审作者需要写什么

- 逐项核对作者写下的类型、字段列表、组合和时点查询。只要能从已命名的句法节点、法定沿用窗口或现有事实接口推出，就不让作者重写。
- 检查作者是否在同一次声明中列了两个相同清单，或为了证明再定义一套模型。命名证明引用句法树导出的对象；事实和明确的解释选择仍由调用者提供。不能从树推出的，指出缺的具体信息，不使用空缺作否定。
- 若兼容期必须保留旧写法，先列出实际调用方；没有调用方就删。不要为了等待审阅者指出重复而保留模板代码。
