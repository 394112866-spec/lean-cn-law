<p><img src="site/assets/logo.svg" height="40" alt="LEAN-CHINA-LAW 谕示裁定枢机"></p>

# 中国法律体系形式化建模与立法验证

[**在线门户**](https://lean-cn-law.com/) | [**认识 Lean**](https://lean-cn-law.com/docs/about-lean.html) | [**公众报告**](https://lean-cn-law.com/public/index.html) | [**研究报告**](https://lean-cn-law.com/research/index.html) | [**English**](README_EN.md)

[![CI](https://img.shields.io/github/actions/workflow/status/lean-cn-law/lean-cn-law/ci.yml?branch=main&label=CI&labelColor=181830)](https://github.com/lean-cn-law/lean-cn-law/actions/workflows/ci.yml)
[![Pages](https://img.shields.io/github/actions/workflow/status/lean-cn-law/lean-cn-law.github.io/pages.yml?branch=main&label=Pages&labelColor=181830)](https://lean-cn-law.com/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-1854C0?labelColor=181830)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-1B8CA8?labelColor=181830)](LICENSE)
[![GitHub Stars](https://img.shields.io/github/stars/lean-cn-law/lean-cn-law?style=flat&label=Stars&labelColor=181830&color=B49060&logo=github&logoColor=DFBD7E)](https://github.com/lean-cn-law/lean-cn-law/stargazers)

<p>
  <a href="https://www.gigalean.org"><picture><source media="(prefers-color-scheme: dark)" srcset="site/assets/badges/gigalean-zh-dark.svg"><img alt="MIT 全球 Lean 趋势榜：全球第 3 · 增长第 2，仅次于 Google 与 DeepMind" src="site/assets/badges/gigalean-zh-light.svg" height="70"></picture></a>
  <a href="https://github.com/lexifina/awesome-formal-law"><picture><source media="(prefers-color-scheme: dark)" srcset="site/assets/badges/awesome-formal-law-zh-dark.svg"><img alt="国际法律形式化目录：中国第 1 · 全球第 4，覆盖 282 个项目" src="site/assets/badges/awesome-formal-law-zh-light.svg" height="70"></picture></a>
  <a href="https://lszoszk.github.io/lean-law-map/#china-lean-cn-law"><picture><source media="(prefers-color-scheme: dark)" srcset="site/assets/badges/momentum-zh-dark.svg"><img alt="全球 Lean 法律社区：贡献者与 Fork 全球第 1 · 超 1,200 份合并 PR · 1.4 万+ 定理" src="site/assets/badges/momentum-zh-light.svg" height="70"></picture></a>
</p>

LEAN-CHINA-LAW 是**中国首个面向成文法体系的开源 Lean 4 形式化与机器验证项目**，把现行法律、行政法规与司法解释中的硬性规则转化为计算机可严格推演的数学模型，在法律适用与修订前发现隐蔽的计算断崖、条文盲区与逻辑冲突，并提前检验修法草案的完备性。

> 开源不到 61 小时破百星、首周合并超 **1,200** 份 PR、产出超 **14,000** 条公开定理，全国 300 部现行法律全部完成基础形式化，超 **80%** 已开展深度建模。
>
> 在 [MIT 全球 Lean 趋势榜（GigaLean）](https://www.gigalean.org) 中位列 **24 小时增长第 2、综合趋势第 3**（仅次于 Google 与 Google DeepMind，领先于 Lean 4 官方仓库），在综合趋势、Star 增长与证明活动三榜同时位列全球前十，并均为法律与政策类**全球第 1**；在全球单一法域 Lean 法律形式化项目中，**贡献者人数全球第 1**、**Fork 数全球第 1**、**合并 PR 数全球第 1**。[查看国际榜单与学术引用 →](#国际榜单学术引用与权威收录)

当前进展一览（明细见[进度仪表盘](https://lean-cn-law.com/docs/dashboard.html)与[疑似漏洞复核中心](https://lean-cn-law.com/defects/index.html)）：

<!-- status-summary:start -->
| 核心维度 | 当前进度 | 概览 |
|---|---|---|
| **全国 300 部法律基础形式化** | `██████████` **100%** | 全部 **300 / 300 部**现行全国性法律完成结构化建模与全网排查（覆盖 **23,256 条**法条、**48,546 条**规则），同步完成 **584 部**国务院行政法规排查 |
| **专题深度建模（Lean 4）** | `████████░░` **82.0%** | **246 / 300** 部全国性法律已有至少一个专题的规则模型与数学证明，另覆盖 36 件司法解释、17 部行政法规与 38 件部门规章与地方细则，累计 14,318 项公开 Lean 证明。 |
| **疑似漏洞发现与人工复核** | `█░░░░░░░░░` **2.2%** | 已人工复核确认 **16 项** · 机器筛出待复核 **711 项**（其中 **501 项**已附 Lean 4 证明） |
<!-- status-summary:end -->

---

## 一、什么是 Lean 与法律形式化？为什么是今天？

- **什么是 Lean 4**：Lean 4 是数学与计算机科学前沿的**交互式定理证明器**（2026 年底，数学家 Levent Alpöge 与 Claude 基于 Lean 4 完成了约 1,700 万行、经机器验真的黎曼猜想形式化证明）。与只能抽样检查的普通程序测试和容易出现幻觉的大模型不同，Lean 能从底层公理出发，一次性证明一条规则对**所有可能输入永远成立**，或把藏在极窄边界（如“月薪多 1 元”）中的反例精准逼出。
- **法律如何形式化，边界在哪里**：我们将成文法中的刚性公式、门槛、顺位与引用关系转译为精确的数学模型交给 Lean 推演；同时严格恪守法学裁量边界——凡“情节严重”“合理期限”等需要法官结合情理判断的条款，全部留作人工输入，机器绝不越界替法官判案。
- **为什么是今天（大模型 × Lean 4）**：过去几百年，靠人工给整部法典做形式化建模成本极高；如今大模型打破了人力瓶颈，而 Lean 4 以 100% 确定性消灭大模型幻觉。两者结合，首次让全国法律体系的“数学体检”与“立法事前风洞”成为可落地的开源基础设施。完整原理与交互演示见 [《认识 Lean》](https://lean-cn-law.com/docs/about-lean.html)。

---

## 二、这个项目能做什么？

简单来说，我们把中国现行法律里的硬性规则翻译成计算机能严格推演的逻辑模型，主要做三件事：

- **给现行法律做“全网体检”**：自动排查跨法失效引用、上下位法冲突、程序死锁，以及“多赚 1 元反亏几十万”的算术断崖。
- **给修法草案做“事前风洞”**：在法律修订或司法解释出台前，用数学证明检验修改方案能否真正堵住漏洞，同时不误伤原本正常的边界情形。
- **为法律 AI 建立确定性底座**：把机器能算清的硬规则和需要法官裁量的弹性空间分开，让未来的法律 AI 在算账、引条与要件核查上零幻觉、可追溯。

### 一个真实案例：无担保债权人全票反对，破产决议却能以“150% 占比”通过？

现行 2006 年《企业破产法》里有两条单独看都很清楚的规定：

- **第 59 条第 3 款**：对债务人特定财产享有担保权的债权人，只对“通过和解协议”和“通过破产财产的分配方案”两项**没有表决权**——对其余一般事项（如财产变价方案、管理方案等）**照常享有表决权**。
- **第 64 条第 1 款**：债权人会议的决议，由出席会议的有表决权的债权人过半数通过，并且“**其所代表的债权额占无财产担保债权总额的二分之一以上**”。

两条联立起来，立刻暴露出一个跨条文口径错位：**分子里的“有表决权债权人”包含担保债权人，分母却只算“无财产担保债权总额”。**

假设一场破产财产变价方案表决，5 户有权债权人全部出席：3 户担保债权人（各 500 万元，共 1,500 万元）全投赞成票，2 户无担保债权人（600 万元、400 万元，共 1,000 万元）**全投反对票**。按两种都有文义依据的读法去算，结论截然相反：

- **读法 A（分子计入全部赞成者）**：赞成人数 3/5 过半，赞成债权额 1,500 万 ÷ 无担保总额 1,000 万 = **150% ≥ 50%**，决议**通过**——无担保债权人无一同意，连“所占比例”都超过了 100%。
- **读法 B（分子限缩为仅无担保债权）**：分子变为 0，决议**不通过**——但担保债权人的表决权在金额门槛上凭空归零，只剩“人头”意义。

借助 Lean 4，我们不仅严格证明了现行法上的上述逻辑分歧，还对 **2026 年 8 月《企业破产法（修订草案二次审议稿）》第 81 条**做了事前压力测试：

- **验证草案补丁有效且无回归**：二审稿将分母改为“对该事项有表决权的债权总额”；Lean 4 证明同口径后赞成比例恒不超过 100%，且在无担保债权人单独表决的情形下与现行法完全一致。
- **提前测出草案新边界**：若另有一名持有 1,000 万元债权的**缺席**债权人，其是否享有表决权会直接改变分母（2,500 万 vs 3,500 万）并翻转决议结果。

更多经机器验证的案例与修法建议，见 [第二期研究报告](https://lean-cn-law.com/research/phase-2.html)。

---

## 三、阅读导览

全部报告与交互工具均可在 [**在线门户（lean-cn-law.com）**](https://lean-cn-law.com/) 直接浏览（支持中英双语与手机阅读）：

- **零基础入门**：[认识 Lean：原理、架构与交互演示](https://lean-cn-law.com/docs/about-lean.html)
- **公众报告**（通俗直观、结合生活算例）：[第一期：三部民生法律边界检视](https://lean-cn-law.com/public/phase-1.html) · [第二期：全国 300 部法律数学体检](https://lean-cn-law.com/public/phase-2.html)
- **研究报告**（面向法学与立法实务界，含完整证明与修法建议）：[第一期](https://lean-cn-law.com/research/phase-1.html) · [第二期（民法典与商刑专题）](https://lean-cn-law.com/research/phase-2.html) · [第三期（全国 300 部法律扩展）](https://lean-cn-law.com/research/phase-3.html)
- **实时进度与复核**：[进度仪表盘](https://lean-cn-law.com/docs/dashboard.html) · [疑似漏洞复核中心](https://lean-cn-law.com/defects/index.html)
- **规划与指南**：[演进路线图](https://lean-cn-law.com/docs/roadmap.html) · [参与共建指南](CONTRIBUTING.md)

---

## 四、参与共建

欢迎法学研究者、立法工作者、实务律师、财税与人力从业者以及开发者一起参与：

### 方式一：零代码参与法学复核或提交线索

- **无需编程或 GitHub 账号**：打开 [在线复核页面](https://lean-cn-law.com/review.html) 搜索熟悉的法律，写下一句实务反例、遗漏前提或司法解释依据即可参与，署名方式完全由您决定。
- **在 GitHub 参与**：通过 [Issues 模板](https://github.com/lean-cn-law/lean-cn-law/issues/new/choose) 提交法条漏洞线索、复核意见或提名新法规，或在 [Discussions](https://github.com/lean-cn-law/lean-cn-law/discussions) 参与讨论。

### 方式二：三句话提示词，让 AI 助手带你完成一次贡献

将下方三句话直接发给支持读取仓库的 AI 助手（Claude Code、Codex、Cursor、Antigravity、OpenCode、WorkBuddy、千问、DeepSeek、豆包等）。**不懂法律、不会编程也可以原样发送**；如有明确关注方向，可顺手补一句“我做劳动争议，只想判断一个实务问题”：

```text
请读 https://github.com/lean-cn-law/lean-cn-law 最新 main 的 AGENTS.md 和 .agents/skills/lean-cn-law-start/SKILL.md。
结合路线图和社区进展，查重后直接做完并验证一个有价值的专题，只有部分材料也请先交付能核对的结果。
需要我判断时再问，代我公开发布前先确认。
```

仓库内置的官方技能会自动按你的目标分工：有代码环境的助手负责查重、建模与验证，仅用浏览器也可直接参与法学复核。

### 方式三：加入社区微信群

诚邀法学专业人士、立法与司法实务工作者及开源维护者扫码入群交流（若二维码过期，点击图片即可获取最新群码）：

<p>
  <a href="https://lean-cn-law.com/wechat/"><img src="site/assets/wechat-group-qr.png" width="200" alt="Lean CN Law 社区微信群二维码"></a>
</p>

公众交流与法学复核请联系 [`hello@lean-cn-law.com`](mailto:hello@lean-cn-law.com)，机构科研合作请联系 [`partners@lean-cn-law.com`](mailto:partners@lean-cn-law.com)。

---

## 五、国际认可与开源生态

### 国际榜单、学术引用与权威收录

**MIT 全球 Lean 趋势榜（[GigaLean](https://www.gigalean.org)）**

- **综合趋势全球第 3、24 小时增长全球第 2**：仅次于 Google 与 Google DeepMind，领先于 Lean 4 官方仓库；曾连续 10 期位居全球前四，与 OpenAI、Google DeepMind、Google 同列榜单前列。
- **三榜同时位列全球前十**：在全网 1,800 余个 Lean 项目中，综合趋势、Star 增长与证明活动三个榜单同时跻身全球前十。
- **法律与政策分类三榜均为全球第 1**：在综合趋势、Star 增长与证明活动三项榜单的法律与政策分类中均居第 1（综合趋势与证明活动前 25 名中唯一上榜的法律项目）。

**全球法律形式化社区与 GitHub 排名**

- **全球单一法域 Lean 法律项目（[Lean Law Map](https://lszoszk.github.io/lean-law-map/#china-lean-cn-law)）**：
  - **贡献者人数全球第 1**
  - **Fork 数全球第 1**
  - **合并 PR 数全球第 1**（开源不到 5 天合并破千，首周超 1,200 份）
- **GitHub 全球与分话题 Fork 排名**：
  - **2026 年 12 月全球新建 Lean 仓库 Fork 数第 2**（8,700 余个仓库中仅次于 Google DeepMind）
  - **开源首周全球新建 Lean 仓库 Fork 数第 1**
  - **计算法学（`computational-law`）话题 Fork 数全球第 1**
  - **中国法律（`china-law`）话题 Fork 数全球第 1**
  - **法律科技（`legal-tech`）Lean 仓库 Fork 数全球第 1**
- **国际权威目录中国代表**：在收录 282 个各国项目的 [Awesome Formal Law](https://github.com/lexifina/awesome-formal-law) 中位列**中国第 1、全球第 4**；在覆盖 64 国的 [World Laws in Lean](https://github.com/kaminskypavel/lean-world-laws) 中列为中国最大代表项目；获 [Legalese](https://github.com/legalese/legal-formalization-resources)、[Silent Stars](https://github.com/capuz/silentstars) 与 [Ssalmukstar](https://git.ssalmukstar.com/en/c/learn/) 收录。

**跨法域借鉴、学术引用与基准收录**

- **方法论输出**：美国移民法形式化项目 [lean-us-immigration](https://github.com/TingRubato/lean-us-immigration) 在其 `NOTICE` 中正式声明借鉴本项目的证明规范与语料复核流程。
- **学术引用**：研究论文 [StatuteCert-CN](https://github.com/ctf714/lean-china-law) 正式引用本项目，评价我们**开创**（*pioneered*）了中国法 Lean 4 形式化探索；[LawDiff](https://github.com/hhr2449/LawDiff) 与 [Policy-Comparison](https://github.com/sgly2004/Policy-Comparison) 亦直接引用我们的案例与方法。
- **语料与基准收录**：入选 [vjeux/slean](https://github.com/vjeux/slean) Lean 4.36 法律测试集与麻省理工学院 [GigaLean Corpus](https://github.com/ricfulop/mit-cba-gigalean-corpus)（收录 1,939 份形式化文件），六个官方 Agent Skills 已获 [AI SOTA Feed](https://github.com/FutureGadget/ai-sota-feed-bot) 收录。

### 与美国同类项目 `lexifina/lean-us-law` 的直接对比

- **[`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law)** 侧重对美国联邦法典做大规模自动化浅层结构翻译，整体不深入逐条可执行规则建模，也缺少成体系的法学复核闭环。
- **LEAN-CHINA-LAW** 走**广度与深度并重、机器证明与法学复核闭环**的路线：在完成全部 300 部现行全国性法律与 584 部行政法规基础排查的基础上，深入开展超 14,000 项 Lean 4 数学证明与修法草案事前压力测试（如《企业破产法》2026 年修订草案二审稿），并配套面向法学界的零代码在线复核中心与公众/研究报告。

### 中文及大中华区形式化法学开源生态

我们长期关注并尊重中文及大中华区法律形式化与开放法学社区的同行探索：

- **[`lexifina/china-law`](https://github.com/lexifina/china-law)**：高质量归档中国法律法规历史修订版本，本仓库批量语料接口与其保持数据兼容。
- **[`vespertinewater/PRCLaw`](https://github.com/vespertinewater/PRCLaw)**（MIT）：建模《民法典》动产担保顺位规则，已按 MIT 协议重构集成至本仓库。
- **[`hrf666666/china-tax-lean`](https://github.com/hrf666666/china-tax-lean)**（MIT）：覆盖中国 18 税种与征管流程模型，已按 MIT 协议重构集成至本仓库。
- **[`laubeing-droid/legal-math-modeling`](https://github.com/laubeing-droid/legal-math-modeling)**：侧重统一法律数学框架与多法域法理建模。
- **[`ctf714/lean-china-law`](https://github.com/ctf714/lean-china-law)**：纯 Lean 4 分片验证中央级法规互引与过时表述。
- **[`ai-yang/china-law-lean-atlas`](https://github.com/ai-yang/china-law-lean-atlas)**：面向《民法典》与三部税法的交互式规则图谱与跨条文检查。
- **[`OdeenChang/cn-law-lean`](https://github.com/OdeenChang/cn-law-lean)**：面向海量法规语料的跨法失效援引与循环引用静态核查。
- **[`futuremeng/OpenLaw`](https://github.com/futuremeng/OpenLaw)**：Go + SQLite 离线开放法律知识库与规则快照探索。
- **[`yanadsl/tw-law-lean`](https://github.com/yanadsl/tw-law-lean)**：面向中国台湾地区法规体系的静态引用核验工具链。
- **[`Witmanyin/lean-macau-law`](https://github.com/Witmanyin/lean-macau-law)**：面向中国澳门特别行政区法律文本的 Lean 形式化探索。

---

## 六、常见问题（Q&A）

**Q1：像“公序良俗”“情节严重”这类模糊条款，机器怎么判断？这个项目能用来自动判案吗？**

不能，我们也不做“自动判案”。真实判案涉及证据采信、事实认定与法官裁量，我们绝不让机器越界替代法官。遇到这类弹性概念时，模型里只留出一个空白输入接口，现实中到底算不算完全交由人来认定；但只要认定结果确定，后续的法律后果、顺位与金额计算是否逻辑自洽，机器就能严格检验。

**Q2：怎么保证 Lean 代码忠实于法条原文，不把正常条文误报成漏洞？**

我们采用“**AI 交叉核对 + 可复现反例 + 开放法学复核**”的漏斗式把关。每条疑似漏洞都会附上对应法条、建模前提与可复现反例，请法学研究者和实务律师直接判断：这是法条本身有改进空间，还是建模漏掉了隐含前提或司法解释？此前《民法典》第 1121 条同时死亡推定与《公司法》失权股权表决分母等问题，都是经社区法学复核后迅速校准修正的。

**Q3：算税费、查法条冲突用普通 Python 脚本不就能做吗？为什么要用 Lean 4？**

普通脚本本质上只能做有限样例测试——哪怕跑完一万组数值，依然可能漏掉藏在某个极端边界里的断崖。Lean 4 是数学定理证明器，能一次性证明一条修法补丁对**任意合法输入**都彻底消除漏洞，也能在编译期检查全库数千条跨法引用是否闭合，并在类型层面严格区分法律、行政法规与司法解释的效力位阶。

**Q4：上世纪 80 年代就有人做过“法律专家系统”但大多失败了，今天有什么本质不同？**

当年法律专家系统卡在三道墙上：纯手工编码追不上修法、零散 `if-else` 覆盖不了极端边界、以及试图替法官做价值判断。今天，大模型把数年手工建模压缩到天级，Lean 4 定理证明器以 100% 确定性消灭大模型幻觉并覆盖无穷输入，同时我们明确将价值裁量保留给人类法官，只死磕刚性规则。

**Q5：把法律漏洞公开出来，会不会被人拿去钻空子？**

恰恰相反。有资源钻法条空子的逐利者早已利用信息差在暗处套利；把潜伏在边界里的算术断崖、程序盲区和罚则倒挂透明公开，既能帮助普通劳动者、纳税人和当事人提前避坑，也能为立法和司法机关提供清晰可复现的修法依据，推动漏洞及时修补。

**Q6：我不懂 Lean、不会编程（或不懂法律），也能参与吗？**

完全可以。懂法律的朋友可以直接在线复核条文、挑出误报或提名新法规；懂技术的朋友可以参与建模与证明；哪怕两者都不熟，直接把第四节的三句话发给你的 AI 助手，也能迈出第一步。

---

## 七、贡献者、版权协议与免责声明

无论是提交代码、参与法学复核，还是提出一条建议，都是本项目的重要贡献者。感谢每一位参与者！

<a id="contributors"></a>

<!-- contributors:start -->
<table>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/1152405245hwc-coder">
        <img src="https://avatars.githubusercontent.com/u/279400421?v=4&amp;s=96" width="64" height="64" alt="1152405245hwc-coder" /><br />
        <sub><b>@1152405245hwc-coder</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Acfufu">
        <img src="https://avatars.githubusercontent.com/u/73582072?v=4&amp;s=96" width="64" height="64" alt="Acfufu" /><br />
        <sub><b>@Acfufu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/alan-yahya">
        <img src="https://avatars.githubusercontent.com/u/67372285?v=4&amp;s=96" width="64" height="64" alt="alan-yahya" /><br />
        <sub><b>@alan-yahya</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/alexfanzong">
        <img src="https://avatars.githubusercontent.com/u/252719942?v=4&amp;s=96" width="64" height="64" alt="alexfanzong" /><br />
        <sub><b>@alexfanzong</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/asecond001">
        <img src="https://avatars.githubusercontent.com/u/45568874?v=4&amp;s=96" width="64" height="64" alt="asecond001" /><br />
        <sub><b>@asecond001</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/Athanasy-uni">
        <img src="https://avatars.githubusercontent.com/u/72398914?v=4&amp;s=96" width="64" height="64" alt="Athanasy-uni" /><br />
        <sub><b>@Athanasy-uni</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Charlie-Wang-03">
        <img src="https://avatars.githubusercontent.com/u/133667618?v=4&amp;s=96" width="64" height="64" alt="Charlie-Wang-03" /><br />
        <sub><b>@Charlie-Wang-03</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/ChenfaZheng">
        <img src="https://avatars.githubusercontent.com/u/80394200?v=4&amp;s=96" width="64" height="64" alt="ChenfaZheng" /><br />
        <sub><b>@ChenfaZheng</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/congwen-dotcom">
        <img src="https://avatars.githubusercontent.com/u/319395646?v=4&amp;s=96" width="64" height="64" alt="congwen-dotcom" /><br />
        <sub><b>@congwen-dotcom</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/crazywoola">
        <img src="https://avatars.githubusercontent.com/u/100913391?v=4&amp;s=96" width="64" height="64" alt="crazywoola" /><br />
        <sub><b>@crazywoola</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/GarrisonDivision">
        <img src="https://avatars.githubusercontent.com/u/143795476?v=4&amp;s=96" width="64" height="64" alt="GarrisonDivision" /><br />
        <sub><b>@GarrisonDivision</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/HDH666">
        <img src="https://avatars.githubusercontent.com/u/64251988?v=4&amp;s=96" width="64" height="64" alt="HDH666" /><br />
        <sub><b>@HDH666</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/jiashenggu">
        <img src="https://avatars.githubusercontent.com/u/32376856?v=4&amp;s=96" width="64" height="64" alt="jiashenggu" /><br />
        <sub><b>@jiashenggu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/King-ty">
        <img src="https://avatars.githubusercontent.com/u/56447783?v=4&amp;s=96" width="64" height="64" alt="King-ty" /><br />
        <sub><b>@King-ty</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/laazy">
        <img src="https://avatars.githubusercontent.com/u/27678339?v=4&amp;s=96" width="64" height="64" alt="laazy" /><br />
        <sub><b>@laazy</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/LaugHan">
        <img src="https://avatars.githubusercontent.com/u/41116918?v=4&amp;s=96" width="64" height="64" alt="LaugHan" /><br />
        <sub><b>@LaugHan</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/LianghongMo">
        <img src="https://avatars.githubusercontent.com/u/119024240?v=4&amp;s=96" width="64" height="64" alt="LianghongMo" /><br />
        <sub><b>@LianghongMo</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/linbing110">
        <img src="https://avatars.githubusercontent.com/u/202642616?v=4&amp;s=96" width="64" height="64" alt="linbing110" /><br />
        <sub><b>@linbing110</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Luminous50">
        <img src="https://avatars.githubusercontent.com/u/367756206?v=4&amp;s=96" width="64" height="64" alt="Luminous50" /><br />
        <sub><b>@Luminous50</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/maix00">
        <img src="https://avatars.githubusercontent.com/u/59402841?v=4&amp;s=96" width="64" height="64" alt="maix00" /><br />
        <sub><b>@maix00</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/mengmengjiang1999">
        <img src="https://avatars.githubusercontent.com/u/37472162?v=4&amp;s=96" width="64" height="64" alt="mengmengjiang1999" /><br />
        <sub><b>@mengmengjiang1999</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/messyqokee">
        <img src="https://avatars.githubusercontent.com/u/59786486?v=4&amp;s=96" width="64" height="64" alt="messyqokee" /><br />
        <sub><b>@messyqokee</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Nimm0ny">
        <img src="https://avatars.githubusercontent.com/u/256015767?v=4&amp;s=96" width="64" height="64" alt="Nimm0ny" /><br />
        <sub><b>@Nimm0ny</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Penryn-wu">
        <img src="https://avatars.githubusercontent.com/u/317384188?v=4&amp;s=96" width="64" height="64" alt="Penryn-wu" /><br />
        <sub><b>@Penryn-wu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/picasso250">
        <img src="https://avatars.githubusercontent.com/u/1884104?v=4&amp;s=96" width="64" height="64" alt="picasso250" /><br />
        <sub><b>@picasso250</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/RichardHuang0001">
        <img src="https://avatars.githubusercontent.com/u/92980576?v=4&amp;s=96" width="64" height="64" alt="RichardHuang0001" /><br />
        <sub><b>@RichardHuang0001</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/ripple-zhu">
        <img src="https://avatars.githubusercontent.com/u/367739163?v=4&amp;s=96" width="64" height="64" alt="ripple-zhu" /><br />
        <sub><b>@ripple-zhu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/SamirXueFCIPS">
        <img src="https://avatars.githubusercontent.com/u/369047295?v=4&amp;s=96" width="64" height="64" alt="SamirXueFCIPS" /><br />
        <sub><b>@SamirXueFCIPS</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/scruple2026">
        <img src="https://avatars.githubusercontent.com/u/281195729?v=4&amp;s=96" width="64" height="64" alt="scruple2026" /><br />
        <sub><b>@scruple2026</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Sierror0908">
        <img src="https://avatars.githubusercontent.com/u/168181687?v=4&amp;s=96" width="64" height="64" alt="Sierror0908" /><br />
        <sub><b>@Sierror0908</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/sunyufeilaw">
        <img src="https://avatars.githubusercontent.com/u/135318101?v=4&amp;s=96" width="64" height="64" alt="sunyufeilaw" /><br />
        <sub><b>@sunyufeilaw</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/SZULIN02">
        <img src="https://avatars.githubusercontent.com/u/360780132?v=4&amp;s=96" width="64" height="64" alt="SZULIN02" /><br />
        <sub><b>@SZULIN02</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/taohuang1998th-droid">
        <img src="https://avatars.githubusercontent.com/u/269095561?v=4&amp;s=96" width="64" height="64" alt="taohuang1998th-droid" /><br />
        <sub><b>@taohuang1998th-droid</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/TingRubato">
        <img src="https://avatars.githubusercontent.com/u/29974463?u=90e21a077d5b1efdfafeeaac39060291cc8ec705&amp;v=4&amp;s=96" width="64" height="64" alt="TingRubato" /><br />
        <sub><b>@TingRubato</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/tongkeliu">
        <img src="https://avatars.githubusercontent.com/u/119164437?v=4&amp;s=96" width="64" height="64" alt="tongkeliu" /><br />
        <sub><b>@tongkeliu</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/Trut2110">
        <img src="https://avatars.githubusercontent.com/u/178450668?v=4&amp;s=96" width="64" height="64" alt="Trut2110" /><br />
        <sub><b>@Trut2110</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/vexpaer">
        <img src="https://avatars.githubusercontent.com/u/57309907?u=d3853c894a65da5f03e6b0f3231fe89f401f0f98&amp;v=4&amp;s=96" width="64" height="64" alt="vexpaer" /><br />
        <sub><b>@vexpaer</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/w1ndz321">
        <img src="https://avatars.githubusercontent.com/u/106135010?v=4&amp;s=96" width="64" height="64" alt="w1ndz321" /><br />
        <sub><b>@w1ndz321</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/weartem13">
        <img src="https://avatars.githubusercontent.com/u/146886523?v=4&amp;s=96" width="64" height="64" alt="weartem13" /><br />
        <sub><b>@weartem13</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/WenjieChenfromChina">
        <img src="https://avatars.githubusercontent.com/u/159882841?v=4&amp;s=96" width="64" height="64" alt="WenjieChenfromChina" /><br />
        <sub><b>@WenjieChenfromChina</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/xueli142">
        <img src="https://avatars.githubusercontent.com/u/186011366?v=4&amp;s=96" width="64" height="64" alt="xueli142" /><br />
        <sub><b>@xueli142</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/YinkaiYu">
        <img src="https://avatars.githubusercontent.com/u/104674783?v=4&amp;s=96" width="64" height="64" alt="YinkaiYu" /><br />
        <sub><b>@YinkaiYu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/youwei16">
        <img src="https://avatars.githubusercontent.com/u/40784982?v=4&amp;s=96" width="64" height="64" alt="youwei16" /><br />
        <sub><b>@youwei16</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/yuhaodi11-maker">
        <img src="https://avatars.githubusercontent.com/u/297318140?v=4&amp;s=96" width="64" height="64" alt="yuhaodi11-maker" /><br />
        <sub><b>@yuhaodi11-maker</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/zaenzhang">
        <img src="https://avatars.githubusercontent.com/u/23573175?v=4&amp;s=96" width="64" height="64" alt="zaenzhang" /><br />
        <sub><b>@zaenzhang</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/Zhen1999">
        <img src="https://avatars.githubusercontent.com/u/64884652?v=4&amp;s=96" width="64" height="64" alt="Zhen1999" /><br />
        <sub><b>@Zhen1999</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/zhoukirk">
        <img src="https://avatars.githubusercontent.com/u/197412012?v=4&amp;s=96" width="64" height="64" alt="zhoukirk" /><br />
        <sub><b>@zhoukirk</b></sub>
      </a>
    </td>
  </tr>
</table>
<!-- contributors:end -->

- **开源协议**：本项目代码、验证模型与研究文档采用 **Apache License 2.0**（详见 [`LICENSE`](LICENSE)）；`corpus/` 目录内收录的中国法律法规与司法解释原文依据《中华人民共和国著作权法》第五条第（一）项属于公有领域文件（详见 [`NOTICE`](NOTICE)）。
- **免责声明**：本项目全部内容仅用于立法技术研究、法学教育交流与公共讨论，**不构成任何具体案件、劳动争议、遗产分配或税务申报的正式法律意见、律师建议、税务筹划方案或司法裁判依据**。现实个案请结合全部证据材料、最新有效规定与专业律师、税务师意见处理。

## 八、Star History

开源不到 61 小时破百星、首周合并超 1,200 份 PR；在 2026 年 12 月全球新建 Lean 仓库中 Fork 数位列第 2（仅次于 Google DeepMind），曾在 MIT 全球 Lean 趋势榜连续 10 期位居前四，并在综合趋势、Star 增长与证明活动三榜同时位列全球前十、均为法律类第 1。

[![GitHub Star 数量随时间的变化](https://api.star-history.com/svg?repos=lean-cn-law/lean-cn-law&type=Date)](https://www.star-history.com/#lean-cn-law/lean-cn-law&Date)
