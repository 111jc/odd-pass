# 梁家聪《带一次停走的减法博弈中的回文前缀》

英文题名为 *Palindromic prefixes in subtraction games with a single pass*。英文署名采用拼音 Jiacong Liang，PDF 正文、文档属性和引用条目均保留中文姓名梁家聪。v1.0 稿件日期为 2026 年 12 月 2 日。交付时为本地待作者审定稿。

## 六枚石子就能看见的问题

两人轮流从同一堆石子里取子，合法取数为 1、3、5。双方共用一次停走机会。轮到某人时若没有合法行动，此人输。数学上，把所有后继局面的值列出来，取没有出现过的最小非负整数，称为 mex。值为 0 的局面是轮到的一方的必败局面。

6 枚石子时，三种取法分别剩 5、3、1 枚。保留停走机会时，这三个局面的值都是 2。若只计取子，mex{2} 等于 0。若现在停走，对手接到的是没有停走机会的 6 枚局面。每种取法都改变奇偶性，又始终可以取 1 枚，所以普通游戏的值等于堆大小的奇偶性，此处为 0。计入这个选择，mex{0,2} 等于 1。漏掉停走会把一个先手必胜局面判为必败。把合法取数换成 1、5、9，在 10 枚处出现同样的现象。

## 一般定理与前人工作的边界

1. 设合法取数集合 D 包含 1，其余取数也都是正奇数。空堆的带停走值为 0，正偶数堆的值为 1。奇数堆的值取决于能否一次取光：可以则为 2，否则为 0。这对无限取数集合也成立。于是所有这些规则在普通游戏中有完全相同的交替序列，而加入一个停走即可从值为 2 的位置完整读出 D。
2. 把 1、3、5、7 等奇数是否属于 D 逐个写成 1 或 0。在 2k 枚处，省略当下的停走会改变 mex，当且仅当前 k 位正着读和反着读相同。奇数堆中只有 1 枚时会发生改变。证明来自映射 s ↦ 2k−s。省略停走会出错，恰好要求每个能取的 s 都留下一个本身也能取的数。再应用一次这个映射就回到原数，因而这条条件与回文完全等价。若 D 有限，改用更大堆的值计算的反向 mex 公式又恰好在 D 本身的位置失效。
3. 所有取数同时乘正整数 a 后，论文给出两种停走规则下的最小最终周期 2a、周期最早起点，以及两条 mex 公式同时成立的最早起点。原作者的算例允许任意正堆停走，即使当前取不出石子。另一种规则要求当前至少能取一次。a=1 时二者一致。两种规则得到的完整阈值列于论文定理 3。
4. 原预印本第 22 页猜想 3(b) 和最后标作 (iii) 的子句分别取 D={1,2n+1,2n+3}、D={1,2n+1,2n+5}，并量化所有正整数 a、n。按其算例的停走规则，在猜想指定的范围内，第一族恰在 n=1、堆大小 6a 时漏掉停走，第二族恰在 n=2、堆大小 10a 时漏掉停走。其余参数满足所列界。原论文早先已证的定理针对另一族，且引入了 n≥3 的条件。本文修正的是上述两个猜想子句的式 (36)。在 n≥3 的范围内，本文给出这两个子句的证明。[Larsson、Manabe、Miyadera 的论文，§4.2](https://arxiv.org/pdf/2605.14321v1#page=22)

## 选题和检索记录

检索日期为 2026 年 12 月 2 日。起初比较了组合博弈、编码理论和刚性折纸中的离散问题。刚性折纸已有一般的单顶点刚性可折充要条件；将其重新推导不足以作为新定理。多段突发删除下的序列重建已有二元和若干参数结论，作者在原工作中报告了部分解；若沿此方向继续，应先明确具体字母表与删除次数，再与更新的交集上界逐项比较。本次选择组合博弈，因为能把结论逐条对照一个明确量化、可反驳的公开猜想。[单顶点刚性折纸原论文](https://jocg.org/index.php/jocg/article/view/3013) · [多段突发插入与删除重建原论文](https://arxiv.org/abs/2504.20460)

通过公开网页与 arXiv 原文，分别以题名、作者、猜想编号、两族参数、反向 mex、奇数取数与回文前缀检索。代表性检索式包括 `"A Subtraction Nim with a Pass" "Conjecture 3"`、`"reverse-mex" "pass" "counterexample"`、`"odd" "subtraction game with a pass"`、`"palindromic" "pass" "subtraction games"`，以及“减法博弈 停走 奇数 反向 mex”。同时查阅了可被搜索引擎索引的 Zenodo、MathDB 等页面。MathDB 中检出的加法型猜想 2 与本稿讨论的猜想 3 是不同命题。

| 最接近的原始文献 | 已有结果及与本稿的关系 |
| --- | --- |
| [Larsson、Manabe、Miyadera，2026 年 5 月](https://arxiv.org/abs/2605.14321v1) | 已证特定偶比率三步族的公式，§4.2 提出本稿处理的两个奇比率猜想子句。算例 Table 1、Theorem 4 的证明具体说明了小堆能否停走。 |
| [Low，2026 年 10 月](https://arxiv.org/abs/2610.25829v1) | 已分类两步减法游戏的一次停走值序列。两步情形本身有在先工作。 |
| [Low，2026 年 11 月修订版](https://arxiv.org/abs/2611.30147v2) | 研究添加取数后序列能否保持不变；§2 给出低于最小取数时的边界约定。 |
| [Horrocks、Nowakowski，2003](https://math.colgate.edu/~integers/dg1/dg1.pdf) | 给出带停走八进制博弈的序列规律与周期检验。单纯证明存在周期已有文献基础。 |

OpenAlex 按原预印本 DOI 检得记录 W7161245234。本次按引用关系查询时，它收录的一篇引用文献为 Low 的 2026 年 11 月预印本。数据库收录会变化。另用 Crossref 作题名检索，靠前的返回项未提供新的相关题录。Semantic Scholar 的 API 当次返回限流，未计入有效覆盖。已查材料中未找到同时给出本文的两项边界反例或一般回文判据的先行稿。未收录、采用其他术语、近期上传以及尚未公开的工作仍可能存在。[OpenAlex 原作记录](https://openalex.org/W7161245234) · [引用查询](https://api.openalex.org/works?filter=cites%3AW7161245234)

## 重跑与核对

使用 `lean-toolchain` 指定的官方 Lean 4.19.0。在解压后的同一目录运行以下命令。Lean 文件只导入标准库 `Std`。Python 程序只使用标准库，无需下载安装项目依赖。

```text
lean --version
lean -DwarningAsError=true OddPass.lean
python verify.py
```

退出码应均为 0。Lean 的 `#print axioms` 列出了各主要定理实际依赖的基础公理，联合集合为 `propext`、`Classical.choice`、`Quot.sound`。`verification.txt` 记录本次实跑输出。`SHA256SUMS.txt` 是 PDF、源码以及说明等文件的校验清单。可用 PowerShell 的 `Get-FileHash -Algorithm SHA256 Liang-odd-pass-v1.pdf` 或类 Unix 系统的 `sha256sum -c SHA256SUMS.txt` 核对。`CITATION.bib` 提供署名引用信息。

| 论文命题 | Lean 文件中的声明，命名空间为 OddPass |
| --- | --- |
| 真实石子堆的操作、停走条件与递推；闭式存在、唯一 | `RawDown`、`CanPass`、`RawSolves`、`physical_formula`、`physical_unique` |
| 普通反向公式、带停走值界、从值 2 识别取数 | `physical_plain_reverse`、`value_bound`、`recover_rule`、`binary_trace` |
| 定理 2，省略停走与反向 mex 的全部失效位置 | `reflection_iff_palindrome`、`omit_exact`、`reverse_exact` |
| 定理 3，两种边界规则与最早起点、最小周期 | `rules_by_residue`、`flip_omit_iff`、`flip_reverse`、`sharp_cutoff`、`physical_period`、`least_start`、`least_period` |
| 推论 4，两个参数族的精确纠正及实例 | `triple_reflect`、`triple_cutoff`、`triple_on_proposed_tail`、`scaled_counterexamples`、`witnesses` |

形式化中 `IsMex` 同时要求候选值缺席且每个更小的值都可达；`IsLargest` 要求 M 是一个合法取数且所有合法取数都不大于 M。源码从实际取子和停走规则出发证明闭式，再以闭式证明失效位置。独立程序从零递推所有后继值，并将结果与公式逐项比较。其检查范围为最大备选取数 19、尺度 1 到 7、两种边界，共 512 个取数集、7,168 种带尺度与边界的游戏、1,268,960 个局面。公式的全称量词由 Lean 的证明覆盖。

论文源文件 `Liang-odd-pass-v1.tex` 可用 `tectonic Liang-odd-pass-v1.tex` 或连续两次 `xelatex Liang-odd-pass-v1.tex` 编译。中文署名使用 Fandol 宋体；缺少该字体时源码尝试 SimSun。附带 PDF 已嵌入字体，阅读时无需另行安装。

## 署名、公开时间与投稿

1. 由梁家聪本人核对姓名拼写、论文论证、引文和 AI 使用披露，并决定是否认可该版本。草稿署名使用了请求者给出的姓名。AI 寻找问题、推导证明、编写程序与初稿的范围已在论文中写明。作者应按拟投场所的署名条件审视自己的实际学术贡献，并对所提交版本负责。[伦敦数学会对作者与 AI 的说明](https://www.lms.ac.uk/publications/policies/AI)
2. 希望建立可供他人核验的公开记录时，可由作者用自己的账户在 Zenodo 建立公开预印本记录，填写姓名和本人已有的 ORCID（如有），上传 PDF 与证明，选定授权条款，公开后保存版本 DOI、记录页和对应文件。记录中可填写的出版日期和平台记录的上传日期是两个字段；比对优先权时要保留实际公开版本的证据。本地文件哈希只能用于匹配内容。[Zenodo 记录与 DOI](https://help.zenodo.org/docs/deposit/about-records/) · [日期字段](https://help.zenodo.org/docs/deposit/describe-records/publication-date/)
3. 若出现署名争议，逐条对照双方公开版本的假设、结论、证明细节和日期。若自己的内容更早公开，可向相关作者或编辑提供 DOI、旧版本和明确的重合位置，请求补引或更正；若等价结论已经由他人更早公开，应在本稿中引用并说明真正新增的部分。预印本和 DOI 提供可引用、可查验的记录；学术优先权仍取决于实质内容和可证时间。对原创表达的保护也不产生对数学概念的排他权。[欧洲数学会出版实务准则](https://euromathsoc.org/code-of-practice) · [《世界知识产权组织版权条约》第二条](https://ipr.mofcom.gov.cn/zhuanti/law/conventions/wipo/1/WCT/WCT_right.html)
4. 期刊同行评审是独立的一步。相近研究出现过的 *Integers* 要求论文的叙述和措辞出自作者本人，并要求披露实质 AI 使用。现有 AI 起草稿与该刊的文字要求有差距。若考虑该刊，作者需在理解证明后亲自撰写并保留如实披露；其他期刊应逐一核对当时的具体政策。[Integers 投稿说明](https://math.colgate.edu/~integers/submit.html)
