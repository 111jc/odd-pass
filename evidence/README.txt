梁家聪署名稿 v1.0 复核记录
复核日期 2026 年 12 月 2 日

对象
Palindromic prefixes in subtraction games with a single pass，英文稿 4 页。
受核原始 ZIP 的 SHA-256 为 61ddc6b1b738fb3a2a3508015332d6962757a463748efdd574cbd4819b9a9dfb。
受核 PDF 的 SHA-256 为 12de67eafa2cec83840b0fe04b2ed4a7b98b81e9e65b4b9c8bf42ead17967ac7。
受核 OddPass.lean 的 SHA-256 为 16988553ba8dcd946ffc9534b8bb9eb0a07ede8235e397b9c36835a9897e9c33。
原包八个清单项的散列与解压内容、交付目录均一致。本包为单独的复核附件。

数学判断
命题 1、定理 2、定理 3、推论 4 的结论和适用条件与 Lean 陈述相符。闭式既满足合法取子和停走递推，又是递推的唯一解。定理 2 关于反向 mex 的等式假设取数集有限。定理 3 给出两个边界规则各自的最早起点，并证明最终周期 2a 的最小性。

第 1 页摘要第 45–47 源码行可补明规则。原文算例中，正堆即使小于最小取数，仍能使用唯一的一次停走；这是正文的 P 规则。在这一约定下，原猜想 3(b) 和末项 (iii) 的式 (36) 在其声称的范围内各有一个例外 n。按原先的三步参数，第一族的失败点为 n=1、x=6a，第二族为 n=2、x=10a。命题针对原 preprint 第 22 页以正整数 a、n 量化的猜想。其前文 n≥3 的已证定理涉及不同的取数族。

若采用只有能取子才能停走的 L 规则，对任意 a>1 和有限规则 D（含 1，元素全为奇数），设 M=max D，在 x=aM+1 堆上仍处于商 M、余数 1 的位置。局面值为 2；每个反向邻居的商均为正偶数，值为 1，所以反向 mex 为 0。这条普遍性的区分已在 Review.legalConventionAtProposedStart 中另外证明。例如取数 {2,14,18}、堆大小 19，对应第一族 a=2、n=3。P 给出 0，符合反向 mex 的 0，L 给出 2，偏离反向 mex 的 0。推论 4 本身已经写明采用 P。

可用于摘要的精确英文句子
Under the convention that a pass is legal at every positive heap, the omission identity on the conjectured tail fails precisely at x = 6a when n = 1 in the first family and at x = 10a when n = 2 in the second.

原始问题位置
Larsson, Manabe, Miyadera, A Subtraction Nim with a Pass, v1, §4.2，式 (35)–(37) 和猜想 3，第 21–22 页。https://arxiv.org/pdf/2605.14321v1#page=21
同文 Table 1 及 Theorem 4 的证明计算了 h(1)=1、最小取数为 2 的情形。https://arxiv.org/html/2605.14321v1
Low, Compatible expansions and rigidity in subtraction games with a single pass, v2，§2 给出了 h(x)=0 (x<a) 的另一约定。https://arxiv.org/html/2611.30147v2

复核方法
1. 在干净目录重编原始 Lean 源码，信任级别为 0，警告视为错误。原文件列出的 19 项声明合计仅依赖 propext、Classical.choice、Quot.sound。
2. Review.lean 的通用边界引理使用原文已经证明的定理。该文件另写了只从走法递推的表格程序，分别以 Lean 内核计算核对两处反例、两种规则在 19 枚时的差别。这四个具体校验的公理依赖列表均为空。
3. 原始 verify.py 复现了 1,268,960 个局面，输出表格散列与原记录一致。
4. cycle-check.mjs 是本次另写的复核程序。对每个有限取数集合，记录普通值和带停走值的完整窗口，窗口宽度取最大合法取数。全体走法都已开放后，重复窗口使此后的联合序列完全确定。程序先从重复窗口推出实际周期，再反向寻找最小起点，并核对两种 mex 的全部暂态和一整周期。检验涵盖所有含 1、取自 1 至 23 奇数的 2,048 个集合，尺度 1、2、4、8 和两种停走规则，共 16,384 种；另对若干较大三步参数和尺度 3、13 检验 144 种。合计 16,528 种游戏，2,892,800 个局面比较全部吻合。这项有限参数实验补充了一般性的 Lean 证明。

复现命令
需要 Lean 4.19.0、Python 3.9 或以上，以及支持 Array.at 的 Node.js（本次版本见 run.txt）。在解压根目录运行。PowerShell 命令如下。
lean -t 0 -DwarningAsError=true -o OddPass.olean OddPass.lean
$env:LEAN_PATH = (Get-Location).Path
lean -t 0 -DwarningAsError=true Review.lean
python -I -B verify.py
node cycle-check.mjs
在 bash/zsh 中将上面的环境变量一行换成 export LEAN_PATH="$PWD"。实际运行输出在 run.txt。
