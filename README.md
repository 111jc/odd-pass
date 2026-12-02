# 带一次停走的减法博弈中的回文前缀

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741919`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741919) · [GitHub Release](https://github.com/111jc/odd-pass/releases/tag/v1.0.0)

[英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

得到奇数取数集合的回文判据。按任何正堆均可停走的规则，两族猜想最小反例分别发生在 6 和 10 枚。

## 复核结果与发表范围

直接递推和独立的 Node.js 程序都复现了两处反例。后者比较了 16,528 种游戏中的 2,892,800 个局面。

阅读稿已在摘要明列正堆停走约定。缩放后，“任意正堆可停走”与“能取子时才可停走”会给出不同的起点。 [Larsson、Manabe 与 Miyadera 的原猜想](https://arxiv.org/pdf/2605.14321v1#page=22)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[主证明](source/OddPass.lean) · [补充边界检查](evidence/Review.lean) · [逐局面交叉核验](evidence/cycle-check.mjs) · [校订稿源](paper/en.tex)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0-r1。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Python 3.10+、Node.js 18+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py odd-pass
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
