# 双件自适应群测的最优检测次数与猜想 4.4 的反例

[**中文论文**](output/pdf/pair-testing-zh.pdf) · [**英文论文**](output/pdf/pair-testing-en.pdf) · [前人结果逐条对照](literature.md) · [论文源码](paper/) · [Lean 证明](lean/PairTesting.lean)

**CrossAI 研究手稿 v3**　研究与验证使用了 AI 辅助工具。结果尚未经过人工复核，手稿未经同行评审。自动检查的范围见第 8 节。

手稿第一页对照前人结果和本文结论。第 8 节说明哪些结论已经过机器验证，附录 B 解释为什么其他模型的定理不能直接解决本题。

## 已有结果与本文结论

有 $n$ 件物品。每次必须选择两件不同的物品，检测结果只说明其中是否至少有一件次品。初始没有已知合格品。允许根据之前的回答选取下一对，要求在所有可能的输入上准确找全次品。

| 结论 | 已有结果和本稿的关系 |
| --- | --- |
| 允许单测 | 记 $F(n,d)=\lfloor(n+3d)/2\rfloor-1$。恰有 $1\le d<n$ 件次品时，最优值 $\min\{n-1,F(n,d)\}$ 可从 [Fischer、Klasner 和 Wegener 的定理 1(ii) 和 3](literature.md#the-1997-report-and-its-exact-consequence) 推出。本文也沿用了他们的阳性对拆分和对手策略。 |
| 每次恰测两件 | 定理 1 证明 $1\le d<n/2$ 时的最优值为 $F(n,d)$。在 [2014 年猜想 4.4](https://arxiv.org/pdf/1407.3631#page=6) 的范围内，仅当 $d=3$ 或 $d=4$ 且 $n$ 是偶数时，原猜想成立。 |
| 次品较多，或只知道数量区间 | 定理 3 给出两个一般下界。至少有两件合格品且 $d\le2n/3$ 时，本文的分块算法达到下界。第 5 节列出其他可以确定最优值的情形。 |

**最小反例是 11 件中有 4 件次品。** 原猜想预测 11 次，实际最优值为 10 次。若换成 10 件中有 4 件次品，恰测两件仍需 10 次，允许单测却只需 9 次。这种差距说明为何还需要一个适用于严格双件测试的下界。

设 $g=n-d\ge2$。恰有 $d$ 件次品时取 $\varepsilon=0$，次品数在 $[a,d]$ 内且 $0\le a<d$ 时取 $\varepsilon=1$。将 $m$ 个顶点尽量均匀地分成 $r$ 个团，边数记作 $B(m,r)$。定理 3 的下界为

$$
L_\varepsilon=\max\left\{2d+B(d,g-1),\ F(n+\varepsilon,d)+B(d-1,g)\right\}.
$$

## 第三版新增结果

**37 件中恰有 25 件次品，最优值是 68 次。34 件中次品数在任意给定的 $[a,23]$ 内，$0\le a<23$，最优值是 63 次。**

定理 11 证明，两个图论下界数值相等且严格小于分块上界时，任意策略至少需要多一次检测。推论 12 将精确值推广至 $d\le3g$，即次品比例不超过四分之三。令 $h=\lfloor(g+\varepsilon)/2\rfloor$。在这个范围内，最优值是 $L_\varepsilon$，仅在以下两种情形加一。

- $2g<d\le3g-3$ 且 $h=6$。
- $d=3g$ 且 $h=9$。

[第 7 节的图论证明](paper/equality-zh.tex)尚未形式化。[Lean](lean/PairTesting/Strip.lean) 核对了推论的参数分类和分块预算。[独立程序](experiments/verify_equality.py)核对了 152 种连边方式和 127,392 次计数变化。调用 [blocks.bounds](experiments/blocks.py) 可获得更新后的上下界。首个仍未确定的参数是恰知总数的 $(73,55)$ 或区间计数的 $(69,52)$，分别还差一次检测。

[第二版中文稿固定链接](https://github.com/orangebird806/CrossAI/blob/fcf02a71b4ceff41fd186940729e2179157e2298ba0e6c9b0bafa2903679f28f/group-testing/output/pdf/pair-testing-zh.pdf)

## 第二版新增结果

- [定理 3](lean/PairTesting/Exact.lean)的严格双件测试精确公式和[任意分割的上界构造](lean/PairTesting/Partition.lean)都已通过 Lean 验证。
- [定理 6](lean/PairTesting/Threshold.lean)用两次整数比较判断分块上界是否达到图论下界。[推论 7](lean/PairTesting/Consequences.lean)给出两个简单充分条件。[两种计数条件下的最小缺口](lean/PairTesting/Examples.lean)已在 Lean 中确认，区间计数的第一处是 34 件、次品至多 23 件，界为 62 和 63。
- 定理 8 证明，若始终回答阳性时，独立数第一次降到 $g$ 的检测图能分成 $g$ 个团，即使允许提前跨块查询、任意选择后续检测，最坏代价仍不能低于优化后的分块上界。
- 定理 10 确定上下界缺口的渐近形状。固定 $n$，两条界仅留下 $O(n^{2/3})$ 个尚不能确定最优值的次品数。分块代价与真实最优值的比值一致为 $1+O(n^{-2/3})$。定理 8 和定理 10 在正文给出数学证明，未作 Lean 验证。

[第一版中文稿固定链接](https://github.com/orangebird806/CrossAI/blob/502248bbb1314453feeecf582ca2ac74c22def90358abe9449b3b5a1b769bfe9/group-testing/output/pdf/pair-testing-zh.pdf)

## 复核

在本目录运行以下命令。Lean 工程固定为 4.19.0，Python 程序只需要 3.10 及以上版本的标准库。

```sh
(cd lean && lake build)
python3 experiments/verify.py --through 20
python3 experiments/verify_blocks.py --through 20 --minimax 7 --plans 256
python3 experiments/verify_extensions.py --through 10 --samples 5000
python3 experiments/verify_equality.py --through 100
```

- [Lean 入口](lean/PairTesting.lean)列出猜想全域、最小反例及已知阳性对的定理和公理依赖。[图论下界](lean/PairTesting/GraphLower.lean)覆盖所有 $g\ge2$。分块上界见正文第 4、5 节。
- [独立搜索](experiments/exhaustive.py)不调用论文公式。它对 $(11,4)$ 排除了深度 9，并找到深度 10 的策略。
- [开局算法](experiments/pairs.py)回放了 923,079 个输入。[分块算法](experiments/blocks.py)在两种计数条件下总计回放了 19,922,697 个输入。[补充复核](experiments/verify_extensions.py)独立搜索了引理 9 的 256 个小规模问题，并用 10,000 个算例核对判据。完整复核需要几分钟。
- 运行 `make -C paper` 可重建两份 PDF。需要 XeLaTeX、xeCJK、Latin Modern 和 Noto CJK 字体。矢量插图随源码提供。
