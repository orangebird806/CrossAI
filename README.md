# CrossAI · AI 交叉研究 | Interdisciplinary Research Index

**[按学科浏览 · Browse by field](#fields)**　·　**[AI 检索 · Raw JSON](https://raw.githubusercontent.com/orangebird806/MathAndComputerScience/main/catalog.json)**　·　[GitHub 搜索示例 · group testing](https://github.com/search?q=repo%3Aorangebird806%2FMathAndComputerScience+%22group+testing%22&type=code)　·　[收录规范](CONTRIBUTING.md)

用 **Ctrl / ⌘ + F** 搜中英文术语、猜想编号或参数。每条记录都链接到证明或复核程序。
Search by problem, method or theorem, then follow the evidence links. For local search, use Python 3.10+ with no dependencies.

```sh
python3 search.py "Conjecture 4.4"
python3 search.py 群测 --field graph-theory --json
```

<!-- catalog -->

<a id="fields"></a>

## 学科索引 · Fields

| Field · 学科 | Results · 成果 |
| --- | --- |
| Algorithms and query complexity · 算法与查询复杂度 | [gt-sparse](#gt-sparse) · [gt-three-quarters](#gt-three-quarters) · [gt-two-thirds](#gt-two-thirds) · [gt-threshold](#gt-threshold) · [gt-cliques](#gt-cliques) · [gt-approximation](#gt-approximation) · [gt-positive-pairs](#gt-positive-pairs) |
| Combinatorics · 组合数学 | [gt-sparse](#gt-sparse) · [gt-approximation](#gt-approximation) · [gt-positive-pairs](#gt-positive-pairs) |
| Extremal graph theory · 极值图论 | [gt-three-quarters](#gt-three-quarters) · [gt-two-thirds](#gt-two-thirds) · [gt-cliques](#gt-cliques) |
| Approximation algorithms · 近似算法 | [gt-approximation](#gt-approximation) |
| Formal verification · 形式化证明 | [gt-sparse](#gt-sparse) · [gt-two-thirds](#gt-two-thirds) · [gt-threshold](#gt-threshold) · [gt-positive-pairs](#gt-positive-pairs) |

<a id="group-testing"></a>

## Exact Costs for Adaptive Group Testing with Pairs and a Counterexample to Conjecture 4.4

**双件自适应群测的最优检测次数与猜想 4.4 的反例**

[English PDF](group-testing/output/pdf/pair-testing-en.pdf) · [中文论文](group-testing/output/pdf/pair-testing-zh.pdf) · [Proofs and reproduction](group-testing/README.md) · [中文概览与复核](group-testing/README.zh-CN.md) · [Prior work](group-testing/literature.md)

Working manuscript v3 · 未经同行评审

Each adaptive noiseless OR test uses exactly two distinct items. No known clean item is supplied. Minimize the worst-case number of tests needed to identify every defective among n items. The count is exactly d or lies in [a,d] with 0 ≤ a < d. Write g = n − d.

每次恰测两件不同的物品，只报告是否至少有一件次品。起初没有已知合格品。要找全 n 件中的次品，使最坏检测次数最少。次品数恰为 d 或在区间 [a,d] 内，0 ≤ a < d，记 g = n − d。

combinatorial group testing · adaptive group testing · pair testing · constant pool size · pool size 2 · decision trees · 组合群测 · 自适应群组检测 · 双件检测 · 决策树

<a id="gt-sparse"></a>

### Adaptive pair testing below half density and the smallest counterexample to Cariolaro–Shen–Zhang Conjecture 4.4

**次品不足半数时的双件群测精确公式与猜想 4.4 的最小反例**

For exactly 1 ≤ d < n/2 defectives, the optimum is floor((n + 3d)/2) − 1. At (n,d) = (11,4), 10 tests suffice and 9 fail. The conjecture predicts 11.

恰有 1 ≤ d < n/2 件次品时，最优值为 ⌊(n + 3d)/2⌋ − 1。11 件中有 4 件次品，最少需要 10 次，原猜想预测 11 次。

[Theorem 1 · Lean 4](group-testing/lean/PairTesting.lean) · [Independent search](group-testing/experiments/exhaustive.py)

arXiv:1407.3631 · M^[2](d,n) · minimax search · singleton tests · 极小极大搜索 · 单件检测

<a id="gt-three-quarters"></a>

### Exact adaptive pair-testing costs through 75% defective density for exact and interval counts

**双件自适应群测在次品比例不超过四分之三时的精确解与区间计数**

For 1 ≤ d ≤ 3n/4 and g ≥ 2, the block strategy is optimal. Exactly 25 defectives among 37 require 68 tests. Any interval [a,23] among 34 requires 63. The graph proof is on paper. Lean checks the parameter cases and budgets.

当 1 ≤ d ≤ 3n/4 且 g ≥ 2 时，分块算法最优。37 件中恰有 25 件次品需 68 次，34 件中次品数在 [a,23] 内需 63 次。图论证明见正文，Lean 核对参数分类和预算。

[Theorem 11 and Corollary 12 · paper](group-testing/paper/equality-en.tex) · [第 7 节](group-testing/paper/equality-zh.tex) · [Arithmetic only](group-testing/lean/PairTesting/Strip.lean) · [Finite checks](group-testing/experiments/verify_equality.py)

simultaneous equality · 3n/4 · upper limit · graph adversary · 图论下界 · 同时取等

<a id="gt-two-thirds"></a>

### Two graph lower bounds and a Lean proof of optimal pair testing through two-thirds density

**双件群测的两个图论下界与次品比例不超过三分之二时的 Lean 证明**

For d ≥ 1 and g ≥ 2, the larger of two graph lower bounds applies to both count promises. A block construction attains it for d ≤ 2n/3.

当 d ≥ 1 且 g ≥ 2 时，两种计数条件下均可取两个图论下界的较大值。若 d ≤ 2n/3，分块构造达到该下界。

[Theorem 3 · Lean 4](group-testing/lean/PairTesting/Exact.lean) · [Graph bounds](group-testing/lean/PairTesting/GraphLower.lean) · [Block algorithm](group-testing/experiments/blocks.py)

Turán theorem · independent set · block strategy · 2n/3 · 图兰定理 · 独立集 · 分块算法

<a id="gt-threshold"></a>

### Two integer comparisons decide equality of graph and block bounds in adaptive pair testing

**用两次整数比较判定双件群测的图论下界与分块上界是否相等**

For g ≥ 3 and d > 2g, two threshold comparisons decide whether the optimized block cost meets the original graph lower bound under either count promise.

当 g ≥ 3 且 d > 2g 时，两种计数条件下都可用两个阈值判断最优分块代价是否达到定理 3 的下界。

[Theorem 6 · Lean 4](group-testing/lean/PairTesting/Threshold.lean) · [Independent checks](group-testing/experiments/verify_extensions.py)

discrete convexity · threshold criterion · 离散凸性 · 阈值判据

<a id="gt-cliques"></a>

### Optimal block strategies for pair-testing decision trees with a critical clique partition

**阳性图在临界时刻可分成团时，双件群测分块策略最优**

For g ≥ 3, follow positive answers until the graph first has independence number g. Among trees where this graph partitions into g cliques, the block cost is optimal even with early cross tests.

当 g ≥ 3 时，沿全阳性路径考察独立数首次降到 g 的检测图。在该图能分为 g 个团的决策树中，即使允许提前跨团检测，分块代价仍然最优。

[Theorem 8 · paper §5.2](group-testing/paper/extensions-en.tex) · [第 5.2 节](group-testing/paper/extensions-zh.tex)

clique cover · independence number · positive graph · 团覆盖 · 独立数

<a id="gt-approximation"></a>

### Uniform approximation ratio of the adaptive pair-testing block algorithm

**自适应双件群测分块算法的一致近似比与上下界缺口**

For both count promises with d ≥ 1 and g ≥ 3, the ratio to the pair-only optimum is 1 + O(n^(-2/3)) uniformly in d. For fixed n the original bounds differ at only O(n^(2/3)) values of d.

两种计数条件下，当 d ≥ 1 且 g ≥ 3 时，分块代价与最优值之比一致为 1 + O(n^(-2/3))。固定 n，原上下界仅在 O(n^(2/3)) 个 d 值上有缺口。

[Theorem 10 · paper §6](group-testing/paper/extensions-en.tex) · [第 6 节](group-testing/paper/extensions-zh.tex) · [Gap plot](group-testing/paper/gap-profile.pdf)

asymptotic analysis · gap profile · n^(-2/3) · 渐近分析 · 近似算法

<a id="gt-positive-pairs"></a>

### Exact remaining query complexity in group testing with known disjoint positive pairs

**已知若干互不相交的阳性对时，群测还需要多少次检测**

Given p disjoint positive pairs for free and exactly 1 ≤ d < n/2 defectives, the remaining pair-only cost is d if p = d and floor((n + 3d)/2) − 1 − p otherwise. For an interval count replace n by n + 1 in the formula.

已知 p 个互不相交的阳性对，且恰有 1 ≤ d < n/2 件次品。仅允许双件检测时，若 p = d 则还需 d 次，否则还需 ⌊(n + 3d)/2⌋ − 1 − p 次。区间计数时公式中的 n 换成 n + 1。

[Proposition 16 · Lean 4](group-testing/lean/PairTesting/Conditioned.lean) · [Appendix A](group-testing/paper/pair-testing-en.tex)

matching adversary · conditional search · singleton access · 匹配对手 · 条件搜索
