# Adaptive group testing with exactly two items per query

[**English PDF**](output/pdf/pair-testing-en.pdf) · [**中文版 PDF**](output/pdf/pair-testing-zh.pdf) · [中文概览](README.zh-CN.md) · [Prior results](literature.md) · [LaTeX](paper/) · [Lean](lean/PairTesting.lean)

The papers open with a comparison of previous results and the claims proved here. Section 6 distinguishes mathematical proofs, Lean proofs and finite checks. Both versions use the same theorem numbers.

## Results

Identify all defectives by adaptive noiseless OR tests on pairs of distinct items. No clean item is supplied. Every permitted input must be identified, and the cost is the maximum number of tests over these inputs.

* **Known consequence.** Write $F(n,d)=\lfloor(n+3d)/2\rfloor-1$. If singletons are permitted and exactly $1\le d<n$ items are defective, the optimum $\min\{n-1,F(n,d)\}$ follows from [Fischer, Klasner and Wegener, Theorems 1(ii) and 3](literature.md#the-1997-report-and-its-exact-consequence). We use their splitting step and disjoint-pair adversary.
* **Theorem 1.** With pairs alone and $1\le d<n/2$, the optimum is $F(n,d)$. In the domain of [Conjecture 4.4](https://arxiv.org/pdf/1407.3631#page=6), the conjecture holds exactly when $d=3$ or when $d=4$ and $n$ is even. The smallest counterexample is $(11,4)$, with optimum 10 and conjectured value 11. At $(10,4)$ the pair-only optimum is also 10, but singletons reduce it to 9.
* **Theorem 3.** Put $g=n-d\ge2$. Set $\varepsilon=0$ for exactly $d\ge1$ defectives or $\varepsilon=1$ for a count in $[a,d]$ with $0\le a<d$. Let $B(m,r)$ be the number of edges in $r$ disjoint cliques on $m$ vertices, as equal in size as possible. A general lower bound is

$$
L_\varepsilon=\max\left\{2d+B(d,g-1),\ F(n+\varepsilon,d)+B(d-1,g)\right\}.
$$

A block strategy attains this bound for $d\le2g$ and in further regimes described in Section 5. In the exact-count problem, the first gap between the displayed bound and our block upper bound occurs at $(37,25)$, where the optimum is 67 or 68. This gap does not rule out other strategies.

## Reproduction

Run the following from this directory. Lean uses the pinned 4.19.0 toolchain and the standard library. The experiments use Python 3.10 or later with no external packages.

```sh
(cd lean && lake build)
python3 experiments/verify.py --through 20
python3 experiments/verify_blocks.py --through 20 --minimax 7 --plans 256
```

| Claim or check | Where to look |
| --- | --- |
| Theorem 1, equality cases, smallest counterexample | [Lean statements and axiom reports](lean/PairTesting.lean), [decision tree model](lean/PairTesting/Model.lean) |
| Exact or interval counts with designated positive pairs | [Conditioned.lean](lean/PairTesting/Conditioned.lean), Appendix A |
| Both general lower bounds | [GraphLower.lean](lean/PairTesting/GraphLower.lean) with [edge counts](lean/PairTesting/Graph.lean) and [the critical query](lean/PairTesting/Reserve.lean) |
| Upper bound in the larger range | Sections 4–5, [block implementation](experiments/blocks.py), Lean checks of [resolving blocks](lean/PairTesting/Cliques.lean) and [crossing them](lean/PairTesting/Cross.lean) |
| Independent minimax search | [exhaustive.py](experiments/exhaustive.py) imports no theorem or construction. For $(11,4)$, depth 9 fails and depth 10 succeeds. |
| Complete input replays through $n=20$ | [Opening by pairs](experiments/verify.py) on 923,079 inputs and [blocks](experiments/verify_blocks.py) on 19,922,697 inputs across the two promises |

The block check also compares its integer minimization with an exhaustive scan through $n=100$. The full replay can take several minutes. For a quick check use `python3 experiments/verify_blocks.py --through 10 --minimax 5 --plans 40`.

## Building the PDFs

Run `make -C paper` with XeLaTeX, xeCJK, Latin Modern and the Noto CJK fonts installed. The [vector diagram](paper/blocks-13.pdf) is included. To regenerate it with ReportLab and DejaVu Serif, run `make -C paper figure` first. The [Chinese](paper/pair-testing-zh.tex) and [English](paper/pair-testing-en.tex) sources share [notation and layout](paper/style.tex) and [references](paper/refs.tex).
