# Exact bounds for adaptive group testing with pairs

[**中文论文**](group-testing/output/pdf/pair-testing-zh.pdf) · [**English manuscript**](group-testing/output/pdf/pair-testing-en.pdf) · [中文概览](group-testing/README.zh-CN.md) · [Proofs and reproduction](group-testing/README.md)

Among eleven items, exactly four are defective. Each test of two **distinct** items reports whether at least one is defective. **Ten tests are necessary and sufficient.** This is the smallest counterexample to [Conjecture 4.4 of Cariolaro, Shen and Zhang](https://arxiv.org/pdf/1407.3631#page=6), which predicts eleven. Their upper bound still holds.

For every $1\le d<n/2$, the exact minimum worst-case cost is

$$
M^{[2]}(d,n)=\left\lfloor\frac{n+3d}{2}\right\rfloor-1.
$$

| Scope | Result |
| --- | --- |
| Prior work | [Fischer, Klasner and Wegener](group-testing/literature.md#the-1997-report-and-its-exact-consequence) imply the exact formula when singleton queries are allowed. |
| Theorem 1 | We determine the optimum with pairs alone and classify equality in the conjecture. At $(10,4)$ the restriction costs one extra test. |
| Theorem 3 | With at least two clean items, two graph bounds and a block algorithm give the exact answer through $d\le 2n/3$, including an interval of possible counts. |
| Theorems 6 and 8 | Two integer comparisons decide when the bounds coincide. If the graph of positive answers at the first drop to independence number $g=n-d$ partitions into $g$ cliques, the block upper bound is optimal within this class of trees. |
| Theorem 10 | The ratio of the block cost to the unrestricted adaptive pair-only optimum is $1+O(n^{-2/3})$ uniformly in $d$. |
| Theorem 11 and Corollary 12 | The exact answer now extends through $d\le 3n/4$ with $g\ge2$. Exactly 25 defectives among 37 require **68** tests. An upper limit of 23 among 34 requires **63**. |
| Remaining gap | The first unresolved exact count in these bounds is $(73,55)$, with 173 or 174 tests. |

**Working manuscript v3.** The [manuscripts and supporting files](group-testing/) include the prior-work comparison, the status of the Lean 4 proofs, and independent exhaustive checks. The new graph argument in Section 7 is a mathematical proof. Lean checks the parameter reduction and block budgets there. This research manuscript has not been peer reviewed.
