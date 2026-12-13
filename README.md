# Exact bounds for adaptive group testing with pairs

[**中文论文**](group-testing/output/pdf/pair-testing-zh.pdf) · [**English preprint**](group-testing/output/pdf/pair-testing-en.pdf) · [中文概览](group-testing/README.zh-CN.md) · [Proofs and reproduction](group-testing/README.md)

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
| Remaining gap | For exactly 25 defectives out of 37, the bounds give 67 or 68 tests. |

The [manuscripts and supporting files](group-testing/) include the prior-work comparison, the status of the Lean 4 proofs, and independent exhaustive checks. This research manuscript has not been peer reviewed.
