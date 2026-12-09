# Can 23 elements be sorted in 75 comparisons?

**Research note on minimum-comparison sorting.** For 23 distinct keys, the decision-tree counting bound is 75 comparisons. Ford–Johnson merge-insertion sort guarantees 76. Whether an adaptive comparison sort can always save the last comparison remains open. [Sorting numbers, OEIS A036604](https://oeis.org/A036604) · [Stober and Weiß on comparison-sorting lower bounds](https://arxiv.org/abs/2206.05597)

[**Read the research note, proofs, and reproduction instructions →**](sorting-23/README.md)

One natural strategy misses the target by just **0.37% of the decision-tree capacity**. Compare 11 disjoint pairs, set each smaller key aside, and sort the 11 larger keys together with the unpaired key. A short counting argument proves that every strategy with this opening can require at least 76 comparisons, even with an optimal finish.

| Finding | Evidence |
| --- | --- |
| Choosing one representative per pair and sorting the representatives with the singletons first fails for every tested pair count from 2 through 11 and every choice of larger or smaller representatives. | [Proof and exhaustive classification](sorting-23/README.md#sorting-representatives-first) |
| After pairing 11 times and sorting ten designated larger keys, some input needs at least three comparisons involving smaller keys before the representative order is known, if the whole sort is to finish in 75. | [Two early comparisons](sorting-23/README.md#two-early-comparisons) |
| Any 75-comparison algorithm must have touched at least 22 keys by comparison 61 on more than one quarter of all inputs. | [Finite search and counting argument](sorting-23/README.md#when-must-the-22nd-key-be-touched) |
| A partially sorted 23-key instance takes exactly 13 more comparisons. A single tree handles all 4,554 possible inputs. | [Construction](sorting-23/README.md#a-local-optimum-of-13-comparisons) · [Lean 4 certificate](sorting-23/lean/Sorting23/LocalTree.lean) |

The repository includes the C++ and Python verification programs and a pinned Lean project. [Reproduce the results](sorting-23/README.md#reproduction)
