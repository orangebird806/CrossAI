# Does a more general result already give the formula?

**Scope of this check, 13 December 2026.** In their 1997 report, Fischer, Klasner and Wegener already gave the upper bound and the key cutoff theorem for tests of size *at most* two. The exact answer in that model follows by a short reduction below. They also introduced the matching adversary used here. Their results alone do not determine the cost of starting without a singleton when the two models differ. This search is not a claim of priority. The report is the source for the theorem numbers below.

## What would imply the result?

Let $P$ denote the pair-only optimum, $S$ the optimum allowing singletons as well as pairs, and $U$ the unrestricted optimum. Hold the input promise fixed at exactly $d$ defectives out of $n$ and require zero-error recovery in the worst case. The query families are nested, so

$$
U\le S\le P.
$$

A lower bound on $U$ transfers to both restricted models. An upper bound on $U$ transfers only if the actual construction can be implemented with the permitted tests at the claimed cost. At $(n,d)=(11,4)$, an unrestricted lower bound of 10 would indeed transfer. At $(10,4)$, $U\le S=9$ whereas $P=10$. Even complete knowledge of the unrestricted optimum cannot provide the stronger lower bound there by inclusion alone.

A theorem allowing **at most** $d$ defectives covers more inputs. For a fixed test family its upper bounds also hold for **exactly** $d$ defectives. The lower-bound inference runs in the opposite direction. An adaptive algorithm can always run a precomputed nonadaptive design, but a lower bound proved only for nonadaptive designs need not hold for an adaptive algorithm.

## The 1997 report and its exact consequence

Paul Fischer, Norbert Klasner and Ingo Wegener, *On the Cut-off Point for Combinatorial Group Testing*, Dortmund Forschungsbericht 649 (1997), [author's publication list](https://www.ruhr-uni-bochum.de/lmi/klasner/Publications/), [full technical report, compressed PostScript](https://www.ruhr-uni-bochum.de/lmi/klasner/Publications/CutPoint/TR-649.ps.gz). The [journal article](https://doi.org/10.1016/S0166-218X%2898%2900119-X) appeared in Discrete Applied Mathematics 91 (1999), 83–92. We checked the author-hosted report directly. The journal text may have different numbering.

- Theorem 1(ii), report p. 4, gives $2d+\lfloor(n-d)/2\rfloor-1=F(n,d)$ as an upper bound. Algorithm 1 reads one member of a positive pair individually and returns an unclassified partner. The last two or three items are handled separately. These operations use tests of size at most two.
- Theorem 3, report pp. 6–9, gives $S=n-1$ for $n/3\le d<n$. The adversary keeps free items, fixed labels and disjoint positive pairs. The first touched member of such a pair can be made defective while releasing its partner. The present proof reuses this device with different rules for answering on free items and an explicit score that also accounts for the lack of a clean helper.
- Theorem 4, report p. 9, considers tests of size at most $l$. Its sufficient threshold $d/n\ge(l-1)/(2l-1)$ recovers Theorem 3 for $l=2$. This threshold in a more permissive model does not provide the extra cost of exact-size tests.

**Reduction for the rest of the at-most-two range.** Suppose $n>3d$ and set $q=\lceil(n-3d)/2\rceil$. Answer the first $q$ tests negatively. At least $m=n-2q\in\{3d-1,3d\}$ items are untouched. Restrict all $d$ defectives to any $m$ of them. This is feasible throughout, and a correct tree cannot have stopped earlier. Tests touching items outside that set are either constant or singleton reads. Theorem 3 gives at least $m-1$ more queries. Therefore

$$
S\ge q+m-1=n-q-1=F(n,d).
$$

Together with Theorem 1(ii) and the option of reading $n-1$ labels this proves $S=\min\{n-1,F(n,d)\}$ throughout $1\le d<n$. We treat this formula as a consequence of prior work.

**What carries over to pairs alone?** When $n\ge3d-1$ we have $F(n,d)\le n-1$, so the old results imply the pair-only lower bound there. When $2d<n\le3d-2$, they give only $n-1$, strictly below $F$. The distinction already appears at $(10,4)$. The pair-only opening, the stronger locked-state lower bound in that strip, the exact residual costs, and the extension to unknown counts are separately justified here. We have not found an earlier statement of the full pair-only formula.

## Other relevant results

1. **The question itself.** David Cariolaro, Zhaiming Shen and Yi Zhang, [*Group Testing with Pools of Fixed Size*](https://arxiv.org/pdf/1407.3631#page=5), 2014, §4. Theorem 4.3 is the upper bound $\lceil n/2\rceil+2d-3$. [Conjecture 4.4](https://arxiv.org/pdf/1407.3631#page=6) asserts equality for $3\le d\le\lfloor n/2\rfloor-1$. Their pooling restriction is exact. Theorem 4.2 already determines the two-defective case. Propositions 2.6 and 2.7 give the boundary cases of one and two clean items for pair queries.
2. **The same numerical upper bound in a different model.** Ming-Guang Leu, [*A note on the Hu–Hwang–Wang conjecture for group testing*](https://doi.org/10.1017/S1446181108000175), ANZIAM J. 49 (2008), 561–571, [pp. 563, 567–568 of the paper](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/1A57EDF93A3B819AA210B0AD7D1C8CB5/S1446181108000175a.pdf/note_on_the_huhwangwang_conjecture_for_group_testing.pdf#page=7). Proposition 3.8 for $n\ge3d+1$ gives
   $$
   U\le 3d-1+\left\lceil\frac{n-3d-1}{2}\right\rceil
     =\left\lfloor\frac{n+3d}{2}\right\rfloor-1=F(n,d).
   $$
   Lemma 2.8 treats one known contaminated pair, giving residual cost $1+U(d-1,n-1)$ in the paper's argument order. Its proof tests one endpoint individually. The proof of Proposition 3.8 also uses unrestricted base cases. A valid pair-only opening and an adversary against arbitrary pair queries are still needed. The counterexample $(11,4)$ has $11<3\cdot4+1$.
3. **The splitting step.** Matthew Aldridge, [*Rates of Adaptive Group Testing in the Linear Regime*](https://arxiv.org/pdf/1901.09687#page=3), Algorithms 4–5 and §IV. Block size two gives the familiar rule of returning an undecided partner to the population. The rate calculation has leading test count $(n-d)/2+2d$ and omits bounded end effects. It admits individual tests. Aldridge explicitly traces the two-item step to Fischer, Klasner and Wegener.
4. **Adaptive search with two bounds.** Fabrício S. Benevides, Dániel Gerbner, Cory T. Palmer and Dominik K. Vu, [*Identifying defective sets using queries of small size*](https://real.mtak.hu/70991/1/d_separable_final_v5_u.pdf#page=11), §4.2, Theorem 17. This section allows queries of size at most $k$ and a defective set of size at most $d$. The displayed upper bound at $k=2$ is $\lceil n/2\rceil-2+2d$. The displayed lower bound uses $\binom{k+1}{d}$, which gives no finite logarithmic term for $d>3$ at $k=2$. The exact interval theorem in this note gives $\min\{n,F(n+1,d)\}$ for their at-most-two model. For example at $(11,4)$ our value in that model is 11, versus their displayed upper bound 12. The same 11 items with **exactly** four defectives need only 10 tests.
5. **The unrestricted cutoff.** [Hu, Hwang and Wang (1981)](https://doi.org/10.1137/0602011) and [Riccio and Colbourn (2000)](https://doi.org/10.11650/twjm/1500407300) study the individual-testing threshold when any subset can be tested. The latter yields $U=n-1$ in part of the dense range. Consequently some cases of the singleton-and-pair result follow immediately there. Aldridge, Johnson and Scarlett's [survey, v4, Open Problem 8](https://arxiv.org/pdf/1902.06002v4#page=158) still lists the full unrestricted conjecture. The matching adversary here need only handle singletons and pairs. It does not prove the cutoff for larger tests.

## Other formulations checked

- **Pair testing.** David Eppstein, Michael T. Goodrich and Daniel S. Hirschberg, [*Combinatorial Pair Testing*](https://arxiv.org/abs/1305.0110), study essentially the same pair predicate after relabeling, with performance measured in parallel testing rounds up to constant factors. A round can contain many tests.
- **Nested procedures.** Yaakov Malinovsky and Viktor Skorniakov, [*The Optimality of a Nested Generalized Pairwise Group Testing Procedure*](https://arxiv.org/abs/2506.15797), assume independent defect indicators with known probabilities and optimize expected cost in a restricted class.
- **A hidden clique.** A negative test means the probed edge belongs to the clique on the clean vertices, with all other vertices isolated. This is a useful exact reformulation. In [*Finding a planted clique by adaptive probing*](https://arxiv.org/abs/1903.12050) the surrounding graph is random. Those probabilistic guarantees do not certify a finite worst-case optimum in the empty-background model.
- **Different responses.** A quantitative test reports a count. A Boolean pair with two defectives gives the same positive answer as a pair with one defective. This prevents transferring an upper bound that relies on the richer answers.

Searches included the conjecture number and authors, unrestricted cutoff results, small or bounded queries, tests of fixed cardinality, pair testing, hidden-clique edge probes, learning a monotone disjunction by restricted queries, and Chinese equivalents of combinatorial group testing. Bibliographic and citation searches included OpenAlex records for the [2014 preprint](https://openalex.org/W2270299450) and the [1999 article](https://openalex.org/W2088027806). Coverage of older papers, theses, new preprints, and works indexed under other terminology is incomplete.

## Graph structure used in version 3

The recursive decomposition into monochromatic cuts in Section 7 uses Hoffman, Horn, Johnson and Owens, [Theorem 2 and the standard construction](https://cs.du.edu/~paulhorn/pap/rcf-jl.pdf#page=5). Bérczi and Schwarcz give the more general binary matroid statement in [Corollary 3](https://arxiv.org/pdf/2012.05037#page=3). The paper supplies a short proof for this application. The new argument combines two extremal completions at the critical test, then accounts for tests between components. The coloring results alone give no group-testing depth bound.

[Back to the proof](README.md)
