# Sorting 23 elements in 75 comparisons

## The problem

Let $S(n)$ be the fewest pair comparisons that suffice to sort $n$ distinct labeled keys in the worst case. Each comparison may depend on every previous answer. A binary decision tree must distinguish $23!$ orders, so $S(23)\geq\lceil\log_2(23!)\rceil=75$. Ford–Johnson merge-insertion sort gives $S(23)\leq76$. One way to see the upper bound is to sort 22 keys in 71 comparisons and insert the last key into one of 23 slots using at most five more. The unrestricted value remains open. [Stober and Weiß, *Lower Bounds for Sorting 16, 17, and 18 Elements*](https://arxiv.org/abs/2206.05597) · [OEIS A036604](https://oeis.org/A036604)

These partial results concern which comparisons can be postponed and when inserting several keys jointly can save a comparison. The hand argument below gives the smallest example of the counting method used in the computational results.

## Sorting representatives first

**Proposition.** Compare $k$ disjoint pairs, then select one key from each pair. Call those keys and the $23-2k$ unpaired keys the *representatives*. Use only comparisons among representatives until their order is determined, then allow arbitrary comparisons. For every $2\leq k\leq11$, the worst-case cost of such a strategy is at least 76.

The choice of representatives can depend on the initial pair outcomes. Once those outcomes and choices are fixed, the direction of each pair is known. Reversing the total order exchanges the roles of the larger and smaller partners. This leaves 40 cases across the ten possible values of $k$.

### A hand proof for 11 larger representatives

Suppose all 11 pairs contribute their larger key. Let $s$ be the rank of the unpaired key among the 12 sorted representatives. Write $d_1<\cdots<d_{11}$ for the other ranks. To count the remaining orders, insert the smaller partners in increasing order of their representatives. At insertion $j$, all $j-1$ previously inserted keys precede its representative, so the new key has exactly $d_j+j-1$ possible slots. Removing the partners in reverse recovers each sequence of choices. The number of completions is therefore

$$
e_s=\prod_{j=1}^{11}(d_j+j-1).
$$

| Singleton rank $s$ | 1 | 2 | 3–7 | 8–12 |
| --- | ---: | ---: | ---: | ---: |
| Tail depth required by counting, $h_s=\lceil\log_2 e_s\rceil$ | 37 | 36 | 35 | 34 |

Fix the answers to the first 11 comparisons. A tree of total height 75 now has height at most 64. Complete it to that height by padding its leaves. Each labeled representative order reaches a distinct node at the end of the representative phase. Its subtree must have room for at least $2^{h_s}$ padded leaves because it must distinguish $e_s$ completions and its capacity is a power of two. Those subtrees are disjoint. Each singleton rank occurs for $11!$ labeled representative orders, so the capacity required is

$$
11!\bigl(2^{37}+2^{36}+5\cdot2^{35}+5\cdot2^{34}\bigr)
=27\cdot11!\cdot2^{34}>2^{64}.
$$

The last comparison of integers is $1{,}077{,}753{,}600>1{,}073{,}741{,}824$ after division by $2^{34}$. The excess is about 0.37%. Lean verifies the rounding table and the binary-tree capacity inequality under the stated rank multiplicities. [SpineCapacity.lean](lean/Sorting23/SpineCapacity.lean)

### The mixed choices

Let $d$ representatives have their partner below them, $u$ have their partner above them, and let $l=23-2k$. Each sequence of representative types in sorted order occurs for $d!u!l!$ labeled orders. For each type sequence, compute the completion count $e$ and reserve the smallest power of two at least $e$. If a search also rules out sorting the tail at depth $\lceil\log_2 e\rceil$, double its reserve. Summing the reserves with the labeled multiplicity exceeds $2^{75-k}$ in every case.

The first implementation uses inclusion–exclusion for mixed directions. It tests the first three tail comparisons, or five in two of the 11-pair cases. The verifier computes completion counts by a different method. Assign independent uniform priorities on $[0,1]$ and integrate over sorted representative priorities $x_1<\cdots<x_{23-k}$. A partner contributes $x_i$ if it must fall below representative $i$, and $1-x_i$ if it must fall above. Multiplication by $23!$ gives the exact count. Coefficients in the basis $x^j/j!$ keep the integrations integral. The verifier also examines every candidate comparison for each supplied depth obstruction, using the number of consumed representatives and the set of consumed partners to enumerate valid prefixes. In total it checks 3,193,039 type sequences and 19,361 depth obstructions. [Search](experiments/mixed.cpp) · [Independent verifier](experiments/recheck.cpp)

## Two early comparisons

Begin with 11 disjoint pair comparisons. Sort ten designated larger keys using comparisons only among those ten. At least one history now costs $11+\lceil\log_2(10!)\rceil=33$ comparisons. On that history the 11th larger key and the singleton fit into the ordered ten in $11\cdot12=132$ ways.

**Proposition.** Any 75-comparison strategy with this opening must, on some path, make at least three additional comparisons involving smaller partners before all 12 representatives are ordered. Either operand can be a smaller partner. All comparisons are allowed once the representative order is known.

The search allows the two early comparisons to be chosen adaptively. It grants each final case the most favorable tail depth permitted by its number of completions. For each candidate comparison it checks both answers for feasibility within the remaining depth. A second scheduler makes a further concession after the second early comparison: any binary questions distinguishing representative orders are then allowed. Even that version fails at the remaining budget of 42. A separate order-ideal calculation rechecks all 2,265,252 joint outcome counts used by the search. [Scheduler](experiments/double_probe.py) · [Second scheduler](experiments/relaxed_recheck.py) · [Joint-count verifier](experiments/recheck_joint.cpp)

## When must the 22nd key be touched?

A key is *touched* once it has participated in a comparison. Suppose a partial order $P$ on 21 keys is accompanied by two completely untouched keys. Exhaustive search gives a maximum of **20 linear extensions of $P$** if the combined instance can be sorted in 14 more comparisons. The search also finds an instance attaining 20.

Start with a chain on the 21 old keys and remove one cover relation at a time. Every partial order can be reached from one of its linear extensions this way, and every linear extension is a relabeling of the starting chain. If an order can be finished within budget, every refinement can also be finished within budget. This permits pruning as soon as a state fails. The residual solver tries all informative comparisons and requires both outcomes to fit. An element comparable to every other has fixed position and can be discarded. Incomparability components have fixed relative order, so their independent sorting depths add. [Census](experiments/census.cpp) · [Residual solver](experiments/residual_solver.cpp)

Cut a putative 75-comparison tree at depth 61, padding early leaves as needed. A node with two untouched keys contains at most $A=20\cdot22\cdot23=10{,}120$ inputs. Any node contains at most $B=2^{14}=16{,}384$. If $L$ out of $T=23!$ inputs still have two untouched keys, the node count gives

$$
\frac{L}{A}+\frac{T-L}{B}\leq 2^{61}.
$$

Thus by comparison 61 at least $7{,}772{,}003{,}105{,}368{,}064/30{,}520{,}788{,}360{,}937{,}875$ of all inputs have touched at least 22 keys, approximately **25.4646%**. This necessary condition applies to every adaptive strategy of height 75. Lean checks the more-than-one-quarter conclusion given the node capacities. The finite census supplies the capacity 10,120. [TouchFraction.lean](lean/Sorting23/TouchFraction.lean)

## A local optimum of 13 comparisons

Twenty keys are already ordered. A 21st key lies strictly between the sixth and fifteenth keys of that chain, giving nine possible slots. Two further keys are completely free. There are $9\cdot22\cdot23=4{,}554$ possible labeled orders, more than the $4{,}096$ leaves of a depth-12 binary tree.

One comparison tree distinguishes all 4,554 orders in at most 13 comparisons. Its first comparison is between the key restricted to nine slots and one of the free keys. There are 408 inputs finishing at depth 11, 2,414 at depth 12, and 1,732 at depth 13. The Lean certificate builds the input order from its three insertion positions, evaluates each comparison from the positions of the two labels in the input order, and checks that every input recovers its own identifier. It also checks the tree height. The exact local optimum is therefore 13. [Tree generator](experiments/local_certificate.py) · [Lean certificate](lean/Sorting23/LocalTree.lean)

## Reproduction

Run the commands below from the `sorting-23` directory. The Python/C++ replay requires Python 3.10 or later, NumPy and a C++20 compiler available as `g++` with 128-bit integer support. Run with assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install numpy
python experiments/reproduce.py
```

The replay generates its evidence in a temporary directory. Look for `40 profiles excluded`, `2265252 joint outcome counts` and a `False` feasibility result from both two-probe schedulers.

Run the 21-key census separately. Its final line of statistics includes `budget 14 max 20`.

```sh
mkdir -p build
g++ -std=c++20 -O3 -march=native experiments/census.cpp -o build/census
build/census 21 14
```

The Lean project pins **Lean 4.19.0** and uses its standard library. With Elan installed, Lake selects that version from the toolchain file. The local tree source is committed. To regenerate it from the independent Python search, run `python experiments/local_certificate.py` first.

```sh
cd lean
lake build
```

## Related work and scope

Stober and Weiß determined the optimal worst-case comparison counts for 16, 17, and 18 elements, completing the table through 22. Knuth identifies 23 as an outstanding case. A related computational project studies touched keys and excludes several batch-insertion strategies after ten disjoint pairs. Its hypotheses differ from the representative phase specified above. This note reports reproducible partial results and makes no priority claim. The experiments and Lean files were developed with OpenAI Codex. [Stober and Weiß](https://doi.org/10.1137/1.9781611977561.ch17) · [Knuth’s updates to *The Art of Computer Programming*](https://cs.stanford.edu/~knuth/aa.html) · [Related sorting-23 research and verification code](https://github.com/long-mathematics/sorting-theory/tree/1c13e813c786309236e615a36924440bdfa4c408/sorting23)
