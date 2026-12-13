"""Reproduce finite checks from Section 7 using only Python's standard library.

The graphs with k=3 below need not all be realizable. We check every
allocation allowed by the stated local constraints, including redundant
ones. The arrow tests exercise the accounting independently of the graphs.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

import blocks
from verify import check


def triples(i: int, j: int, length: int, choices: tuple[str, ...]):
    """Build a graph from its cliques and links, then test every triple."""
    a = "xya"[:i]
    b = "ztc"[:j]
    c = "uvdf"[:length]
    links = [("x", "w")]
    links.extend(zip(a[1:]+c, choices))
    links.extend(product(b, "rb"))
    links.extend(product(c, "w"))
    for group in a, b, c:
        links.extend(combinations(group, 2))
    return [t for t in combinations(a+b+c+"wrb", 3)
            if all(x not in t or y not in t for x, y in links)]


def local_counts() -> int:
    total = 0
    example = {"uyz", "uyt", "uzx", "utx", "uxb",
               "vyz", "vyt", "vzx", "vtx", "vxb",
               "wyz", "wyt", "wyr", "wrb", "rxb"}
    actual = triples(2, 2, 2, ("b", "r", "r"))
    check(set(map(frozenset, actual)) == set(map(frozenset, example)), "Figure 3")
    rows = [(2, 2, 2), (2, 3, 3), (3, 2, 3), (3, 3, 3), (3, 3, 4)]
    for i, j, length in rows:
        tests = (i-1)*j+length-2
        minimum = 1000
        maximum = 0
        for choices in product("rb", repeat=i-1+length):
            family = triples(i, j, length, choices)
            hits = Counter(pair for t in family for pair in combinations(t, 2))
            maximum = max(maximum, max(hits.values()))
            minimum = min(minimum, len(family))
            total += 1
        survivors = minimum-tests*maximum
        check(survivors > 8, "triple test failed")
        print(f"{i,j,length}: min triples {minimum}, max pair count {maximum}, "
              f"after {tests} positives at least {survivors}")
    return total


def charge(arrows, targets):
    """Recompute Z by fixed-point iteration, independently of edge order.

    Component 0 represents W. An entry -1 is an untested outgoing edge.
    targets contains the outer components with a test incoming from W.
    """
    closed = {0}
    current = set(range(1, len(arrows)+1))
    while True:
        new = {i for i in current if set(arrows[i-1]) <= closed}
        if not new:
            break
        closed.update(new)
        current -= new
    incoming = set(targets).union(*arrows)
    cost = sum(len(arrows[i-1]) for i in closed-{0})
    for i in current:
        l_i = sum(t in closed for t in arrows[i-1])
        check(l_i < len(arrows[i-1]), "inactive component charged beyond capacity")
        cost += l_i + int(i in incoming)
    queries = sum(t != -1 for row in arrows for t in row)+len(targets)
    check(queries-cost >= len(closed.intersection(targets)), "lost a projected test")
    return cost, len(closed)


def arrow_check() -> tuple[int, int, int]:
    """All partial arrow states for 3 ordered components of sizes 2 or 3.

    Ordering the DAG topologically permits each arrow to have target 0
    or any earlier component. Source permutations inside a component
    preserve the charge. A first incoming test from W changes the flag,
    repeated such tests have no effect on the charge.
    """
    states = transitions = simultaneous = 0
    choices = [tuple(row for size in (2, 3)
                     for row in combinations_with_replacement(range(-1, i), size))
               for i in range(1, 4)]
    for edges in product(*choices):
        for flags in product((False, True), repeat=3):
            targets = {i+1 for i, present in enumerate(flags) if present}
            initial, before = charge(edges, targets)
            states += 1

            def transition(new_edges, new_targets):
                nonlocal transitions, simultaneous
                new_cost, after = charge(new_edges, new_targets)
                check(new_cost >= initial and after >= before, "nonmonotone charge")
                transitions += 1
                simultaneous += after-before >= 2

            for index, row in enumerate(edges):
                if index+1 not in targets:
                    transition(edges, targets | {index+1})
                if row[0] == -1:
                    for t in range(index+1):
                        grown = ((t,)+row[1:],)
                        transition(edges[:index]+grown+edges[index+1:], targets)
    check(simultaneous > 0, "no simultaneous closure tested")
    return states, transitions, simultaneous


def compare(through: int) -> None:
    """Use a full scan over t to check the first unresolved comparisons."""
    for loose in False, True:
        checked = corrected = 0
        first = None
        for n in range(3, through+1):
            for g in range(2, n):
                d = n-g
                checked += 1
                lo, hi = blocks.bounds(n, d, loose)
                brute = (n*(n-1)//2-1 if g == 2 else
                         min(max(blocks.costs(d, g, t, loose)) for t in range(d)))
                check(lo <= hi == brute, "bad bounds")
                if d <= 3*g:
                    h = (g+int(loose))//2
                    extra = (h == 6 and 2*g < d <= 3*g-3) or (h == 9 and d == 3*g)
                    check(lo == hi == blocks.lower(n, d, loose)+extra, "strip mismatch")
                    corrected += extra
                if lo < hi and first is None:
                    first = (n, d, lo, hi)
        kind = "interval" if loose else "exact"
        print(f"{kind}: {checked} comparisons, {corrected} corrections through 3g, "
              f"first remaining (n,d,lo,hi) = {first}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=100)
    args = parser.parse_args()
    if args.through < 3:
        parser.error("--through must be at least 3")
    print(f"link assignments: {local_counts()}")
    print("arrow states, one-test extensions, simultaneous closures:", arrow_check())
    compare(args.through)
