"""Check the two graph bounds, the block protocol and both count promises."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb

import blocks
from exhaustive import possible
from verify import check


def replay(n: int, d: int, loose: bool) -> tuple[int, int]:
    """Verify all inputs for a common deterministic protocol on a single promise."""
    hist: Counter[int] = Counter()
    upper, sizes = blocks.plan(n, d, loose)
    check(len(sizes) == n-d and sum(sizes) == n and min(sizes) > 0, "bad partition")
    # Positive numbers represent unordered queries. A nonpositive action at a
    # node is the final label vector, negated. Thus a leaf cannot be a query.
    nodes: dict[int, int] = {}
    for r in range(0 if loose else d, d+1):
        for subset in combinations(range(n), r):
            mask = sum(1 << i for i in subset)
            path = 1

            def ask(i: int, j: int) -> bool:
                nonlocal path
                if i == j or not 0 <= i < n or not 0 <= j < n:
                    raise AssertionError("illegal query")
                pair = (1 << i) | (1 << j)
                if nodes.setdefault(path, pair) != pair:
                    raise AssertionError("non-deterministic query")
                answer = bool(mask & pair)
                path = 2*path + int(answer)
                return answer

            answer = blocks.identify(n, d, ask, loose)
            check(answer == set(subset), "incorrect result")
            check(nodes.setdefault(path, -mask) == -mask, "ambiguous leaf")
            hist[path.bit_length()-1] += 1
    inputs = sum(hist.values())
    expected = sum(comb(n, r) for r in range(0 if loose else d, d+1))
    check(inputs == expected, "incomplete replay")
    check(blocks.lower(n, d, loose) <= max(hist) <= upper,
          f"bound violation {(n, d, loose, hist, sizes, upper)}")
    return inputs, max(hist)


def small_minimax(limit: int) -> int:
    cases = 0
    for n in range(2, limit+1):
        for singles in (False, True):
            for d in range(1, n if singles else n-1):
                for a in sorted({0, d-1, d}):
                    # Find the optimum by testing increasing depths from zero.
                    depth = 0
                    while not possible(n, d, depth, at_least=a, singles=singles)[0]:
                        depth += 1
                    loose = a != d
                    if singles:
                        claimed = min(n-1+int(loose), blocks.linear(n, d, loose))
                    else:
                        claimed = blocks.lower(n, d, loose)
                    check(depth == claimed, f"minimax mismatch {(n, a, d, singles, depth)}")
                    cases += 1
    return cases


def check_plans(limit: int) -> None:
    first: dict[bool, tuple[int, int, int, int]] = {}
    for n in range(3, limit+1):
        for d in range(1, n-1):
            g = n-d
            for loose in (False, True):
                low = blocks.lower(n, d, loose)
                high, sizes = blocks.plan(n, d, loose)
                e = [b-1 for b in sizes]
                cross = 2*d + comb(e[0]+e[1], 2) + sum(comb(x, 2) for x in e[2:])
                e[-1] -= 1
                hit = blocks.linear(n, d, loose) + sum(comb(x, 2) for x in e)
                check(low <= high == max(cross, hit), "cost bookkeeping")
                if d <= 2*g:
                    check(low == high, "gap in stated range")
                check(high == blocks.upper(n, d, loose), "inconsistent block upper bound")
                check(blocks.certified(n, d, loose) == (low == high), "threshold criterion")
                if g >= 3 and d >= 2:
                    td, ta = blocks.endpoints(d, g)
                    check(blocks.costs(d, g, td, loose)[1] == 2*d + blocks.turan(d, g-1),
                          "late cost above its target")
                    check(blocks.costs(d, g, ta, loose)[0] ==
                          blocks.linear(n, d, loose) + blocks.turan(d-1, g),
                          "early cost above its target")
                    h = (g + int(loose))//2
                    for t in (td, ta):
                        j, k = blocks.costs(d, g, t, loose)
                        check(k-j == blocks.threshold(d, g, t)-h, "threshold identity")
                if low < high:
                    first.setdefault(loose, (n, d, low, high))
                q = d // (g - 1)
                if g == 2 or q + q*q//4 >= (g + int(loose))//2:
                    check(low == high == 2*d + blocks.turan(d, g-1), "dense regime")
                if g > 2 and n <= 100:
                    brute = min((max(blocks.costs(d, g, t, loose)), t) for t in range(d))
                    check(brute == blocks.minimize(d, g, loose), "partition search missed minimum")

    for loose, where in [(False, (37, 25)), (True, (34, 23))]:
        if limit >= where[0]:
            check(loose in first and first[loose][:2] == where, "unexpected first gap")
            n, d, lo, hi = first[loose]
            name = "at most d" if loose else "exactly d"
            print(f"first gap ({name}): n={n} d={d}, bounds {lo}..{hi}", flush=True)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=15)
    parser.add_argument('--minimax', type=int, default=6)
    parser.add_argument('--plans', type=int, default=100)
    args = parser.parse_args()
    if min(args.plans, args.through, args.minimax) < 3:
        parser.error('limits must be at least 3')
    check_plans(args.plans)
    print(f'graph and partition costs checked through n={args.plans}', flush=True)
    print(f'independent minimax checks through n={args.minimax}: '
          f'{small_minimax(args.minimax)} distinct promises and test models', flush=True)
    for loose in (False, True):
        inputs = cases = 0
        for n in range(3, args.through+1):
            for d in range(1, n-1):
                count, depth = replay(n, d, loose)
                inputs += count
                cases += 1
        name = 'at most d' if loose else 'exactly d'
        print(f'{name}: n=3..{args.through}, {cases} parameter pairs, {inputs} inputs',
              flush=True)


if __name__ == '__main__':
    main()
