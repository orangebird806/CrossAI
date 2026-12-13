"""Independent checks of the residual lemma and scalable tests of the gap criterion."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import chain, combinations, product
from math import isqrt
from random import Random

import blocks
from verify import check


def partitions(n, lower=1):
    if n == 0:
        yield ()
    for first in range(lower, n+1):
        for tail in partitions(n-first, first):
            yield (first,)+tail


def feasible(sizes: tuple[int, ...], loose: bool, initial: int) -> bool:
    """Exact search with singletons. Build all clean sets from the block sizes."""
    stops = [0]
    for b in sizes:
        stops.append(stops[-1]+b)
    indices = range(stops[-1])
    classes = [list(range(a,b)) for a,b in zip(stops,stops[1:])]
    choices = []
    for missing in range(-int(loose), len(sizes)):
        live = [c for i,c in enumerate(classes) if i != missing]
        choices.extend(frozenset(z) for z in product(*live))
    # A set bit denotes a negative answer. Singleton probes are allowed.
    masks = [sum(1 << i for i,s in enumerate(choices) if set(t) <= s)
             for t in chain(combinations(indices, 1), combinations(indices, 2))]

    @lru_cache(maxsize=None)
    def fits(state, depth):
        if state.bit_count() <= 1:
            return True
        if state.bit_count() > 1 << depth:
            return False
        for mask in masks:
            a = mask & state
            b = state ^ a
            if not a or not b:
                continue
            if a.bit_count() < b.bit_count():
                a,b = b,a
            if fits(a, depth-1) and fits(b, depth-1):
                return True
        return False

    result = fits((1 << len(choices))-1, initial)
    fits.cache_clear()
    return result


def residual(limit: int) -> int:
    cases = 0
    for n in range(2, limit+1):
        for sizes in partitions(n):
            c = len(sizes)
            if c < 2:
                continue
            for loose in (False, True):
                price = n-c+(c+1+int(loose))//2
                check(feasible(sizes, loose, price), f"upper failed {sizes}, {loose}")
                check(not feasible(sizes, loose, price-1), f"lower failed {sizes}, {loose}")
                cases += 1
    return cases


def large_cases(samples: int) -> None:
    """Use arbitrary-precision integers near the transition and far from it."""
    rng = Random(14073631)
    for i in range(samples):
        g = rng.randint(3, 10**(i%17+1))
        # d scales near either endpoint of the transition, or its middle.
        d = max(1, isqrt(g**3 * (1, 2, 4)[i%3] // 2) + rng.randint(-3*g, 3*g))
        if i%5 == 0:
            d = rng.randint(1, g*g+1)
        for loose in (False, True):
            low = blocks.lower(d+g, d, loose)
            high = blocks.upper(d+g, d, loose)
            check(low <= high and (low == high) == blocks.certified(d+g, d, loose),
                  f"gap criterion disagrees with minimization: d={d} g={g} loose={loose}")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=8)
    parser.add_argument('--samples', type=int, default=2000)
    args = parser.parse_args()
    if args.through < 2 or args.samples < 1:
        parser.error("through must be at least two and samples must be positive")
    print(f"residual problems through {args.through} items: {residual(args.through)}",
          flush=True)
    large_cases(args.samples)
    print(f"threshold checked against minimization on {2*args.samples} further cases")


if __name__ == '__main__':
    main()
