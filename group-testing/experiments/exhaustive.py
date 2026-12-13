"""Independent minimax search over pairs. No formula or strategy is imported."""
from functools import lru_cache
from itertools import combinations


def possible(n: int, d: int, depth: int, *, at_least: int | None = None,
             singles: bool = False) -> tuple[bool, int]:
    """Return (exists a tree with at most depth tests, number of cached states).

    Represent a family of inputs by an integer. Bit i refers to the ith
    permitted subset in order of cardinality, then lexicographic order. A test partitions the family by AND
    with a mask and its complement. The only bound is binary leaf capacity.
    """
    if at_least is None:
        at_least = d
    if not (0 <= at_least <= d <= n and depth >= 0):
        raise ValueError("require 0 <= at_least <= d <= n and nonnegative depth")
    universe = range(n)
    cases = [bad for r in range(at_least, d+1) for bad in combinations(universe, r)]
    tests = list(combinations(universe, 2))
    if singles:
        tests.extend((i, i) for i in universe)
    masks = [sum(1 << j for j, subset in enumerate(cases)
                 if a in subset or b in subset) for a, b in tests]

    @lru_cache(maxsize=None)
    def feasible(s: int, k: int) -> bool:
        size = s.bit_count()
        if size <= 1:
            return True
        if size > 1 << k:
            return False
        # Trying the larger half first often rules out a test immediately.
        for m in masks:
            a = s & m
            b = s ^ a
            if not a or not b:
                continue
            if a.bit_count() < b.bit_count():
                a, b = b, a
            if a.bit_count() > 1 << (k - 1):
                continue
            if feasible(a, k - 1) and feasible(b, k - 1):
                return True
        return False

    ans = feasible((1 << len(cases)) - 1, depth)
    count = feasible.cache_info().currsize
    feasible.cache_clear()
    return ans, count


if __name__ == "__main__":
    for depth in (9, 10):
        ok, states = possible(11, 4, depth)
        print(f"n=11 d=4 tests={depth} feasible={ok} states={states}", flush=True)
