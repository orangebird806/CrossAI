"""Pair-only protocol using cliques, including the dense range and unknown counts.

ask(i, j) returns True if and only if at least one endpoint is defective.
By default the count is d. With loose=True any count between 0 and d is legal.
All materialized queries use two distinct items in the original population.
"""
from collections.abc import Callable
from functools import lru_cache
from math import comb

Oracle = Callable[[int, int], bool]


def turan(m: int, r: int) -> int:
    """Edges in a union of r balanced cliques on m vertices."""
    q, s = divmod(m, r)
    return r * comb(q, 2) + q * s


def balanced(m: int, r: int) -> tuple[int, ...]:
    q, s = divmod(m, r)
    return (q,) * (r-s) + (q+1,) * s


def linear(n: int, d: int, loose: bool = False) -> int:
    return (n + int(loose) + 3*d)//2 - 1


def lower(n: int, d: int, loose: bool = False) -> int:
    g = n - d
    if not (d > 0 and g >= 2):
        raise ValueError('require d >= 1 and n-d >= 2')
    return max(2*d + turan(d, g-1), linear(n, d, loose) + turan(d-1, g))


def costs(d: int, g: int, t: int, loose: bool = False) -> tuple[int, int]:
    """For g >= 3, t extra vertices are assigned to the first two blocks."""
    early = linear(g+d, d, loose) + turan(t, 2) + turan(d-1-t, g-2)
    late = 2*d + comb(t, 2) + turan(d-t, g-2)
    return early, late


@lru_cache(maxsize=256)
def plan(n: int, d: int, loose: bool = False) -> tuple[int, tuple[int, ...]]:
    """Return an upper bound and block sizes, in their order of construction.

    The last addition is to the final block. If every block is positive
    internally, search the Cartesian product of the first two blocks.
    """
    g = n - d
    if not (d > 0 and g >= 2):
        raise ValueError('require d >= 1 and n-d >= 2')
    if g == 2:
        # When only two clean items are guaranteed, search the possible pairs.
        return comb(n, 2)-1, (1, n-1)
    # Both costs and their maximum are discrete convex. Binary search for
    # the leftmost minimizer. This optimization is independent of lower().
    def worst(t: int) -> int:
        return max(costs(d, g, t, loose))

    left, right = 0, d-1
    while left < right:
        mid = (left + right)//2
        if worst(mid) <= worst(mid+1):
            right = mid
        else:
            left = mid+1
    t = left
    sizes = balanced(t, 2) + balanced(d-t, g-2)
    return worst(t), tuple(x+1 for x in sizes)


def finish(live: list[int], bad: set[int], d: int, clean: int, ask: Oracle,
           loose: bool) -> set[int]:
    """Solve the unstructured residual problem via a known clean item."""
    while live and len(bad) < d:
        r = d - len(bad)
        if not loose and len(live) == r:
            bad.update(live)
            break
        if len(live) + int(loose) <= 3*r:
            a = live.pop()
            if ask(a, clean):
                bad.add(a)
        else:
            a, b = live.pop(), live.pop()
            if ask(a, b):
                if ask(a, clean):
                    bad.add(a)
                    live.append(b)
                else:
                    bad.add(b)
    return bad


def orient(block: list[int], clean: int, ask: Oracle) -> int:
    """After every internal pair tested positive, each block has one clean item."""
    for i in block[:-1]:
        if not ask(i, clean):
            return i
    return block[-1]


def identify(n: int, d: int, ask: Oracle, loose: bool = False) -> set[int]:
    _, sizes = plan(n, d, loose)
    blocks: list[list[int]] = []
    offset = 0
    for size in sizes:
        block = list(range(offset, offset + size))
        for j, new in enumerate(block):
            for i in range(j):
                clean = block[i]
                if ask(clean, new):
                    continue
                # All pairs in the older part of this block were positive.
                # Its other j-1 members are defective. Later vertices are free.
                bad = set(block[:j]) - {clean}
                live = list(range(new+1, n))
                for old in blocks:
                    for k, item in enumerate(old[:-1]):
                        if ask(item, clean):
                            bad.add(item)
                        else:
                            bad.update(old[k+1:])
                            break
                    else:
                        live.append(old[-1])
                return finish(live, bad, d, clean, ask, loose)
        blocks.append(block)
        offset += size

    # Exactly one clean item per block, even if initially only an upper
    # limit on the defective count was supplied. The last cross pair is free.
    a, b = blocks[:2]
    for x in a:
        for y in b:
            if (x == a[-1] and y == b[-1]) or not ask(x, y):
                goods = {x, y}
                goods.update(orient(c, x, ask) for c in blocks[2:])
                return set(range(n)) - goods
    raise AssertionError("unreachable")
