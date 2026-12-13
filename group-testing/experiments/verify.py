"""Exhaustive protocol checks with the Python standard library, no SAT solver."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb

from exhaustive import possible
from pairs import bound, identify


def check(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def replay(n: int, d: int) -> Counter[int]:
    """Check every input with an OR oracle. Require one deterministic tree."""
    hist: Counter[int] = Counter()
    nodes: dict[int, tuple[int, int] | frozenset[int]] = {}
    for subset in combinations(range(n), d):
        bad = frozenset(subset)
        # Encode the root by 1 and append the answers as binary digits.
        path = 1

        def ask(i: int, j: int) -> bool:
            nonlocal path
            check(0 <= i < n and 0 <= j < n and i != j, "illegal query")
            check(nodes.setdefault(path, (i, j)) == (i, j), "inconsistent query")
            outcome = i in bad or j in bad
            path = 2 * path + int(outcome)
            return outcome

        answer = identify(n, d, ask)
        check(answer == bad, "mistaken diagnosis")
        check(nodes.setdefault(path, bad) == bad, "ambiguous leaf")
        hist[path.bit_length()-1] += 1

    check(sum(hist.values()) == comb(n, d), "incomplete enumeration")
    check(max(hist) == bound(n, d), "worst-case count differs from the theorem")
    return hist


def main() -> None:
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--through', type=int, default=16,
                    help='largest n in the exhaustive replay (default 16)')
    stop = ap.parse_args().through
    if stop < 3:
        ap.error('--through must be at least 3')
    # No theorem-based bounds enter these two independent minimax searches.
    for k in (9, 10):
        ok, states = possible(11, 4, k)
        print(f'independent search n=11 d=4 tests={k} feasible={ok} states={states}')
        check(ok == (k == 10), "counterexample search disagrees")
    hist = replay(11, 4)
    print(f'n=11 d=4 depth histogram {dict(sorted(hist.items()))}')
    check(hist == {6: 1, 7: 26, 8: 118, 9: 143, 10: 42}, "histogram changed")
    instances = inputs = 0
    for n in range(3, stop+1):
        for d in range(1, (n-1)//2+1):
            got = replay(n, d)
            instances += 1
            inputs += sum(got.values())
            if 3 <= d <= n//2 - 1:
                old = (n+1)//2 + 2*d - 3
                check((max(got) == old) == (d == 3 or (d == 4 and n % 2 == 0)),
                      "unexpected equality case")
    print(f'replayed n=3..{stop}: {instances} parameter pairs, {inputs} inputs')


if __name__ == '__main__':
    main()
