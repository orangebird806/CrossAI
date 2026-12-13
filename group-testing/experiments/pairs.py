"""A deterministic strategy for adaptive, exactly-two, noiseless OR tests.

The strategy receives only n, d and a callable ask(i,j).  Items are 0-based.
The promise is n >= 2*d + 1, d >= 1.  No known clean item is supplied.
"""
from collections.abc import Callable


def bound(n: int, d: int) -> int:
    return (n + 3*d)//2 - 1


def identify(n: int, d: int, ask: Callable[[int, int], bool]) -> set[int]:
    if d < 1 or n < 2*d + 1:
        raise ValueError('require 1 <= d and 2*d < n')
    live = list(reversed(range(n)))
    found: set[int] = set()
    pending: list[tuple[int, int]] = []

    # Stop pairing at the first clean pair, or once d positives force every
    # untouched item to be clean.  The extra item exists by the promise.
    while len(pending) < d:
        a, b = live.pop(), live.pop()
        if not ask(a, b):
            clean = a
            break
        pending.append((a, b))
    else:
        clean = live[-1]
        return {a if ask(a, clean) else b for a, b in pending}

    # Resolve exactly one defective per positive pair. If a is defective,
    # return the unclassified b to the live pool instead of paying for it now.
    for a, b in pending:
        if ask(a, clean):
            found.add(a)
            live.append(b)
        else:
            found.add(b)

    # A singleton query is always simulated with a genuine two-item test.
    while 0 < d - len(found) < len(live):
        if len(live) <= 3*(d - len(found)):
            a = live.pop()
            if ask(a, clean):
                found.add(a)
        else:
            a, b = live.pop(), live.pop()
            if ask(a, b):
                if ask(a, clean):
                    found.add(a)
                    live.append(b)
                else:
                    found.add(b)
    if len(found) < d:
        found.update(live)
    return found
