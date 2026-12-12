"""Independent replay by descending division, graph search and augmenting paths.

Run from the project root with python scripts/review_check.py.
This script uses only the standard library and never imports scripts/check.py.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
from math import gcd, prod

if not __debug__:
    raise RuntimeError("Rerun without -O so that all checks are enabled.")


def binomials(ds):
    p = {0: 1}
    for d in ds:
        c = Counter(p)
        c.subtract({i + d: v for i, v in p.items()})
        p = {i: v for i, v in c.items() if v}
    return p


def divide(x, y):
    # Exact division requires evaluation at 2 to divide as well. Passing
    # that test is never enough for acceptance. We check the entire remainder.
    if prod(1 - 2**d for d in y) % prod(1 - 2**d for d in x):
        return None
    top, bot = binomials(y), binomials(x)
    n, m = max(top), max(bot)
    lead = bot.pop(m)
    assert lead == 1  # even number of occurrences
    p = [0] * (n-m+1)
    for k in range(n-m, -1, -1):
        c = p[k] = top.pop(k+m, 0)
        if c:
            for i, v in bot.items():
                top[k+i] = top.get(k+i, 0) - c*v
    if any(top.values()):
        return None
    return p


def matching(x, y):
    # Repeated values still get one vertex per occurrence on each side.
    assigned = {}

    def visit(v, seen):
        for j, t in enumerate(y):
            if t % v == 0 and j not in seen:
                seen.add(j)
                if j not in assigned or visit(assigned[j], seen):
                    assigned[j] = v
                    return True
        return False
    return all(visit(v, set()) for v in x)



def reachable(gen, limit):
    got, todo = {0}, [0]
    while todo:
        t = todo.pop()
        for d in gen:
            if t+d <= limit and t+d not in got:
                got.add(t+d)
                todo.append(t+d)
    return got


def collision():
    # B and A are paired by complementation with C = 20 + 2*2 + 5.
    x = [3, 4, 4, 5, 5, 6]
    y = [29-t for t in x]
    p = divide(x, y)
    assert p is not None and min(p) >= 0
    gen = {3, 6}
    got = reachable(gen, max(y))
    assert all(29-d not in got for d in gen)
    common = [t for t in y if all(t % d == 0 for d in gen)]
    g = gcd(*gen)
    assert common == [24, 24] and g == 3
    assert [t for t in y if t % g == 0] == common
    assert [t for t in y if t in got] == common
    assert all(29-t not in got for t in common)
    print("Collision (s, m, a, b) = (2, 20, 1, 2)")
    print("Missing complements of 3 and 6", [26, 23])
    print("Common targets with multiplicity", common, "gcd", g)
    print("Degree", len(p)-1, "minimum coefficient", min(p), "maximum coefficient", max(p))


def main():
    h = sha256()
    hits = total = subsets = failed_match = 0
    for case in product(range(21), range(1, 201), range(4), range(4)):
        s, m, a, b = case
        x = [s+1]*a + [s+2]*b + [s+3]*b + [s+4]*a
        y = [m+t for t in x]
        p = divide(x, y)
        if p is None:
            continue
        assert min(p) >= 0 and p == p[::-1], case
        h.update(f"{case} {p}\n".encode("ascii"))
        hits += 1
        total += len(p)
        failed_match += not matching(x, y)
        support = sorted(set(x))
        for mask in range(1, 2**len(support)):
            gen = {d for i, d in enumerate(support) if mask & (1 << i)}
            got = reachable(gen, y[-1])
            assert sum(t in got for t in y) >= sum(t in gen for t in x), (case, gen)
            subsets += 1
    print("Grid 0 <= s <= 20, 1 <= m <= 200, 0 <= a,b <= 3")
    print("Exact polynomial quotients", hits)
    print("Coefficient count", total)
    print("Nonempty saturated subsets checked", subsets)
    print("Cases without a divisibility matching", failed_match)
    print("SHA-256 of ordered polynomial cases and coefficients", h.hexdigest())
    collision()


if __name__ == "__main__":
    main()

