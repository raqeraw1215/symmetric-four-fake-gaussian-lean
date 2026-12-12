"""Finite exact checks for symmetric four-position shifted quotients.

Run with Python 3.9+ from the project root using python scripts/check.py.
All arithmetic uses integers. No check depends on Python's assert statement.
"""

from collections import Counter
from hashlib import sha256
from itertools import combinations, product


S_MAX, M_MAX, E_MAX = 20, 200, 3
EXAMPLE = (8, 99, 1, 2)


def require(test, *details):
    if not test:
        raise ArithmeticError(details)


def factors(degrees):
    """Coefficient vector for the product of 1 - q^d, retaining multiplicity."""
    p = [1]
    for d in degrees:
        p.extend([0] * d)
        for j in range(len(p) - 1, d - 1, -1):
            p[j] -= p[j - d]
    return p


def quotient(bottom, top, case):
    """Divide in the power series ring to the degree forced by leading terms."""
    degree = sum(top) - sum(bottom)
    numerator = factors(top)
    p = numerator[: degree + 1]
    for d in bottom:
        for j in range(d, degree + 1):
            p[j] += p[j - d]
    # Reconstruct at every degree through deg N using a separate convolution.
    recovered = [0] * len(numerator)
    for i, c in enumerate(factors(bottom)):
        if c:
            for j, v in enumerate(p):
                recovered[i + j] += c * v
    require(recovered == numerator, case, "D * F differs from N")
    require(p == p[::-1] and p[0] == 1, case, "failed reciprocity")
    require(min(p) >= 0, case, "negative coefficient", p.index(min(p)), min(p))
    return p


def reach(generators, limit):
    """Membership in the additive monoid, up to the last numerator degree."""
    possible = bytearray(limit + 1)
    possible[0] = 1
    for d in generators:
        for j in range(d, limit + 1):
            if possible[j - d]:
                possible[j] = 1
    return possible


def check_subsets(bottom, top, case):
    """For given support, selecting all copies maximizes the required count."""
    multiplicities = Counter(bottom)
    support = sorted(multiplicities)
    first_failure = None
    checked = 0
    for size in range(1, len(support) + 1):
        for selected in combinations(support, size):
            demand = sum(multiplicities[d] for d in selected)
            possible = reach(selected, max(top))
            supply = sum(possible[t] for t in top)
            require(supply >= demand, case, "subset inequality", selected, demand, supply)
            checked += 1
            # Hall's condition for matching individual factors by divisibility.
            if first_failure is None:
                neighbors = [t for t in top if any(t % d == 0 for d in selected)]
                if len(neighbors) < demand:
                    first_failure = (selected, demand, neighbors, supply)
    return checked, first_failure


def main():
    statistics = Counter()
    digest = sha256()
    example = None
    for case in product(range(S_MAX + 1), range(1, M_MAX + 1),
                        range(E_MAX + 1), range(E_MAX + 1)):
        s, m, a, b = case
        bottom = tuple(s + i for i, e in enumerate((a, b, b, a), 1) for _ in range(e))
        top = tuple(d + m for d in bottom)
        statistics["cases"] += 1
        # A cyclotomic factor Phi_d occurs once per multiple of d. No d > s+4
        # occurs below the line, so larger d have nonnegative valuations.
        if any(sum(t % d == 0 for t in top) < sum(x % d == 0 for x in bottom)
               for d in range(1, s + 5)):
            statistics["nonpolynomial"] += 1
            continue
        p = quotient(bottom, top, case)
        checked, failure = check_subsets(bottom, top, case)
        statistics["polynomial"] += 1
        statistics["constant"] += int(a == b == 0)
        statistics["all_positions"] += int(a * b > 0)
        statistics["unequal_positive"] += int(a * b > 0 and a != b)
        statistics["coefficient_count"] += len(p)
        statistics["subset_count"] += checked
        statistics["no_matching"] += int(failure is not None)
        digest.update(f"{case} {p}\n".encode("ascii"))
        if case == EXAMPLE:
            # Here even the full padded length gives a large-shift bound
            # above m. The shorter index s+4 gives the stronger comparison.
            n = s + 4
            threshold = 2 * n * (n // 2) - 2
            require(failure is not None and s >= 8 and a != b and m <= threshold, case)
            example = (bottom, top, threshold, p, failure)

    require(statistics["cases"] == statistics["nonpolynomial"] + statistics["polynomial"])
    require(example is not None, "designated example was excluded")
    print(f"Exhaustive grid  0 <= s <= {S_MAX}, 1 <= m <= {M_MAX}, 0 <= a,b <= {E_MAX}")
    for key in ("cases", "nonpolynomial", "polynomial", "constant", "all_positions",
                "unequal_positive", "coefficient_count", "subset_count", "no_matching"):
        print(f"{key:22} {statistics[key]:10}")
    print("SHA-256 of ordered polynomial cases and coefficients", digest.hexdigest())
    print("Every polynomial case passed full D * F = N, reciprocity and nonnegativity.")
    print("Every nonempty saturated subset passed its additive monoid count.")
    bottom, top, threshold, p, failure = example
    selected, demand, neighbors, supply = failure
    print()
    print("Example (s, m, a, b)", EXAMPLE)
    print("Denominator degrees", bottom)
    print("Numerator degrees", top)
    print("Large-shift bound 2*n*floor(n/2)-2 for n=s+4", threshold)
    print("Selected denominator support", selected, "with total multiplicity", demand)
    print("Numerator neighbors by divisibility, including repeats", neighbors)
    print("Numerator multiplicity in the generated additive monoid", supply)
    print("Quotient degree", len(p) - 1, "maximum coefficient", max(p),
          "first attained at", p.index(max(p)))
    print("These are finite checks only.")


if __name__ == "__main__":
    main()
