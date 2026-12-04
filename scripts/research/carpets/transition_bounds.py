"""Exact combinatorial bounds from the local phase-transition proof.

This is not a root certifier. Fractions are exact logarithmic parameters A=-log(a),
B=-log(b); floating roots produced by gl.py remain exploratory.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations


def transition_bound(n):
    """Upper bound on all non-analytic points, for N >= 3 maps."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 3:
        raise ValueError("N must be an integer at least 3")
    m = n - 1
    correction = {2: -2, 4: 0, 5: 2, 8: 4}.get(m, 4 * (m % 3))
    return m * m - 3 * m + 2 - correction


def partition_bound(sizes):
    """Bound after discarding inactive columns and merging identical pressures."""
    if not sizes:
        return 0
    if any(not isinstance(x, int) or x < 2 for x in sizes):
        raise ValueError("Each active column needs at least two maps")
    bounds = {(2, 2): 2, (2, 3): 4}
    return 2 + 2 * sum(bounds.get(tuple(sorted((a, b))), a*b) for a, b in combinations(sizes, 2))


def derivative_numerator(A, B, C, D):
    """Exact terms of (psi_1-psi_2)' times A*C*S_1*S_2.

    Inputs are exact rational logarithmic parameters; output maps rate B_i+D_j
    to coefficient C*B_i-A*D_j. Merge equal rates BEFORE deleting zero terms.
    Empty output means constant difference, not necessarily identical functions.
    """
    A, C = Fraction(A), Fraction(C)
    B, D = list(map(Fraction, B)), list(map(Fraction, D))
    if A <= 0 or C <= 0 or not B or not D or min(B + D) <= 0:
        raise ValueError("Positive logarithmic parameters and nonempty columns required")
    terms = defaultdict(Fraction)
    for b in B:
        for d in D:
            terms[b + d] += C * b - A * d
    return dict(sorted((rate, c) for rate, c in terms.items() if c))


def partitions_at_least_two(total, lower=2):
    if total == 0:
        yield ()
    for first in range(lower, total + 1):
        for rest in partitions_at_least_two(total - first, first):
            yield (first,) + rest


def validate():
    # Exhaust all active-map allocations, not just the balanced extremizer.
    allocations = 0
    for n in range(3, 31):
        observed = 0
        for m in range(2, n):
            for sizes in partitions_at_least_two(m):
                observed = max(observed, partition_bound(sizes))
                allocations += 1
        assert observed == transition_bound(n), (n, observed)
    # Identical functions versus constant, nonzero differences: both derivatives vanish.
    assert derivative_numerator(1, [2, 3], 1, [2, 3]) == {}
    assert derivative_numerator(1, [2, 2], 1, [2]) == {}
    # Coincident rates and cancellations reduce the exponential term budget.
    assert derivative_numerator(1, [2, 3], 2, [4, 6]) == {
        Fraction(7): Fraction(2), Fraction(8): Fraction(-2)}
    print(f"PASS: {allocations} exact active-map allocations through N=30; cancellation cases")


if __name__ == "__main__":
    validate()
    for n in range(3, 16):
        lower = {3: 2, 4: 2, 5: 6}.get(n, 3*n - (9 if n % 2 else 8))
        print(f"N={n}: {lower} <= f(N) <= {transition_bound(n)}; "
              f"max corners={(n-1)//2}")
