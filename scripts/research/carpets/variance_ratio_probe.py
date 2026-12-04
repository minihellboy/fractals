"""Count critical points of the binary/ternary Gibbs variance ratio exactly.

Run: uv run --with sympy python scripts/research/carpets/variance_ratio_probe.py 4/5 3/2
For rational 0 < p < q, z = exp(-t/L) turns the ratio into a rational function
of z, where L is a common denominator. SymPy isolates all distinct real roots
of the derivative numerator in (0, 1). The certificate applies to this pair.
"""

import argparse
from fractions import Fraction
from math import lcm

from sympy import Poly, Rational, symbols


def critical_intervals(p: Fraction, q: Fraction):
    """Return disjoint rational isolators in z and each root's multiplicity."""
    if not 0 < p < q:
        raise ValueError("the energy levels must satisfy 0 < p < q")

    scale = lcm(p.denominator, q.denominator)
    m, n = int(p * scale), int(q * scale)
    z = symbols("z")
    one = Poly(1, z, domain="ZZ")
    variable = Poly(z, z, domain="ZZ")
    x, u, v = variable**scale, variable**m, variable**n

    # K = V_binary / V_ternary. Omitting its positive constant factor L²,
    # K(z) is numerator/denominator and the denominator is positive on (0,1).
    numerator = x * (one + u + v)**2
    weighted_pairs = m**2 * u + n**2 * v + (n - m)**2 * u * v
    denominator = (one + x)**2 * weighted_pairs
    derivative = numerator.diff() * denominator - numerator * denominator.diff()
    if derivative.is_zero:
        raise ValueError("the variance ratio is constant")

    # z = 0 and z = 1 correspond to t tending to infinity and t = 0.
    # Divide out their roots before isolating to count the open interval.
    for endpoint in (0, 1):
        factor = variable - endpoint
        while derivative.eval(endpoint) == 0:
            derivative = derivative.exquo(factor)
    return derivative.intervals(inf=0, sup=1, eps=Rational(1, 10**6))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=Fraction)
    parser.add_argument("q", type=Fraction)
    args = parser.parse_args()
    if not 0 < args.p < args.q:
        parser.error("the energy levels must satisfy 0 < p < q")
    roots = critical_intervals(args.p, args.q)
    print(f"p = {args.p}, q = {args.q}: {len(roots)} distinct critical points on t > 0")
    for (lower, upper), multiplicity in roots:
        print(f"  z in [{lower}, {upper}], multiplicity {multiplicity}")


if __name__ == "__main__":
    main()
