"""Finite regressions for the computations in Parts VI and VII of the research note."""
import itertools
from fractions import Fraction as Q
from pathlib import Path
import sys

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts" / "research"
sys.path.insert(0, str(SCRIPTS / "carpets"))
sys.path.insert(0, str(SCRIPTS / "shadows"))
from amplified_digits import measured, near_rational
from entropy_witness import EXTENDED, PUBLISHED, REFINED, ratio, verify as verify_entropy_witness
from projection_windows import cover, greedy_jumps
from variance_region import Interval, verify
from six_map_upper import dot, double_area, generators, rate_chambers, variance_terms, verify_small_sector


def test_amplified_digit_gaps():
    assert measured([Q(1)])[-1][2:] == (Q(1, 100), Q(201, 3100))
    rows = measured([Q(1), Q(4, 3), Q(13, 8)])
    assert all(n == expected and gap > tail for n, expected, gap, tail in rows)
    assert rows[-1] == (64, 64, Q(7, 2400), Q(1273, 5242720))
    assert near_rational(64)[-1] == 136


def test_variance_rectangle():
    p = Interval(Q(199, 250), Q(201, 250))
    q = Interval(Q(187, 125), Q(188, 125))
    assert verify(p, q, 8) == ({"--++++--------": 29}, 8)


def test_variance_upper_bound_on_another_rectangle():
    p = Interval(Q(59, 100), Q(61, 100))
    q = Interval(Q(131, 100), Q(133, 100))
    assert verify(p, q, 8, upper_only=True) == ({"++------------": 24}, 8)


def test_variance_sector_identity():
    # Evaluate the differentiated formula independently of its factorization.
    for a, u, w in itertools.product((Q(2), Q(7, 3), Q(5)), (Q(1, 5), Q(4, 5)), (Q(1, 7), Q(3, 4))):
        first = 1 + ((a-1)*a*a*w + a*(a-1)**2*u*w)/(1+a*a*w+(a-1)**2*u*w)
        f = first - 2*(u+a*u*w)/(1+u+u*w)
        numerator = a*(a-1)*(1+u)**2 - 2*u - u*w*(a*(a+1)+(a-1)*(a-2)*u)
        denominator = (1+a*a*w+(a-1)**2*u*w)*(1+u)*(1+u+u*w)
        assert f-(1-u)/(1+u) == w*(a+(a-1)*u)*numerator/denominator
        assert numerator > 0


def test_six_map_variance_derivative_from_central_moments():
    # At t=log(2) all Gibbs probabilities and derivatives below are rational.
    def skew_over_variance(energies):
        weights = [Q(1, 2**e) for e in energies]
        mean = dot(energies, weights) / sum(weights)
        variance = sum(w*(e-mean)**2 for e, w in zip(energies, weights))
        skew = sum(w*(e-mean)**3 for e, w in zip(energies, weights))
        return skew / variance

    for binary, p, h in itertools.product((1, 3, 5), (1, 2), (1, 4)):
        q = p+h
        logarithmic_derivative = skew_over_variance((0, p, q)) - skew_over_variance((0, binary))
        denominator = ((1+Q(1, 2**binary)) * (1+Q(1, 2**p)+Q(1, 2**q))
                       * (p*p + Q(q*q, 2**h) + Q(h*h, 2**q)))
        grouped = variance_terms(binary, p, h)
        assert sum(Q(c, 2**dot(rate, (binary, p, h))) for rate, c in grouped.items()) == denominator * logarithmic_derivative


def test_six_map_parameter_coverage_and_pressure_histories():
    chambers = rate_chambers()
    assert len(chambers) == 30
    assert sum(map(double_area, chambers)) == 1
    assert verify_small_sector(generators("python")) == 11


def test_fifteen_point_entropy_certificate():
    bound = Q(verify_entropy_witness())
    assert ratio(PUBLISHED)[1] < ratio(REFINED)[0]
    assert ratio(REFINED)[1] < bound < ratio(EXTENDED)[0]


def test_projection_window_covers():
    # Compare the accelerated greedy count to a separate dynamic program
    # over every admissible consecutive interval of points.
    for size in range(1, 7):
        for values in itertools.combinations(range(8), size):
            for r in (1, 2):
                jumps = greedy_jumps(values, r)
                for stop in range(1, size+1):
                    optimal = {stop: 0}
                    for left in reversed(range(stop)):
                        optimal[left] = 1 + min(optimal[right+1] for right in range(left, stop)
                                               if values[right]-values[left] <= 2*r)
                        assert cover(jumps, left, stop) == optimal[left]


def test_two_dyadic_carries():
    # Addresses computed from fine coordinates, including points exactly on
    # sum-cell boundaries and points in the second unit interval.
    depth, coarse, block = 6, 2, 2
    for x, y in itertools.product(range(1 << depth), repeat=2):
        def address(z, i):
            return z >> (depth-i)
        a = address(x, coarse) + address(y, coarse)
        b = address(x, coarse+block) + address(y, coarse+block)
        assert address(x+y, coarse)-a in (0, 1)
        assert address(x+y, coarse+block)-b in (0, 1)
        digits = (address(x, coarse+block) % (1 << block)
                  + address(y, coarse+block) % (1 << block))
        assert b == (a << block) + digits
