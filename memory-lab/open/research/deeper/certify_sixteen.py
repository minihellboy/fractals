"""Exact rational certificates: an eight-map carpet with at least 16 transitions and a nine-map
carpet with at least 18.

Run:  python scripts/research/carpets/certify_sixteen.py

The carpets have one column with one map (never the lowest), two columns with two maps each
(columns 1 and 2) and one column c with three maps (four in the nine-map carpet).

What is checked, with whole-number and Fraction arithmetic only:
  * at rational sample points, which of the three pressures is strictly the lowest. The sequence of
    lowest columns is 1, 2, c, 2, c, 1, c, 1 (with one more c in front for nine maps). So the
    spectrum partition has at least 8 (9) parts.
  * every change of column is simple (the two derivatives differ), by counting:
      - columns 1 and c, and columns 2 and c: Descartes' rule for exponential sums bounds the
        number of points t > 0 where the two pressures are equal, with multiplicity, by V + 1,
        V = number of sign changes of the coefficients of the derivative numerator. The samples
        show V + 1 changes of sign of the difference. So all these zeros are simple.
      - columns 1 and 2 (two maps each): two different two-map pressures are equal at no more
        than two points t > 0 (Lean: twoMap_crossings_le_two; written proof in the first note).
        The samples show two changes of sign, so both zeros are simple (a double zero would force
        a second zero of the derivative of F/t).
    Hence no change of column is tangential, and Corollary D of Banaji-Fraser-Kolossvary-Rutar
    gives two points of non-analyticity for every part.
  * t_min lies before the first sample, t_max after the last sample of the word, heights are below
    widths, and the common power gives a separated carpet.

exp(-x) is enclosed as in certify_six.py. log(x), for 1/2 < x < 4, is enclosed by the series
log x = 2 atanh z, z = (x - 1)/(x + 1), with the remainder bound 2 |z|^(2N+1) / ((2N+1)(1 - z^2)).
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_six import UNIT, expneg, sum_exp  # noqa: E402

TERMS = 90


def log_bounds(x):
    """Rationals (lo, hi) with lo <= log(x) <= hi, for a rational 1/2 < x < 4."""
    x = Q(x)
    assert Q(1, 2) < x < 4
    z = (x - 1)/(x + 1)
    z2, term, total = z*z, 2*z, Q(0)
    for k in range(TERMS):
        total += term/(2*k + 1)
        term *= z2
    rem = 2*abs(z)**(2*TERMS + 1)/((2*TERMS + 1)*(1 - z2))
    return (total, total + rem) if z >= 0 else (total - rem, total)


def pressure(A, B, t):
    """(lo, hi) for psi(t) = -log(sum exp(-b t)) / A."""
    sl, sh = sum_exp(B, t, t)
    ll = log_bounds(Q(sl, UNIT))[0]
    lh = log_bounds(Q(sh, UNIT))[1]
    return -lh/A, -ll/A


def sign_changes(signs):
    s = [x for x in signs if x]
    return sum(1 for a, b in zip(s, s[1:]) if a != b)


def descartes(A1, B, A2, D):
    """Sign changes of the coefficients of sum (A2 b - A1 d) exp(-(b + d) t), in the order of the rates."""
    terms = {}
    for b in B:
        for d in D:
            terms[b + d] = terms.get(b + d, 0) + A2*b - A1*d
    signs = [1 if c > 0 else -1 for _, c in sorted(terms.items()) if c != 0]
    return sign_changes(signs), signs


def certify(name, A0, B0, cols, samples, expected, tail, dim_lower, power):
    """cols = {'1': (A, B), '2': (A, B), 'c': (A, D)}; samples: rational points; expected: the lowest
    column at each; tail: extra points used only to count zeros of the pairs."""
    points = samples + tail
    vals = {k: [pressure(A, B, t) for t in points] for k, (A, B) in cols.items()}

    def cmp(a, b, i):                      # sign of psi_a - psi_b at point i, 0 if not certified
        (al, ah), (bl, bh) = vals[a][i], vals[b][i]
        return -1 if ah < bl else 1 if al > bh else 0

    word = []
    for i in range(len(samples)):
        low = [k for k in cols if all(cmp(k, o, i) == -1 for o in cols if o != k)]
        assert len(low) == 1, (name, i, 'no certified lowest column')
        word.append(low[0])
    assert word == expected, (name, word)
    pairs = {}
    for a, b in (('1', 'c'), ('2', 'c')):
        signs = [cmp(a, b, i) for i in range(len(points))]
        seen = sign_changes(signs)
        bound, pattern = descartes(cols[a][0], cols[a][1], cols[b][0], cols[b][1])
        assert seen == bound + 1, (name, a, b, seen, bound, pattern)
        pairs[a + b] = dict(sign_changes_at_samples=seen, coefficient_signs_by_rate=pattern,
                            zeros_at_most=bound + 1)
    signs = [cmp('1', '2', i) for i in range(len(points))]
    assert sign_changes(signs) == 2 and cols['1'] != cols['2']
    assert len(cols['1'][1]) == 2 and len(cols['2'][1]) == 2
    pairs['12'] = dict(sign_changes_at_samples=2, zeros_at_most=2,
                       reason='two-map pair: twoMap_crossings_le_two')
    # geometry
    live = [cols['1'], cols['2'], cols['c']]
    assert B0 > A0 and all(min(B) > A and len(set(B)) == len(B) for A, B in live)
    assert sum_exp([A0] + [A for A, _ in live], dim_lower, dim_lower)[0] > UNIT   # exponent above dim_lower
    tau = samples[0]
    weighted = expneg(dim_lower*A0 + B0*tau)[1] + sum(len(B)*expneg(dim_lower*A)[1] for A, B in live)
    assert weighted < UNIT                                                      # t_min before the first sample
    assert max(vals[word[-1]][len(samples) - 1]) < 0                            # envelope negative at the last sample
    assert sum_exp([A0] + [A for A, _ in live], power, power)[1] < UNIT
    for rates in [[B0]] + [B for _, B in live]:
        assert sum_exp(rates, power, power)[1] < UNIT
    parts = len(word)
    return dict(name=name, maps=1 + sum(len(B) for _, B in live),
                log_parameters=[[str(A0), [str(B0)]]] + [[str(A), [str(b) for b in B]] for A, B in live],
                column_order=['0', '1', '2', 'c'], common_power=str(power),
                sample_t=[str(t) for t in samples], lowest_column_at_samples=word,
                extra_points_for_counting=[str(t) for t in tail], pairs=pairs,
                parts_at_least=parts, transitions_at_least=2*parts)


def verify():
    if not __debug__:
        raise RuntimeError('Assertions are required: run Python without -O')
    A1, B = Q(1, 1000), [Q(1, 200), Q(201, 200)]
    A2, B2 = Q(200022115279, 200000000000000), [Q(12661665609, 2500000000000), Q(2510984969109, 2500000000000)]
    Ac = Q(16047496571, 10000000000000)
    D = [Q(10813035171, 1250000000000), Q(1129752509421, 1250000000000), Q(1763205267171, 1250000000000)]
    samples = [Q(1, 10), Q(6, 10), Q(15, 10), Q(206, 100), Q(215, 100), Q(24, 10), Q(268, 100), Q(32, 10)]
    word = ['1', '2', 'c', '2', 'c', '1', 'c', '1']
    eight = certify('eight maps', Q(1, 10**6), Q(1), {'1': (A1, B), '2': (A2, B2), 'c': (Ac, D)},
                    samples, word, [Q(4)], Q(5000), Q(10**7))
    nine = certify('nine maps', Q(1, 10**6), Q(100), {'1': (A1, B), '2': (A2, B2), 'c': (Ac, D + [Q(300)])},
                   [Q(1, 2000)] + samples, ["c"] + word, [Q(4)], Q(5000), Q(10**7))
    assert eight['transitions_at_least'] == 16 and nine['transitions_at_least'] == 18
    return dict(status='verified using Python integer/Fraction arithmetic only',
                method='interval bounds for exp as in certify_six.py; atanh series with remainder for log; '
                       'Descartes rule for exponential sums; the two-crossing bound for two-map pairs',
                carpets=[eight, nine], conclusion='f(8) >= 16 and f(9) >= 18',
                scope='Uses the published spectrum formula and Corollary D; not a Lean certificate')


if __name__ == '__main__':
    result = verify()
    out = Path(__file__).resolve().parents[3]/'research/2026-11-15-deeper'
    out.mkdir(parents=True, exist_ok=True)
    (out/'sixteen-transition-certificate.json').write_text(json.dumps(result, indent=2) + '\n')
    for c in result['carpets']:
        print(f"PASS {c['name']}: lowest columns {''.join(c['lowest_column_at_samples'])}; at least "
              f"{c['parts_at_least']} parts, all changes simple; at least {c['transitions_at_least']} transitions")
    print('f(8) >= 16 and f(9) >= 18')
