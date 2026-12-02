"""Exact rational certificates: a six-map carpet with exactly ten transitions and a seven-map
carpet with exactly twelve.

Run:  python scripts/research/carpets/certify_ten.py

What is checked, for each carpet (parameters before the common power c):
  * column 0: one map, A0, B0 (never active); column 1: two maps, A1, B; column 2: A2, D.
  * the sign of psi_1 - psi_2 at rational sample points, by the sign of S_D^p - S_B^q where
    A2/A1 = q/p (whole numbers). The signs alternate, so the two pressures cross at least
    len(samples) - 1 times between the first and the last sample.
  * Descartes' rule for sums of exponentials: the numerator E of (psi_1 - psi_2)' has at most as
    many positive zeros as its coefficients, put in the order of the rates, change sign. By Rolle
    psi_1 - psi_2 then has at most one more zero on t > 0, counted with multiplicity. The two counts
    agree, so every crossing is simple and there are no others.
  * t_min lies before the first sample, t_max after the last one, and the common power c gives a
    separated carpet with heights below widths.
With the spectrum formula of Banaji-Fraser-Kolossvary-Rutar (Corollary D) this gives exactly
2 * len(samples) points where the spectrum is not analytic.

No floating-point number is used. exp(-x) is enclosed as in certify_six.py. This is not a Lean
certificate; lean/Fractals/TenTransitions.lean checks the sign pattern of the six-map carpet.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from certify_six import UNIT, expneg, sum_exp  # noqa: E402


def sign_at(t, B, D, p, q):
    """Sign of psi_1(t) - psi_2(t) = (p log S_D - q log S_B) / (p A2), from whole-number bounds."""
    bl, bh = sum_exp(B, t, t)
    dl, dh = sum_exp(D, t, t)
    lo = dl**p * UNIT**(q - p) - bh**q
    hi = dh**p * UNIT**(q - p) - bl**q
    return 1 if lo > 0 else -1 if hi < 0 else 0


def descartes_bound(A1, B, A2, D):
    """Sign changes of the coefficients of E(t) = sum (A2 b - A1 d) exp(-(b + d) t), by rate."""
    terms = {}
    for b in B:
        for d in D:
            terms[b + d] = terms.get(b + d, 0) + A2*b - A1*d
    coeffs = [c for _, c in sorted(terms.items()) if c != 0]
    signs = [1 if c > 0 else -1 for c in coeffs]
    return sum(1 for x, y in zip(signs, signs[1:]) if x != y), signs


def certify(name, A0, B0, A1, B, A2, D, samples, expected, power):
    assert A2/A1 == Q(8, 5)
    p, q = 5, 8
    signs = [sign_at(t, B, D, p, q) for t in samples]
    assert signs == expected, (name, signs)
    assert all(x*y == -1 for x, y in zip(signs, signs[1:]))
    crossings = len(samples) - 1
    changes, pattern = descartes_bound(A1, B, A2, D)
    assert changes + 1 == crossings, (name, changes, pattern)
    # heights below widths, and the two live columns are not homogeneous
    assert min(B) > A1 and min(D) > A2 and B0 > A0
    assert len(set(B)) == len(B) and len(set(D)) == len(D)
    # the horizontal exponent is above 2: the sum of exp(-2 A_j) is above 1
    assert sum_exp([A0, A1, A2], Q(2), Q(2))[0] > UNIT
    # hence at the first sample the weighted sum that defines t_min is below 1 (so t_min is
    # before the first sample): it is at most the sum of exp(-2 A_j) S_j(first sample).
    tau = samples[0]
    weighted = (expneg(2*A0 + B0*tau)[1] + len(B)*expneg(2*A1)[1] + len(D)*expneg(2*A2)[1])
    assert weighted < UNIT
    # the last sample is before t_max: there the two-map column still has S_B > 1
    assert sum_exp(B, samples[-1], samples[-1])[0] > UNIT
    # the common power gives a separated carpet
    assert sum_exp([A0, A1, A2], power, power)[1] < UNIT
    for rates in ([B0], B, D):
        assert sum_exp(rates, power, power)[1] < UNIT
    maps = 1 + len(B) + len(D)
    return dict(
        name=name, maps=maps,
        log_parameters=[[str(A0), [str(B0)]], [str(A1), [str(b) for b in B]],
                        [str(A2), [str(d) for d in D]]],
        common_power=str(power), sample_t=[str(t) for t in samples], sample_signs=signs,
        sign_meaning='sign of psi_1 - psi_2; -1 means the two-map column is the lower one',
        derivative_numerator_signs_by_rate=pattern, descartes_sign_changes=changes,
        crossings=crossings, parts=crossings + 1, transitions=2*(crossings + 1))


def verify():
    if not __debug__:
        raise RuntimeError('Assertions are required: run Python without -O')
    A1, A2 = Q(9, 10), Q(36, 25)
    B = [Q(1), Q(1001)]
    six = certify('six maps', Q(1, 100), Q(10**6), A1, B, A2, [Q(2), Q(902), Q(1402)],
                  [Q(1, 10000), Q(1, 800), Q(23, 10000), Q(33, 10000), Q(45, 10000)],
                  [-1, 1, -1, 1, -1], Q(10))
    seven = certify('seven maps', Q(1, 100), Q(10**8), A1, B, A2,
                    [Q(2), Q(902), Q(1402), Q(10**5)],
                    [Q(1, 10**6), Q(1, 10000), Q(1, 800), Q(23, 10000), Q(33, 10000),
                     Q(45, 10000)],
                    [1, -1, 1, -1, 1, -1], Q(10))
    assert six['transitions'] == 10 and seven['transitions'] == 12
    return dict(status='verified using Python integer/Fraction arithmetic only',
                method='interval bounds for exp as in certify_six.py; Descartes rule for '
                       'exponential sums; Rolle',
                carpets=[six, seven],
                conclusion='f(6) >= 10 and f(7) >= 12',
                scope='Uses the published spectrum formula and Corollary D; not an exact value '
                      'of f(6); the sign pattern of the six-map carpet is also checked in Lean')


if __name__ == '__main__':
    result = verify()
    out = Path(__file__).resolve().parents[3]/'research/2026-11-15-deeper'
    out.mkdir(parents=True, exist_ok=True)
    (out/'ten-transition-certificate.json').write_text(json.dumps(result, indent=2) + '\n')
    for c in result['carpets']:
        print(f"PASS {c['name']}: signs {c['sample_signs']}; exactly {c['crossings']} simple "
              f"crossings; {c['parts']} parts; exactly {c['transitions']} transitions")
    print('f(6) >= 10 and f(7) >= 12')
