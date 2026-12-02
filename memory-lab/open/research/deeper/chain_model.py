"""The model behind f(N) >= 3N - 9: exact check of the chain of quartics.

Run:  python scripts/research/carpets/chain_model.py

Near a point where a two-map pressure and a three-map pressure touch to order four, the differences
(two-map pressure) - (three-map pressure), after scaling, are polynomials
        P_j(s) = -s^4 + (the same cubic term for all j) + (any quadratic),   j = 1..k
(research/2026-11-15-deeper/proofs.md, Lemma M). The lower envelope of 0, P_1, ..., P_k gives the
spectrum partition. This script takes the explicit chain of Lemma K,

    P_j(s) = -(s + R_j)(s - T_j)(s - 3j)(s - 3j - 1),
    R_j = r + (m_j - th_j)/2,  T_j = r - (m_j + th_j)/2,  m_j = 6j + 1,
    th_1 = 0,  th_{j+1} = th_j + 6/(j + 1),

(the four roots add up to 0, so there is no cubic term) and computes the lower envelope exactly:
all candidate points are roots of P_j (rational) or of P_j - P_i (roots of a quadratic, enclosed in
rational intervals), and between two neighbouring candidates the lowest function is found by exact
evaluation at a rational point. It checks that the envelope has 3k + 2 parts and that every change
is at a simple root. Only Fractions and whole numbers are used.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json


def chain(k, r):
    cols, th = [], Q(0)
    for j in range(1, k + 1):
        m = 6*j + 1
        cols.append((-(r + (m - th)/2), Q(3*j), Q(3*j + 1), r - (m + th)/2))
        th += Q(6, j + 1)
    return cols


def value(roots, s):
    v = Q(-1)
    for x in roots:
        v *= (s - x)
    return v


def quadratic(roots):
    """Coefficients (a, b, c) of P(s) + s^4 = a s^2 + b s + c (the roots add up to 0)."""
    r1, r2, r3, r4 = roots
    assert r1 + r2 + r3 + r4 == 0
    e2 = r1*r2 + r1*r3 + r1*r4 + r2*r3 + r2*r4 + r3*r4
    e3 = r1*r2*r3 + r1*r2*r4 + r1*r3*r4 + r2*r3*r4
    return -e2, e3, -r1*r2*r3*r4


def sqrt_bounds(x, bits=160):
    """Rationals lo <= sqrt(x) <= hi for a rational x > 0, hi - lo <= 2^-bits."""
    n = x.numerator*x.denominator << (2*bits)
    lo = isqrt(n)
    hi = lo if lo*lo == n else lo + 1
    return Q(lo, x.denominator << bits), Q(hi, x.denominator << bits)


def envelope(cols):
    cands = []                                   # (lo, hi, description)
    for j, roots in enumerate(cols, 1):
        assert len(set(roots)) == 4
        cands += [(x, x, (0, j)) for x in roots]
    quads = [quadratic(c) for c in cols]
    for i in range(len(cols)):
        for j in range(i + 1, len(cols)):
            a, b, c = (quads[j][n] - quads[i][n] for n in range(3))
            if a == 0:                           # the difference is a line
                assert b != 0
                cands.append((-c/b, -c/b, (i + 1, j + 1)))
                continue
            disc = b*b - 4*a*c
            if disc > 0:                         # two simple real roots
                lo, hi = sqrt_bounds(disc)
                for sgn in (1, -1):
                    x1, x2 = (-b + sgn*lo)/(2*a), (-b + sgn*hi)/(2*a)
                    cands.append((min(x1, x2), max(x1, x2), (i + 1, j + 1)))
            else:
                assert disc < 0
    cands.sort()
    for (l1, h1, _), (l2, h2, _) in zip(cands, cands[1:]):
        assert h1 < l2, 'two candidate points are not separated'
    pts = [cands[0][0] - 1] + [(a[1] + b[0])/2 for a, b in zip(cands, cands[1:])] + [cands[-1][1] + 1]
    word = []
    for s in pts:
        vals = [Q(0)] + [value(c, s) for c in cols]
        low = min(vals)
        assert vals.count(low) == 1
        j = vals.index(low)
        if not word or word[-1] != j:
            word.append(j)
    return word


def verify(kmax=8):
    rows = []
    for k in range(1, kmax + 1):
        expected = list(range(k, 0, -1)) + [x for j in range(1, k + 1) for x in (0, j)] + [0, k]
        for r in (50, 100, 200, 500, 1000, 2000, 5000, 10000, 100000):
            word = envelope(chain(k, Q(r)))
            if word == expected:
                break
        else:
            raise AssertionError(f'no r found for k = {k}: {word}')
        assert len(word) == 3*k + 2
        rows.append(dict(k=k, r=r, parts=len(word), word=''.join('c' if j == 0 else f'[{j}]' for j in word),
                         maps=2*k + 4, transitions=2*len(word)))
    return rows


if __name__ == '__main__':
    rows = verify()
    out = Path(__file__).resolve().parents[3]/'research/2026-11-15-deeper'
    (out/'chain-model.json').write_text(json.dumps(rows, indent=1) + '\n')
    for row in rows:
        print(f"k = {row['k']}: r = {row['r']}, {row['parts']} parts = 3k + 2, word {row['word']}; "
              f"{row['maps']} maps, {row['transitions']} transitions")
    print('PASS: the chain has 3k + 2 parts with simple changes for k = 1..' + str(len(rows)))
