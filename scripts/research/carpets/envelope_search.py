#!/usr/bin/env python3
"""A numerical test of Proposition E of research/2026-11-15-deeper/proofs.md.

The model: the lower envelope of Z(s) = s^4 and k polynomials Q_1, ..., Q_k of degree 2 or less.
(The functions 0, M_1, ..., M_k of Lemma M become these after the addition of s^4 - a s^3 and a
translation of s.)  Proposition E says that the envelope has at most 3k + 2 parts.

This script does not prove anything.  It counts the parts for
  1. the configuration of Lemma K (it must give exactly 3k + 2),
  2. random sets of quadratics of three kinds,
  3. random changes of the best sets found, and of the configuration of Lemma K,
and prints the largest number found for each k.  It uses floating-point numbers and only the
standard library.  Run:  python scripts/research/carpets/envelope_search.py [seed]
The stored result is research/2026-11-15-deeper/envelope-search.txt.
"""
import itertools
import random
import sys


def value(p, s):  # p = coefficients, highest degree first
    v = 0.0
    for c in p:
        v = v * s + c
    return v


def real_roots(p):
    """Real roots of a polynomial, by the roots of its derivative and bisection."""
    p = list(p)
    while p and abs(p[0]) < 1e-300:
        p.pop(0)
    n = len(p) - 1
    if n <= 0:
        return []
    if n == 1:
        return [-p[1] / p[0]]
    bound = 1 + max(abs(c / p[0]) for c in p[1:])
    cuts = [-bound] + sorted(real_roots([c * (n - i) for i, c in enumerate(p[:-1])])) + [bound]
    roots = []
    for lo, hi in zip(cuts, cuts[1:]):
        flo, fhi = value(p, lo), value(p, hi)
        if flo == 0:
            roots.append(lo)
        elif flo * fhi < 0:
            for _ in range(200):
                mid = (lo + hi) / 2
                if mid in (lo, hi):
                    break
                fm = value(p, mid)
                if flo * fm <= 0:
                    hi = mid
                else:
                    lo, flo = mid, fm
            roots.append((lo + hi) / 2)
    return roots


def parts(quadratics):
    """Number of parts of the lower envelope of s^4 and the quadratics, and its word."""
    curves = [[1.0, 0, 0, 0, 0]] + [[0.0, 0.0, *q] for q in quadratics]
    points = []
    for f, g in itertools.combinations(curves, 2):
        points += real_roots([x - y for x, y in zip(f, g)])
    points.sort()
    if not points:
        return 1, '?'
    width = max(1.0, points[-1] - points[0])
    samples = [points[0] - 1] + [(x + y) / 2 for x, y in zip(points, points[1:]) if y - x > 1e-9 * width] + [points[-1] + 1]
    word = []
    for s in samples:
        values = [value(c, s) for c in curves]
        lowest = min(range(len(curves)), key=values.__getitem__)
        if not word or word[-1] != lowest:
            word.append(lowest)
    return len(word), ' '.join('Z' if x == 0 else str(x) for x in word)


def from_roots(r):  # the quadratic Q with s^4 - Q(s) = (s - r1)(s - r2)(s - r3)(s - r4); the roots add up to 0
    e2 = sum(x * y for x, y in itertools.combinations(r, 2))
    e3 = sum(x * y * z for x, y, z in itertools.combinations(r, 3))
    return [-e2, e3, -r[0] * r[1] * r[2] * r[3]]


def lemma_k(k, r=400.0):
    out, theta = [], 0.0
    for j in range(1, k + 1):
        m = 6 * j + 1
        out.append(from_roots([-(r + (m - theta) / 2), r - (m + theta) / 2, 3.0 * j, 3.0 * j + 1]))
        theta += 6 / (j + 1)
    return out


def random_set(k, rng):
    kind, out = rng.randrange(3), []
    for _ in range(k):
        if kind == 0:  # four real roots that add up to 0
            r = [rng.uniform(-10, 10) for _ in range(3)]
            out.append(from_roots(r + [-sum(r)]))
        elif kind == 1:  # two lobes at a small scale, two roots far away, as in Lemma K
            x, w, far = rng.uniform(-10, 10), rng.uniform(.1, 3), rng.uniform(20, 400)
            out.append(from_roots([x, x + w, far, -far - 2 * x - w]))
        else:  # any quadratic
            out.append([rng.uniform(-30, 30), rng.uniform(-60, 60), rng.uniform(-80, 80)])
    return out


def climb(start, steps, rng):
    best, count = start, parts(start)[0]
    for _ in range(steps):
        size = rng.choice([.2, .05, .01, .002])
        trial = [[v * (1 + rng.gauss(0, size)) + rng.gauss(0, size) for v in q] for q in best]
        n = parts(trial)[0]
        if n >= count:
            best, count = trial, n
    return best, count


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261203)
    print('k  bound 3k+2  Lemma K  random sets  after changes  changes of Lemma K  word of the best')
    ok = True
    for k in range(1, 7):
        exact = parts(lemma_k(k))[0]
        best, count = None, 0
        for _ in range(20000):
            q = random_set(k, rng)
            n = parts(q)[0]
            if n > count:
                best, count = q, n
        improved, count2 = climb(best, 10000, rng)
        _, count3 = climb(lemma_k(k), 10000, rng)
        top = max(exact, count, count2, count3)
        ok = ok and exact == 3 * k + 2 and top <= 3 * k + 2
        print(f'{k}  {3 * k + 2:10d}  {exact:7d}  {count:11d}  {count2:13d}  {count3:18d}  {parts(improved)[1]}')
    print('No envelope with more than 3k + 2 parts was found.' if ok else 'CHECK: a count is not as expected.')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
