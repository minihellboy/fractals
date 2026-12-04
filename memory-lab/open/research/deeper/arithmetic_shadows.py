#!/usr/bin/env python3
"""Numerical checks for Part V of the proof note (local profiles and arithmetic projections).

Standard library only.  Run:  python3 scripts/research/shadows/arithmetic_shadows.py

1. Digit sets in a number field.  D = {a_0 + a_1 t + ... + a_{n-1} t^{n-1} : 0 <= a_i < M} for an
   algebraic number t of degree n.  For the Cantor set A with digits D and ratio rho, the shadows
   of A x A in the directions x, y, x + y, x + t y are A, A, A + A, A + tA, with the digit sets
   D, D, D + D, D + tD.  The script counts the digit sets exactly (coefficient vectors, reduced
   with the minimal polynomial), finds the least gap, and prints
       the ratios log|D + D| / log|D| and log|D + tD| / log|D|   (they must tend to 1), and
       the largest b such that rho = |D|^(-1/b) gives strong separation   (it must tend to 1).
2. The same for two transcendental numbers, with digits of degree below d.  Here the vectors are
   different numbers, and the ratio log|D + tD| / log|D| tends to (d + 1)/d.
3. Finite sets G in {0,..,3}^2: the largest value of
       log|{x - y}| / log max(|{x}|, |{y}|, |{x + y}|).
   The set of Ruzsa (all pairs of different elements of {0, 1, 3}) gives log 6 / log 3.
"""
from decimal import Decimal as Dec, getcontext
from fractions import Fraction
from itertools import product
from math import log

getcontext().prec = 80
PI = Dec('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899')
E = Dec('2.71828182845904523536028747135266249775724709369995957496696762772407663035354759')


def shift(vec, minpoly):
    """Multiply the element sum vec[i] t^i by t.  minpoly = (c_0, ..., c_n), sum c_i t^i = 0."""
    n = len(minpoly) - 1
    top = vec[-1]
    out = [Fraction(0)] + list(vec[:-1])
    for i in range(n):
        out[i] -= top * Fraction(minpoly[i], minpoly[n])
    return tuple(out)


def measure(vectors, powers):
    """Number of elements, diameter and least gap of a set of coefficient vectors."""
    values = sorted(sum(Dec(c.numerator) / Dec(c.denominator) * p for c, p in zip(v, powers)) for v in vectors)
    gap = min(b - a for a, b in zip(values, values[1:]))
    return len(values), values[-1] - values[0], gap


def report(name, sets, powers):
    rho_max = None
    sizes = []
    for vectors in sets:
        size, diam, gap = measure(vectors, powers)
        sizes.append(size)
        r = gap / (gap + diam)          # strong separation  <=>  rho * diam / (1 - rho) < gap
        rho_max = r if rho_max is None else min(rho_max, r)
    b_max = log(sizes[0]) / -float(rho_max.ln())
    print(f'{name:22s} |D|={sizes[0]:6d} |D+D|={sizes[1]:7d} |D+tD|={sizes[2]:7d}  '
          f'ratios {log(sizes[1]) / log(sizes[0]):.3f} {log(sizes[2]) / log(sizes[0]):.3f}  largest b {b_max:.3f}')


def algebraic(name, minpoly, t, M):
    n = len(minpoly) - 1
    powers = [t ** i for i in range(n)]
    D = [tuple(Fraction(a) for a in digits) for digits in product(range(M), repeat=n)]
    tD = [shift(v, minpoly) for v in D]
    DD = {tuple(x + y for x, y in zip(u, v)) for u in D for v in D} if M ** n <= 300 else \
         {tuple(Fraction(a) for a in digits) for digits in product(range(2 * M - 1), repeat=n)}
    DtD = {tuple(x + y for x, y in zip(u, v)) for u in D for v in tD}
    report(f'{name} M={M}', (set(D), DD, DtD), powers)


def transcendental(name, t, d, M):
    powers = [t ** i for i in range(d + 1)]
    frac = lambda digits: tuple(Fraction(a) for a in digits)
    D = {frac(digits + (0,)) for digits in product(range(M), repeat=d)}
    DD = {frac(digits + (0,)) for digits in product(range(2 * M - 1), repeat=d)}
    DtD = {frac(digits) for digits in product(range(M), *[range(2 * M - 1)] * (d - 1), range(M))}
    report(f'{name} d={d} M={M}', (D, DD, DtD), powers)


def finite_sets(side=4):
    cells = [(x, y) for x in range(side) for y in range(side)]
    best, best_set = 0.0, None
    for mask in range(1, 1 << len(cells)):
        G = [c for i, c in enumerate(cells) if mask >> i & 1]
        small = max(len({x for x, y in G}), len({y for x, y in G}), len({x + y for x, y in G}))
        if small < 2:
            continue
        value = log(len({x - y for x, y in G})) / log(small)
        if value > best + 1e-12:
            best, best_set = value, G
    return best, best_set


def main():
    print('1. Algebraic t.  Ratios must tend to 1, and the largest b must tend to 1.')
    two = Dec(2)
    for M in (4, 16, 64):
        algebraic('sqrt 2', (-2, 0, 1), two.sqrt(), M)
    for M in (4, 16, 64):
        algebraic('golden ratio', (-1, -1, 1), (1 + Dec(5).sqrt()) / 2, M)
    for M in (4, 16, 64):
        algebraic('1/sqrt 2', (-1, 0, 2), 1 / two.sqrt(), M)
    cube = Dec(2) ** (Dec(1) / Dec(3))
    for M in (4, 8, 16):
        algebraic('cube root of 2', (-2, 0, 0, 1), cube, M)
    print()
    print('2. Transcendental t, digits of degree below d.  Second ratio tends to (d + 1)/d;')
    print('   the largest b stays below d/(d + 1).')
    for name, t in (('pi', PI), ('e', E)):
        for d, M in ((2, 8), (2, 32), (3, 6), (3, 12), (4, 5), (4, 8)):
            transcendental(name, t, d, M)
    print()
    print('3. Finite sets in {0,..,3}^2.')
    best, G = finite_sets()
    print(f'largest value {best:.4f}; log 6 / log 3 = {log(6) / log(3):.4f}')
    print(f'one best set: {G}')


if __name__ == '__main__':
    main()
