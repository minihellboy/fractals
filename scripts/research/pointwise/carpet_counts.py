#!/usr/bin/env python3
"""Idea 5. Exact two-scale counts at a point of a Bedford-McMullen carpet.

Carpet: m columns, n rows (m < n), a set of chosen cells (column, row). gamma = log m / log n.
A piece of level l: the first l (column, row) digits and the column digits up to L(l) = ceil(l / gamma);
its size is about n^(-l) in both directions.

For a point x, a window radius R = n^(-l) and a cell level l2 > l, this script counts exactly the
pieces of level l2 that meet the closed ball of radius R about x (max metric), with integer and
fraction arithmetic. It compares the count with the product formula for the piece of x:
    l2 >= L(l):  prod_{l < p <= L(l)} C(i_p) * N^(l2 - L(l)) * M^(L(l2) - l2)
    l2 <  L(l):  prod_{l < p <= l2}  C(i_p) * M^(L(l2) - L(l))
(C(i) = number of chosen cells in column i, N = number of chosen cells, M = number of used columns).
Research note, Theorem 5: for points without long runs in the column digits the ratio stays
bounded, so the product formula gives the pointwise Assouad spectrum. At a point on a column
edge the ball also sees the piece of the neighbour column, and the ratio can grow.
"""
import math
import random
import sys
from fractions import Fraction


def count_le(X, sets, b):
    """Number of digit strings d_1..d_P with d_p in sets[p] and value <= X (base b)."""
    P = len(sets)
    suf = [1] * (P + 1)
    for p in range(P - 1, -1, -1):
        suf[p] = suf[p + 1] * len(sets[p])
    if X < 0:
        return 0
    if X >= b ** P - 1:
        return suf[0]
    total = 0
    for p in range(P):
        dp = (X // b ** (P - 1 - p)) % b
        total += sum(1 for a in sets[p] if a < dp) * suf[p + 1]
        if dp not in sets[p]:
            return total
    return total + 1


def count_meet(lo, hi, sets, b):
    """Number of strings whose interval [v, v+1] / b^P meets [lo, hi]."""
    P = len(sets)
    return count_le(math.floor(hi * b ** P), sets, b) - count_le(math.ceil(lo * b ** P) - 2, sets, b)


class Carpet:
    def __init__(self, m, n, cells):
        self.m, self.n, self.cells = m, n, cells
        self.gamma = math.log(m) / math.log(n)
        self.cols = sorted({i for i, _ in cells})
        self.rows_of = {i: sorted(j for (a, j) in cells if a == i) for i in self.cols}
        self.C = {i: len(self.rows_of[i]) for i in self.cols}
        self.N, self.M = len(cells), len(self.cols)

    def L(self, l):
        return math.ceil(l / self.gamma - 1e-12)

    def symbolic(self, coldigits, l, l2):
        L, L2 = self.L(l), self.L(l2)
        if l2 >= L:
            v = self.N ** (l2 - L) * self.M ** (L2 - l2)
            for p in range(l, L):
                v *= self.C[coldigits[p]]
        else:
            v = self.M ** (L2 - L)
            for p in range(l, l2):
                v *= self.C[coldigits[p]]
        return v

    def ball(self, tx, ty, l, l2):
        """Exact number of pieces of level l2 that meet the closed ball of radius n^(-l)."""
        m, n = self.m, self.n
        R = Fraction(1, n ** l)
        L2 = self.L(l2)
        xlo, xhi, ylo, yhi = tx - R, tx + R, ty - R, ty + R
        total = 0
        stack = [((), 0)]
        while stack:
            c, v = stack.pop()
            p = len(c)
            if p == l2:
                W = count_meet(ylo, yhi, [self.rows_of[i] for i in c], n)
                if W:
                    S = count_meet(xlo * m ** l2 - v, xhi * m ** l2 - v, [self.cols] * (L2 - l2), m)
                    total += W * S
                continue
            for i in self.cols:
                v2 = v * m + i
                if Fraction(v2, m ** (p + 1)) <= xhi and Fraction(v2 + 1, m ** (p + 1)) >= xlo:
                    stack.append((c + (i,), v2))
        return total


def point(carpet, digits):
    tx = sum(Fraction(i, carpet.m ** (p + 1)) for p, (i, _) in enumerate(digits))
    ty = sum(Fraction(j, carpet.n ** (p + 1)) for p, (_, j) in enumerate(digits))
    return tx, ty


def table(carpet, digits, pairs, label):
    tx, ty = point(carpet, digits)
    cold = [i for i, _ in digits]
    ratios = []
    for l, l2 in pairs:
        b = carpet.ball(tx, ty, l, l2); s = carpet.symbolic(cold, l, l2)
        ratios.append(b / s)
    print(f"  {label}: ratio ball / formula, least {min(ratios):.3f}, largest {max(ratios):.3f}")
    return ratios


def main():
    rng = random.Random(7)
    pairs = [(l, l2) for l in range(2, 8) for l2 in range(l + 2, 17, 2)]
    A = Carpet(2, 3, [(0, 0), (0, 2), (1, 1)])
    print(f"carpet A: columns 2, rows 3, cells {A.cells}, gamma = {A.gamma:.4f}")
    for t in range(6):
        digits = [rng.choice(A.cells) for _ in range(60)]
        table(A, digits, pairs, f"random point {t + 1}")
    B = Carpet(2, 3, [(0, 0), (0, 1), (1, 0)])
    print(f"carpet B: columns 2, rows 3, cells {B.cells}")
    for t in range(4):
        digits = [rng.choice(B.cells) for _ in range(60)]
        table(B, digits, pairs, f"random point {t + 1}")
    # the point (1/2, 0) from the left: column digits 0 1 1 1 ..., row digits 0 0 0 ...
    edge = [(0, 0)] + [(1, 0)] * 59
    tx, ty = point(B, edge)
    cold = [i for i, _ in edge]
    neigh = [1] + [0] * 59
    print("  point on a column edge (column digits 0 1 1 1 ...): its neighbour column has digits 1 0 0 0 ...")
    for l, l2 in ((2, 8), (3, 10), (4, 12), (5, 14), (6, 16)):
        b = B.ball(tx, ty, l, l2)
        print(f"    l = {l}, l2 = {l2}: ball {b}, formula for x {B.symbolic(cold, l, l2)}, "
              f"formula for the neighbour {B.symbolic(neigh, l, l2)}")


if __name__ == "__main__":
    sys.exit(main())
