#!/usr/bin/env python3
"""Idea 2. One set, three slopes.

For the count N(R, r) (cells of size r that the set meets in the window of radius R about x):
  window slope      d log N / d log R   at a fixed cell size   (what neighbour-distance estimators measure)
  cell slope        d log N / d log(1/r) at a fixed window      (what box counting measures)
  tied exponent     log N / log(R / r)  with R = r^theta        (the pointwise Assouad spectrum)
Research note, Proposition 2: with G(theta) = (1 - theta) phi(theta),
  window slope = -G'(theta),   cell slope = G(theta) - theta G'(theta).

Set 1: the comb (segments at the heights 1/n and the segment at the height 0), x = (1/2, 0).
  G(theta) = min(2 - 2 theta, 3/2 - theta): window slope 1 | 2, cell slope 3/2 | 2 (theta below | above 1/2).
Set 2: the cusp {0 <= y <= t^a}, x = (0, 0).  G(theta) = 2 - (1 + a) theta for theta < 1/a:
  window slope 1 + a (more than the dimension 2 of the plane), cell slope 2.
"""
import sys
import numpy as np


def comb_rows(u):
    n = np.arange(1, 2 ** (u + 1) + 2, dtype=np.float64)
    return np.unique(np.concatenate([[0], np.rint(2.0 ** u / n).astype(np.int64)]))


def comb_count(u, v, rows=None):
    """N(R, r) for r = 2^(-u), R = 2^(-v) at the bottom point of the comb."""
    rows = comb_rows(u) if rows is None else rows
    H = 2 ** (u - v)
    return float(np.searchsorted(rows, H, side="right")) * (2 * H + 1)


def cusp_count(u, v, a):
    H = 2 ** (u - v)
    i = np.arange(0, H + 1, dtype=np.float64)
    return float(np.sum(np.floor((i * 2.0 ** (-u)) ** a * 2.0 ** u) + 1))


def lid_mle(dist_sorted, k):
    """Maximum likelihood estimate of the local dimension from the k nearest distances."""
    t = dist_sorted[:k]
    return (k - 1) / np.sum(np.log(t[-1] / t[:-1]))


def comb_points(u, v):
    rows = comb_rows(u); H = 2 ** (u - v)
    rows = rows[rows <= H]
    a = np.arange(-H, H + 1)
    d = np.maximum(np.abs(a)[None, :], rows[:, None]).ravel().astype(np.float64)
    d = d[d > 0]
    return np.sort(d) * 2.0 ** (-u)


def cusp_points(u, v, a):
    H = 2 ** (u - v); out = []
    for i in range(0, H + 1):
        top = int(np.floor((i * 2.0 ** (-u)) ** a * 2.0 ** u))
        j = np.arange(0, top + 1)
        out.append(np.maximum(i, j).astype(np.float64))
    d = np.concatenate(out); d = d[d > 0]
    return np.sort(d) * 2.0 ** (-u)


def main():
    u = 20; rows = comb_rows(u)
    print("comb, cell size 2^-20: window slope between R = 2^-v and 2^-(v-1)   (prediction: 2 for v > 10, 1 for v < 10)")
    for v in (16, 14, 12, 8, 6, 4):
        s = np.log2(comb_count(u, v - 1, rows) / comb_count(u, v, rows))
        print(f"  theta = {v / u:.2f}  window slope {s:.3f}")
    print("comb, window 2^-v: cell slope between r = 2^-u and 2^-(u+2)   (prediction: 2 for theta > 1/2, 1.5 for theta < 1/2)")
    for (v, uu) in ((12, 14), (12, 18), (6, 18), (4, 20), (3, 20)):
        s = np.log2(comb_count(uu + 2, v) / comb_count(uu, v)) / 2
        print(f"  theta = {v / uu:.2f}  cell slope {s:.3f}")
    print("comb, tied exponent G_u(theta) = log2 N / u at u = 22   (prediction min(2 - 2 theta, 1.5 - theta))")
    r22 = comb_rows(22)
    for v in (4, 8, 11, 14, 18):
        th = v / 22
        print(f"  theta = {th:.2f}  G = {np.log2(comb_count(22, v, r22)) / 22:.3f}   predicted {min(2 - 2 * th, 1.5 - th):.3f}")
    print("comb, neighbour-distance estimate (maximum likelihood) at x, cell size 2^-16, all points within R")
    d = comb_points(16, 3)
    for v in (13, 11, 6, 5, 4):
        k = int(np.searchsorted(d, 2.0 ** (-v), side="right"))
        print(f"  R = 2^-{v} (theta = {v / 16:.2f}), k = {k}: estimate {lid_mle(d, k):.3f}")
    a = 2.0
    print("cusp y <= t^2, cell size 2^-20: window slope (prediction 3 for theta < 1/2), cell slope (prediction 2)")
    for v in (3, 5, 7):
        ws = np.log2(cusp_count(20, v - 1, a) / cusp_count(20, v, a))
        cs = np.log2(cusp_count(22, v, a) / cusp_count(20, v, a)) / 2
        print(f"  theta = {v / 20:.2f}  window slope {ws:.3f}   cell slope {cs:.3f}")
    d = cusp_points(14, 1, a)
    for v in (4, 3, 2):
        k = int(np.searchsorted(d, 2.0 ** (-v), side="right"))
        print(f"  cusp, cell size 2^-14, R = 2^-{v}, k = {k}: neighbour-distance estimate {lid_mle(d, k):.3f}   (plane has dimension 2)")


if __name__ == "__main__":
    sys.exit(main())
