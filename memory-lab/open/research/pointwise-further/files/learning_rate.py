#!/usr/bin/env python3
"""Idea 1. The best error of a local mean on an evenly spread design, and the crossing formula.

The set: the segment [0,1] x {0} and the segments [0,1] x {n^(-p)}, n = 1, 2, ...
The design at the cell size r = 2^(-u): the grid points (i r, j r) whose cell meets the set.
The function: f(y) = |y - x|^alpha (max metric), the worst case of the Hoelder class at x.
The estimator: the mean of the noisy values in the window of radius h about x.
Its mean squared error is bias(h)^2 + sigma^2 / N(h). We take the least value over h.

Prediction (research note, Theorem 1): error = 2^(-u Lambda), Lambda = sup_theta min(2 alpha theta, G(theta)),
with G(theta) = min(2 - 2 theta, 1 - theta + 1/(p+1)) at the point x = (1/2, 0):
  Lambda = 2 alpha / (1 + alpha)                          for alpha <= 1/p   (rate of the plane)
  Lambda = 2 alpha (p + 2) / ((p + 1) (2 alpha + 1))      for alpha >= 1/p
At a point of an isolated segment, Lambda = 2 alpha / (2 alpha + 1) (rate of a line).
"""
import sys
import numpy as np


def rows(u, p):
    """Occupied rows j (heights j r) of the design at the cell size 2^(-u)."""
    nmax = int((2.0 ** (u + 1)) ** (1.0 / p)) + 2
    n = np.arange(1, nmax + 1, dtype=np.float64)
    j = np.rint(n ** (-p) * 2.0 ** u).astype(np.int64)
    return np.unique(np.concatenate([[0], j]))


def best_risk(u, p, alpha, isolated=False):
    """Least mean squared error of the local mean at x = (1/2, 0), over all window radii."""
    H = np.arange(1, 2 ** (u - 1) + 1, dtype=np.int64)          # radius h = H r, up to 1/2
    Hf = H.astype(np.float64)
    P = np.concatenate([[0.0], np.cumsum(Hf ** alpha)])         # P[k] = sum_{a<=k} a^alpha
    js = np.array([0]) if isolated else rows(u, p)
    js = js[js <= H[-1]]
    # per row j: count 2H+1, sum of max(|a|, j)^alpha over |a| <= H  =  (2j+1) j^alpha + 2 (P[H] - P[j])
    cnt = np.zeros(len(H)); tot = np.zeros(len(H))
    order = np.searchsorted(js, H, side="right")                # rows with j <= H
    rowconst = (2 * js + 1) * js.astype(np.float64) ** alpha - 2 * P[js]
    crow = np.concatenate([[0.0], np.cumsum(rowconst)])
    cnt = order * (2 * Hf + 1)
    tot = crow[order] + order * 2 * P[H]
    bias = tot / cnt * 2.0 ** (-u * alpha)
    mse = bias ** 2 + 1.0 / cnt
    k = int(np.argmin(mse))
    return mse[k], H[k] * 2.0 ** (-u), cnt[k]


def predicted(p, alpha, isolated=False):
    if isolated:
        return 2 * alpha / (2 * alpha + 1)
    if alpha <= 1.0 / p:
        return 2 * alpha / (1 + alpha)
    return 2 * alpha * (p + 2) / ((p + 1) * (2 * alpha + 1))


def monte_carlo(u, p, alpha, trials, rng):
    """Check the error formula with real noise at one size."""
    mse, h, N = best_risk(u, p, alpha)
    N = int(N)
    bias2 = mse - 1.0 / N
    est = np.sqrt(bias2) + rng.standard_normal((trials, N)).mean(axis=1)
    return mse, float(np.mean(est ** 2))


def main():
    us = [12, 14, 16, 18, 20, 22]
    print("local slope of -log2(error) between sizes u; last column: prediction")
    for p in (1, 2):
        for alpha in (0.25, 0.5, 1.0, 2.0):
            r = [best_risk(u, p, alpha)[0] for u in us]
            sl = [(-np.log2(r[i + 1]) + np.log2(r[i])) / (us[i + 1] - us[i]) for i in range(len(us) - 1)]
            print(f"p={p} alpha={alpha:<5} bottom point  " + " ".join(f"{s:.3f}" for s in sl)
                  + f"   | {predicted(p, alpha):.3f}")
    for alpha in (0.25, 0.5, 1.0, 2.0):
        r = [best_risk(u, 1, alpha, isolated=True)[0] for u in us]
        sl = [(-np.log2(r[i + 1]) + np.log2(r[i])) / (us[i + 1] - us[i]) for i in range(len(us) - 1)]
        print(f"     alpha={alpha:<5} single segment " + " ".join(f"{s:.3f}" for s in sl)
              + f"   | {predicted(1, alpha, True):.3f}")
    rng = np.random.default_rng(1)
    for alpha in (0.5, 1.0):
        a, b = monte_carlo(10, 1, alpha, 4000, rng)
        print(f"Monte Carlo u=10 p=1 alpha={alpha}: formula {a:.3e}, simulated {b:.3e}")


if __name__ == "__main__":
    sys.exit(main())
