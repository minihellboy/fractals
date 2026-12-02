"""A second description of the spectrum partition, used for the search.

Fact 1 (rays through the origin). Write x > 0 and look for the point where the line y = -x t meets the
graph of psi_j. Since psi_j(t) = log(sum_i b_i^t) / log a_j, this is the solution t = t_j(x) of
        sum_{i in column j} (a_j^x b_i)^t = 1.
The point (t, -x t) lies below every graph exactly when t > max_j t_j(x). So on the ray of slope -x the
lower envelope g = min_j psi_j is given by the column with the largest t_j(x). The parts of the spectrum
partition are the maximal intervals of x on which one column is the largest. (x -> 0 is t -> t_max;
x -> infinity is t -> 0.)

Fact 2 (scale freedom). Write a_j = exp(-A_j), b_i = exp(-A_j kappa_i). Then
        t_j(x) = u_j(x) / A_j,   where  sum_i exp(-(kappa_i + x) u_j) = 1.
u_j depends on the kappa_i of the column only. So in log scale each column is a fixed curve
log u_j(x), moved down by the free constant log A_j.
Replacing every a and b by a^c and b^c divides every t by c and keeps the partition. Replacing every b
by b^c (a fixed) also keeps it up to a change of variable. So the conditions sum a <= 1, sum b <= 1 and
b < a do not restrict the partition: take c large. Only the kappa_i (any positive numbers, up to one
common factor) and the shifts log A_j matter.

Fact 3 (the lower end). A column with s_j <= t_min is never active, and there is always one. One extra
column with a single map moves t_min to any value in (0, t*) without changing the other psi_j. So the
largest count for N maps is the largest count for "live" columns with N - 1 maps in total, each with at
least 2 maps, on the whole range x in (0, infinity).

This file works with numpy floats. Every carpet it proposes is checked again by gl.py with mpmath.
"""
import math

import numpy as np


def log_u(kappa, xg, iters=30, newton=3):
    """kappa: (M, n) positive. xg: (G,) positive. Returns (log u, mean), each of shape (M, G), where
    sum_i exp(-(kappa_i + x) u) = 1 and mean = sum_i kappa_i exp(-(kappa_i + x) u) is the slope
    psi_j'(t) at the point of the graph on the ray of slope -x.
    Bisection in log u, then Newton steps. For n = 1 the column is dead: returns -inf."""
    M, n = kappa.shape
    if n == 1:
        return np.full((M, len(xg)), -np.inf), np.repeat(kappa, len(xg), axis=1)
    lam = kappa[:, None, :] + xg[None, :, None]            # (M, G, n)
    lo = np.log(math.log(n) / lam.max(-1))
    hi = np.log(math.log(n) / lam.min(-1))
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        f = np.exp(-lam * np.exp(mid)[..., None]).sum(-1) - 1.0     # decreasing in u
        pos = f > 0
        lo = np.where(pos, mid, lo)
        hi = np.where(pos, hi, mid)
    u = np.exp(0.5 * (lo + hi))
    for _ in range(newton):
        e = np.exp(-lam * u[..., None])
        u = u + (e.sum(-1) - 1.0) / (lam * e).sum(-1)
    e = np.exp(-lam * u[..., None])
    mean = (kappa[:, None, :] * e).sum(-1) / e.sum(-1)
    return np.log(u), mean


def xgrid(kmin=1.0, kmax=1e3, per_decade=60, pad=4):
    return np.logspace(math.log10(kmin) - pad, math.log10(kmax) + pad,
                       int(per_decade * (math.log10(kmax / kmin) + 2 * pad)) + 1)


def envelope_runs(V):
    """V: (L, G) values of log u_j(x) - log A_j on the grid. Returns the list of active columns along x
    (from small x to large x), with repeats merged, and the grid indices where the column changes."""
    act = np.argmax(V, axis=0)
    ch = np.nonzero(np.diff(act))[0]
    runs = [int(act[0])] + [int(act[k + 1]) for k in ch]
    return runs, ch


def count_H(runs, hom):
    """Number of non-analytic points for a sequence of active columns: 1 for a homogeneous part, 2 for an
    inhomogeneous part (Corollary D of the paper; no tangential change of column)."""
    return sum(1 if hom[j] else 2 for j in runs)


def _solve_dec(F, lo=0.0, hi=1.0, steps=200):
    """root of a decreasing function with F(lo) > 0"""
    while F(hi) > 0:
        hi *= 2
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        if F(mid) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def to_carpet(kappas, logA, first_break_t=None, tmin_frac=0.6, margin=1.02,
              k0_list=(2.0, 5.0, 20.0, 100.0, 1e3, 1e4, 1e6, 1e9), dead_maps=1):
    """Build an honest carpet from scale-free data. Returns the columns as (log a, [log b ...]) (natural
    logarithms), the last column being the extra column with one map.

    kappas: list of 1-D arrays (one per live column); logA: list of shifts.
    Step 1: one common factor on the kappas, so that every kappa > 1 (b < a).
    Step 2: the extra column (width exp(-A0), one map of height exp(-A0 k0)). A0 and k0 are chosen so
            that t_min = tmin_frac * (smallest t at which the active column changes). The smallest k0 of
            k0_list that allows this is used.
    Step 3: every a and b is raised to a common power c, so that all the sums are <= 1.
    """
    kap = [np.asarray(k, float) for k in kappas]
    A = [math.exp(v) for v in logA]
    kmin = min(k.min() for k in kap)
    fac = max(1.0, 1.05 / kmin)
    kap = [k * fac for k in kap]
    beta = [a * k for a, k in zip(A, kap)]      # -log b

    def tmin_for(A0, k0):
        As = A + [A0]
        D = _solve_dec(lambda d: sum(math.exp(-a * d) for a in As) - 1)
        w = [math.exp(-a * D) for a in As]
        F = lambda t: w[-1] * dead_maps * math.exp(-A0 * k0 * t) + sum(wj * float(np.exp(-bj * t).sum()) for wj, bj in zip(w, beta)) - 1
        return _solve_dec(F), D

    Amid = math.exp(float(np.mean(np.log(A))))
    choice = None
    if first_break_t is None or not np.isfinite(first_break_t):
        choice = (Amid, k0_list[0])
    else:
        target = tmin_frac * first_break_t / fac      # the factor on the kappas divides every t by fac
        for k0 in k0_list:
            grid = [Amid * 10 ** e for e in np.linspace(-4, 4, 81)]
            vals = [tmin_for(a0, k0)[0] for a0 in grid]
            kbest = int(np.argmin(vals))
            if vals[kbest] > target:
                continue
            # t_min is above the target for A0 large (grid end); bisect between the minimum and the first
            # grid point to its right that is above the target
            r = kbest
            while r + 1 < len(grid) and vals[r] <= target:
                r += 1
            if vals[r] <= target:
                choice = (grid[kbest], k0)
                break
            lo, hi = math.log(grid[r - 1]), math.log(grid[r])
            for _ in range(100):
                mid = 0.5 * (lo + hi)
                if tmin_for(math.exp(mid), k0)[0] > target:
                    hi = mid
                else:
                    lo = mid
            choice = (math.exp(lo), k0)
            break
        if choice is None:
            raise ValueError("no extra column found that puts t_min below the first change of column")
    A0, k0 = choice
    tmin, D = tmin_for(A0, k0)
    c = D                                           # sum a^c <= 1 needs c >= D
    for bj in beta + [np.array([A0 * k0] * dead_maps)]:   # sum_i b_i^c <= 1 needs c >= s_j
        c = max(c, _solve_dec(lambda t, bj=bj: float(np.exp(-bj * t).sum()) - 1))
    c *= margin
    cols = [(-c * a, sorted(float(-c * b) for b in bj)) for a, bj in zip(A, beta)]
    cols.append((-c * A0, [-c * A0 * k0] * dead_maps))
    return cols


def from_logs(cols, digits=None):
    """(log a, [log b]) -> decimal strings 'a', ['b', ...] with `digits` significant digits (mpmath)."""
    import mpmath
    f = (lambda v: mpmath.nstr(mpmath.exp(mpmath.mpf(v)), digits)) if digits else (lambda v: repr(math.exp(v)))
    return [(f(a), [f(b) for b in bs]) for a, bs in cols]
