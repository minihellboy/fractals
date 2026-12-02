"""Corners (points where the Assouad spectrum has no first derivative) of Gatzouras-Lalley carpets.

Run:  uv run --with mpmath --with numpy python scripts/research/carpets/corners.py

Paper (Corollary D (i)): the corners are exactly the homogeneous parts of the spectrum partition, and
their number is at most (number of columns) - 1.

Sharper count in terms of the number N of maps (short argument, not in the paper):
  * a column that is active on a part has psi_j < 0 there, so s_j > t_min > 0, so it has >= 2 maps;
  * at least one column has s_j <= t_min and is never active;
  * a homogeneous column is a line, so it is active on at most one part.
  Hence k corners need N >= 2k + 1:   corners <= floor((N - 1) / 2).

Part 1 builds carpets with exactly floor((N - 1) / 2) corners: k columns with two equal maps each, whose
lines psi_j are tangent lines of y = -(1 - t)^2 at points p_1 < ... < p_k, and one more column.
Part 2 is a random search that looks for a carpet with more corners than the bound (none is expected).
"""
import json
import math
import os
import random
import sys

import mpmath
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gl import Carpet, check_transitions  # noqa: E402
from radial import to_carpet, from_logs  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))


def tangent_carpet(k, extra_map=False):
    """k live columns, 2 equal maps each. Line j: slope kappa_j = 2 (1 - p_j), value 0 at s_j,
    intercept -(1 - p_j^2) = -log 2 / A_j. Changes of column at t = (p_j + p_{j+1}) / 2."""
    p = [0.05 + 0.4 * (j + 0.5) / k for j in range(k)]
    kappas = [np.array([2 * (1 - pj)] * 2) for pj in p]
    logA = [math.log(math.log(2) / (1 - pj * pj)) for pj in p]
    fb = (p[0] + p[1]) / 2 if k > 1 else None
    return to_carpet(kappas, logA, first_break_t=fb, tmin_frac=0.6, dead_maps=2 if extra_map else 1)


def part1(kmax=8, digits=10):
    out = []
    for N in range(3, 2 * kmax + 2):
        k = (N - 1) // 2
        logs = tangent_carpet(k, extra_map=(N % 2 == 0))
        cols = from_logs(logs, digits)           # decimal strings: this rounded carpet is the example
        C = Carpet(cols, dps=50)
        rows = check_transitions(C)
        corners = [r for r in rows if r["order"] == "1"]
        ok = (C.nmaps == N and len(corners) == k and len(rows) == k
              and all(abs(r["jump1"] - r["jump1_predicted"]) < 1e-25 and r["err1"] < 1e-25 for r in rows))
        minjump = min(abs(r["jump1"]) for r in rows)
        print(f"N={N:2d} maps, {C.ncols} columns: corners={len(corners)} (bound floor((N-1)/2)={k}) "
              f"{'OK' if ok else 'FAIL'}  smallest jump of the derivative={mpmath.nstr(minjump, 5)}  "
              f"max error={mpmath.nstr(max(r['err1'] for r in rows), 2)}", flush=True)
        out.append(dict(N=N, columns=C.ncols, corners=len(corners), bound=k, ok=bool(ok), carpet=cols,
                        dim_box=mpmath.nstr(C.dim_box, 15), dim_assouad=mpmath.nstr(C.dim_assouad, 15),
                        transitions=[dict(theta=mpmath.nstr(r["theta"], 15), order=r["order"],
                                          jump_first_derivative=mpmath.nstr(r["jump1"], 12),
                                          predicted_jump=mpmath.nstr(r["jump1_predicted"], 12),
                                          error=mpmath.nstr(r["err1"], 3)) for r in rows]))
    return out


def random_carpet(rng, N):
    """random carpet with N maps; most columns homogeneous"""
    sizes = []
    rem = N
    while rem > 0:
        n = min(rem, rng.choice([1, 2, 2, 2, 3, 4]))
        sizes.append(n)
        rem -= n
    c = len(sizes)
    w = [rng.random() + 0.05 for _ in range(c + 1)]
    tot = sum(w)
    cols = []
    for j, n in enumerate(sizes):
        a = w[j] / tot
        if rng.random() < 0.75:
            b = a * 10 ** (-rng.uniform(0.02, rng.choice([0.5, 1.5, 4])))
            b = min(b, 0.999 / n)
            bs = [b] * n
        else:
            bs = [a * 10 ** (-rng.uniform(0.02, 3)) for _ in range(n)]
            sb = sum(bs)
            if sb > 1:
                bs = [x / sb * 0.999 for x in bs]
        cols.append((a, bs))
    return cols


def part2(samples=4000, seed=7):
    rng = random.Random(seed)
    out = []
    for N in range(3, 12):
        best, hist, over = 0, {}, 0
        best_cols = None
        for _ in range(samples):
            cols = random_carpet(rng, N)
            C = Carpet(cols, ctx="float")
            _, corners, _ = C.count()
            hist[corners] = hist.get(corners, 0) + 1
            if corners > best:
                best, best_cols = corners, cols
            if corners > (N - 1) // 2:
                over += 1
        print(f"random search N={N:2d}: most corners found={best} (bound {(N - 1) // 2}); histogram {dict(sorted(hist.items()))}; "
              f"above the bound: {over}", flush=True)
        out.append(dict(N=N, samples=samples, most_corners=best, bound=(N - 1) // 2, histogram=hist,
                        above_bound=over, example=best_cols))
    return out


if __name__ == "__main__":
    res = dict(construction=part1(), random_search=part2())
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    with open(os.path.join(HERE, "results", "corners.json"), "w") as fh:
        json.dump(res, fh, indent=1)
