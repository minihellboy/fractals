"""Search for Gatzouras-Lalley carpets whose Assouad spectrum has many points of non-analyticity.

Run:  uv run --with mpmath --with numpy python scripts/research/carpets/search.py [--quick] [--only 2,3]
      (writes results/search_<sizes>.json; then run verify.py)

What is searched (see radial.py for the three facts used):
  * live columns of sizes n_1, ..., n_L (each >= 2), all inhomogeneous; one more column with one map is
    added afterwards, so the carpet has N = n_1 + ... + n_L + 1 maps;
  * parameters: the kappa_i of every live column (positive, log scale) and the shifts log A_j;
  * goal: the number of parts of the spectrum partition, m. The number of non-analytic points is 2m
    (Corollary D of the paper: two per inhomogeneous part, when no change of column is tangential).

Method: an evolution strategy on a log grid of x (the slope of the ray). For two live columns the best
shift is computed exactly from the extreme values of W = log u_1 - log u_2. For three or more it is part
of the genome. The fitness is (number of parts, number of slope coincidences, margin).
Counts from the grid are only a screen. verify.py recomputes every reported carpet with gl.py (mpmath).
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from radial import log_u, xgrid, to_carpet  # noqa: E402
from gl import Carpet  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
XG = xgrid(1.0, 1e4, 30, 4)          # x from 1e-4 to 1e8, 30 points per decade


def sign_changes(v, thr):
    s = np.sign(np.where(np.abs(v) > thr, v, 0.0))
    s = s[s != 0]
    return int(np.count_nonzero(np.diff(s))) if len(s) else 0


def best_level(w, thr=1e-9):
    """w = W on the grid. Returns (max number of solutions of W = level, a best level, width of the window
    of levels that give this number)."""
    d = np.diff(w)
    s = np.sign(np.where(np.abs(d) > 1e-13, d, 0.0))
    nz = np.nonzero(s)[0]
    if len(nz) == 0:
        return 0, float(w[0]), 0.0
    sn = s[nz]
    turn = nz[1:][sn[1:] != sn[:-1]]                 # grid index where the direction changes
    ext = np.concatenate(([w[0]], w[turn], [w[-1]]))
    vals = np.unique(ext)
    if len(vals) < 2:
        return 0, float(vals[0]), 0.0
    best = (0, float(vals[0]), 0.0)
    for lo, hi in zip(vals[:-1], vals[1:]):
        if hi - lo < thr:
            continue
        mid = 0.5 * (lo + hi)
        c = sign_changes(w - mid, 0.0)
        if (c, hi - lo) > (best[0], best[2]):
            best = (c, float(mid), float(hi - lo))
    return best


def evaluate(kaps, shifts):
    """kaps: list of arrays (M, n_j). shifts: (M, L). Returns dict of arrays over the M samples."""
    L = len(kaps)
    M = kaps[0].shape[0]
    UM = [log_u(k, XG) for k in kaps]
    U = [um[0] for um in UM]
    mean = [um[1] for um in UM]
    parts = np.zeros(M, int)
    slope_co = np.zeros(M, int)          # number of x where two slopes agree (extrema of some W_ij)
    margin = np.zeros(M)
    shifts = shifts.copy()
    for a, b in itertools.combinations(range(L), 2):
        dm = mean[a] - mean[b]
        for m in range(M):
            slope_co[m] += sign_changes(dm[m], 1e-11 * (1 + abs(mean[a][m]).max()))
    if L == 2:
        # W = U_0 - U_1 = level  <=>  U_0 - c_0 = U_1 - c_1 with c_0 = 0, c_1 = -level
        W = U[0] - U[1]
        for m in range(M):
            c, lev, win = best_level(W[m])
            parts[m] = c + 1
            margin[m] = win
            shifts[m, 0] = 0.0
            shifts[m, 1] = -lev
    V = np.stack([U[j] - shifts[:, j:j + 1] for j in range(L)], 1)      # (M, L, G)
    act = V.argmax(1)
    T = np.exp(V.max(1))                                                # t on the envelope (scale-free)
    first_break = np.full(M, np.nan)
    runs = []
    for m in range(M):
        ch = np.nonzero(np.diff(act[m]))[0]
        r = [int(act[m, 0])] + [int(act[m, k + 1]) for k in ch]
        runs.append(r)
        if L > 2:
            parts[m] = len(r)
            margin[m] = float(np.diff(ch).min()) if len(ch) > 1 else (float(len(XG)) if len(ch) == 1 else 0.0)
        if len(ch):
            first_break[m] = T[m, ch[-1] + 1]        # largest x  =  smallest t
    return dict(parts=parts, slope_co=slope_co, margin=margin, shifts=shifts, runs=runs, first_break=first_break)


def random_genomes(rng, sizes, M):
    L = len(sizes)
    span = rng.choice([0.25, 0.5, 0.75, 1.0], size=(M, 1)) * math.log(KMAX)
    kaps = [np.sort(np.exp(rng.uniform(0, 1, (M, n)) * span), axis=1) for n in sizes]
    shifts = rng.normal(0, 1.0, (M, L))
    shifts[:, 0] = 0
    return kaps, shifts


KMAX = 1e3        # the kappas are kept in [1, KMAX]; set by --kmax
SMAX = 4.0        # |log A_j - log A_1| <= SMAX


def mutate(rng, sizes, kaps, shifts, idx):
    """children of the parents idx (array of parent indices, one per child)"""
    M = len(idx)
    sig = rng.choice([0.5, 0.2, 0.07, 0.02, 0.006, 0.002], size=(M, 1))
    out = []
    for k, n in zip(kaps, sizes):
        mask = rng.random((M, n)) < 0.6
        new = np.exp(np.log(k[idx]) + sig * mask * rng.normal(0, 1, (M, n)))
        out.append(np.sort(np.clip(new, 1.0, KMAX), axis=1))
    sh = shifts[idx] + sig * (rng.random((M, len(sizes))) < 0.5) * rng.normal(0, 1, (M, len(sizes)))
    sh = np.clip(sh, -SMAX, SMAX)
    sh[:, 0] = 0
    return out, sh


def run(args):
    global KMAX
    sizes, seed, gens, pop, KMAX = args
    rng = np.random.default_rng(seed)
    kaps, shifts = random_genomes(rng, sizes, pop)
    ev = evaluate(kaps, shifts)
    shifts = ev["shifts"]
    keep = 40
    hist = []
    for g in range(gens):
        order = np.lexsort((ev["margin"], ev["slope_co"], ev["parts"]))[::-1]
        top = order[:keep]
        hist.append((int(ev["parts"][top[0]]), int(ev["slope_co"][top[0]]), float(ev["margin"][top[0]])))
        idx = np.concatenate([top, rng.choice(top, pop - keep)])
        ck, cs = mutate(rng, sizes, kaps, shifts, idx)
        for j in range(len(sizes)):       # the parents themselves stay unchanged
            ck[j][:keep] = kaps[j][top]
        cs[:keep] = shifts[top]
        kaps, shifts = ck, cs
        ev = evaluate(kaps, shifts)
        shifts = ev["shifts"]
    order = np.lexsort((ev["margin"], ev["slope_co"], ev["parts"]))[::-1]
    best = []
    for m in order[:5]:
        best.append(dict(sizes=list(sizes), seed=seed, parts=int(ev["parts"][m]), slope_co=int(ev["slope_co"][m]),
                         margin=float(ev["margin"][m]), runs=ev["runs"][m],
                         kappas=[k[m].tolist() for k in kaps], shifts=shifts[m].tolist(),
                         first_break=float(ev["first_break"][m])))
    return best, hist


def exact_count(genome, dps=30):
    """Build the carpet and count with gl.py (mpmath): ((points, corners, parts), columns as logs)."""
    try:
        fb = genome["first_break"]
        cols = to_carpet([np.array(k) for k in genome["kappas"]], genome["shifts"], first_break_t=fb)
        C = Carpet(cols, dps=dps, logs=True)
        return list(C.count()), cols
    except (AssertionError, OverflowError, ZeroDivisionError, ValueError) as e:
        return None, repr(e)


def structures(N, max_live=4):
    """sizes of live columns with n_1 + ... + n_L = N - 1, each >= 2, L >= 1"""
    out = []

    def rec(rem, lo, cur):
        if rem == 0:
            out.append(tuple(cur))
            return
        for n in range(lo, rem + 1):
            if rem - n == 0 or rem - n >= n:
                rec(rem - n, n, cur + [n])
    rec(N - 1, 2, [])
    return [s for s in out if len(s) <= max_live]


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--nmin", type=int, default=5)
    ap.add_argument("--nmax", type=int, default=9)
    ap.add_argument("--only", default="")
    ap.add_argument("--seeds", type=int, default=6)
    ap.add_argument("--gens", type=int, default=60)
    ap.add_argument("--pop", type=int, default=1500)
    ap.add_argument("--procs", type=int, default=14)
    ap.add_argument("--kmax", type=float, default=1e3)
    ap.add_argument("--tag", default="")
    a = ap.parse_args()
    if a.quick:
        a.seeds, a.gens, a.pop = 2, 15, 600
    if a.only:
        todo = [tuple(int(x) for x in a.only.split(","))]
    else:
        todo = [s for N in range(a.nmin, a.nmax + 1) for s in structures(N) if len(s) >= 2]
    jobs = [(s, 1000 * sum(s) + 17 * len(s) + seed, a.gens, a.pop, a.kmax) for s in todo for seed in range(a.seeds)]
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)
    t0 = time.time()
    res = {}
    with Pool(a.procs) as pool:
        for best, hist in pool.imap_unordered(run, jobs):
            s = tuple(best[0]["sizes"])
            res.setdefault(s, []).extend(best)
            print(f"{time.time() - t0:6.0f}s sizes={s} seed={best[0]['seed']} grid parts={best[0]['parts']} "
                  f"slope coincidences={best[0]['slope_co']} margin={best[0]['margin']:.3g} "
                  f"history={hist[0][0]}->{hist[len(hist) // 2][0]}->{hist[-1][0]}", flush=True)
    for s, lst in sorted(res.items()):
        lst.sort(key=lambda r: (r["parts"], r["margin"]), reverse=True)
        out = []
        for gnm in lst[:12]:
            cnt, cols = exact_count(gnm)
            gnm["float_count"] = cnt  # (points, corners, parts) from gl.py, mpmath 30 digits
            gnm["carpet"] = cols
            out.append(gnm)
        okc = [g["float_count"][0] if g["float_count"] else None for g in out]
        print(f"sizes={s} N={sum(s) + 1}: best grid parts={out[0]['parts']}; mpmath check of the top carpets: "
              f"non-analytic points {okc}", flush=True)
        with open(os.path.join(HERE, "results", "search_" + "_".join(map(str, s)) + a.tag + ".json"), "w") as fh:
            json.dump(out, fh, indent=1)
