"""Checks of gl.py against the literature.

Run:  uv run --with mpmath --with numpy python scripts/research/carpets/validate.py

(a) Bedford-McMullen carpets against Fraser-Yu, "Assouad type spectra for some fractal families",
    arXiv:1611.08857, Theorem 3.3 (label CarpetsSpectra):
        dim_A^theta F = min( (dim_B F - theta (log(|D|/C_max)/log m + log C_max/log n)) / (1-theta), dim_A F ),
    with one phase transition at theta = log m / log n.
(b) The examples of Banaji-Fraser-Kolossvary-Rutar (arXiv:2401.07168, Section 2.4) and the numbers
    printed in the TeX of their figures.
(c) Limits: theta -> 0 gives the box dimension, theta -> 1 the Assouad dimension.
(d) Theorem A (direct minimisation) against Corollary B (piecewise formula) and against a brute-force
    minimum on a grid, on random carpets.
"""
import json
import math
import os
import random
import sys

import mpmath
import numpy as np
from mpmath import mpf

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gl import Carpet, check_transitions  # noqa: E402

OK = True
LOG = []


def report(name, ok, detail=""):
    global OK
    OK = OK and ok
    line = f"[{'PASS' if ok else 'FAIL'}] {name}  {detail}"
    LOG.append(line)
    print(line, flush=True)


def close(x, y, tol):
    return abs(mpf(x) - mpf(y)) <= tol


# ------------------------------------------------------------------ (a) Bedford-McMullen
def bm(m, n, counts):
    """m columns of width 1/m; counts[j] rectangles of height 1/n in column j (0 = empty column)."""
    return Carpet([((1, m), [(1, n)] * c) for c in counts if c > 0])


def fraser_yu(m, n, counts, theta):
    used = [c for c in counts if c]
    N, M, Cmax = sum(used), len(used), max(used)
    lm, ln = mpmath.log(m), mpmath.log(n)
    box = mpmath.log(M) / lm + mpmath.log(mpf(N) / M) / ln
    ass = mpmath.log(M) / lm + mpmath.log(Cmax) / ln
    val = (box - theta * (mpmath.log(mpf(N) / Cmax) / lm + mpmath.log(Cmax) / ln)) / (1 - theta)
    return min(val, ass), box, ass


def test_bm():
    cases = [(2, 3, [2, 1]), (3, 5, [1, 3, 2]), (3, 4, [4, 1, 0]), (4, 9, [1, 5, 0, 9]), (2, 7, [7, 3]),
             (5, 6, [1, 0, 3, 0, 2]), (5, 36, [1, 0, 9, 0, 2])]
    thetas = [mpf(k) / 40 for k in range(1, 40)]
    for m, n, counts in cases:
        C = bm(m, n, counts)
        worst_d = worst_p = mpf(0)
        for th in thetas:
            fy, box, ass = fraser_yu(m, n, counts, th)
            worst_d = max(worst_d, abs(C.spectrum_direct(th) - fy))
            worst_p = max(worst_p, abs(C.spectrum_piecewise(th) - fy))
        tr = C.transitions()
        ok_tr = len(tr) == 1 and tr[0]["order"] == "1" and close(tr[0]["theta"], mpmath.log(m) / mpmath.log(n), 1e-30)
        rows = check_transitions(C)
        jump = rows[0]["jump1"]
        ok_jump = abs(jump - rows[0]["jump1_predicted"]) < 1e-20 and abs(jump) > 1e-6
        report(f"(a) BM m={m} n={n} columns={counts}",
               worst_d < 1e-35 and worst_p < 1e-35 and ok_tr and ok_jump and close(C.dim_box, box, 1e-35)
               and close(C.dim_assouad, ass, 1e-35),
               f"max|direct-FY|={mpmath.nstr(worst_d, 3)} max|piecewise-FY|={mpmath.nstr(worst_p, 3)} "
               f"corner at {mpmath.nstr(tr[0]['theta'], 12)} (log m/log n={mpmath.nstr(mpmath.log(m)/mpmath.log(n), 12)}) "
               f"jump of derivative={mpmath.nstr(jump, 10)}")
    # uniform fibres: no transition at all
    C = bm(2, 3, [2, 2])
    report("(a) BM with uniform fibres has a constant spectrum", C.trivial and len(C.transitions()) == 0)


# ------------------------------------------------------------------ (b) the paper's examples
def show(C, name):
    print(f"    {name}: maps={C.nmaps} columns={C.ncols} dimB eta={mpmath.nstr(C.d, 10)} t_min={mpmath.nstr(C.t_min, 10)} "
          f"t_max={mpmath.nstr(C.t_max, 10)} dimB={mpmath.nstr(C.dim_box, 10)} dimA={mpmath.nstr(C.dim_assouad, 10)} "
          f"kappa_max={mpmath.nstr(C.kappa_max, 10)}")
    for (t0, t1, j) in C.partition():
        print(f"      part [{mpmath.nstr(t0, 10)}, {mpmath.nstr(t1, 10)}] column {j + 1} "
              f"({'homogeneous' if C.homogeneous(j) else 'inhomogeneous'})  g={mpmath.nstr(C.g(t0), 8)} .. {mpmath.nstr(C.g(t1), 8)}")
    rows = check_transitions(C)
    for r in rows:
        print(f"      theta={mpmath.nstr(r['theta'], 10)} order {r['order']:6s} "
              f"jump f'={mpmath.nstr(r['jump1'], 6)} (+-{mpmath.nstr(r['err1'], 2)}; predicted {mpmath.nstr(r['jump1_predicted'], 6)}) "
              f"jump f''={mpmath.nstr(r['jump2'], 6)} (+-{mpmath.nstr(r['err2'], 2)})")
    return rows


def test_two_int():
    # Section 2.4.2, "An example with three columns and six phase transitions"
    C = Carpet([("0.1", ["0.05"]), ("0.4", ["0.00001", "0.39"]), ("0.31", ["0.000177", "0.2"])])
    rows = show(C, "paper 2.4.2")
    parts = C.partition()
    report("(b) 2.4.2: three parts, column 2 on I_1 and I_3, column 3 on I_2",
           [p[2] for p in parts] == [1, 2, 1])
    report("(b) 2.4.2: six phase transitions, each of order 2",
           len(rows) == 6 and all(r["order"] == "2" for r in rows)
           and all(abs(r["jump1"]) < 1e-15 and r["err1"] < 1e-15 and abs(r["jump2"]) > 1e-3 and r["err2"] < 1e-10 for r in rows),
           "first derivative continuous (|jump| < 1e-15), second derivative jumps")
    fig = [0.268985, 0.271996, 0.277686, 0.280779]     # xtick of figures/two_int/fig.tex
    got = [rows[k]["theta"] for k in (1, 2, 3, 4)]
    report("(b) 2.4.2: theta_{1,max}, theta_{2,min}, theta_{2,max}, theta_{3,min} as in the figure",
           all(close(g, f, 6e-7) for g, f in zip(got, fig)), " ".join(mpmath.nstr(g, 8) for g in got))
    # points of the plotted curve (first rows of figures/two_int/conjugate_1.txt and transition_1.txt)
    pts = [(0.26736181529832753, 0.9912840416996124), (0.2677313249497965, 0.9913136387066553),
           (0.2684708556743876, 0.9913711073269864), (0.2689853486682762, 0.9914096996889051),
           (0.26898627215213455, 0.9914097679377707), (0.2689890426037097, 0.9914099726854022)]
    worst = max(abs(C.spectrum_direct(mpf(x)) - mpf(y)) for x, y in pts)
    report("(b) 2.4.2: six points of the plotted spectrum", worst < 1e-12, f"max difference {mpmath.nstr(worst, 3)}")
    return C, rows


def test_convex():
    # Section 2.4.3, "Inhomogeneous column with corresponding part convex"
    C = Carpet([((4, 5), [(1, 1000)]), ((1, 5), [(19, 100)] * 2 + ["1e-20"] * 50)])
    rows = show(C, "paper 2.4.3")
    report("(b) 2.4.3: numbers of the figures (t_0, g(t_0), t_1, dim_B, dim_A, theta_{1,min}, theta_{1,max})",
           close(C.t_min, 0.0843522, 6e-8) and close(C.g(C.t_min), -0.63224, 6e-6) and close(C.t_max, 0.417375, 6e-7)
           and close(C.dim_box, 1.08435, 6e-6) and close(C.dim_assouad, 1.41737, 6e-6)
           and len(rows) == 2 and close(rows[0]["theta"], 0.0839257, 6e-8) and close(rows[1]["theta"], 0.500364, 6e-7),
           f"theta_1,min={mpmath.nstr(rows[0]['theta'], 9)} theta_1,max={mpmath.nstr(rows[1]['theta'], 9)}")
    report("(b) 2.4.3: differentiable on (0,1), also at theta_{1,max}",
           all(r["order"] == "2" and abs(r["jump1"]) < 1e-15 and r["err1"] < 1e-15 for r in rows))
    # a sub-interval of (theta_1,min, theta_1,max) on which the spectrum is strictly convex
    lo, hi = rows[0]["theta"], rows[1]["theta"]
    f = C.spectrum_direct
    conv = []
    for k in range(1, 60):
        th = lo + (hi - lo) * k / 60
        h = mpf("1e-6")
        d2 = (f(th + h) - 2 * f(th) + f(th - h)) / h ** 2
        conv.append((th, d2))
    pos = [th for th, d2 in conv if d2 > 0]
    neg = [th for th, d2 in conv if d2 < 0]
    report("(b) 2.4.3: strictly convex on a sub-interval of (theta_1,min, theta_1,max), concave elsewhere in it",
           len(pos) > 0 and len(neg) > 0,
           f"second derivative > 0 for theta in about [{mpmath.nstr(min(pos), 4)}, {mpmath.nstr(max(pos), 4)}]" if pos else "")
    return C, rows


def test_homog_figure():
    # Figure "homog": the text gives no parameters. The TeX of the figure contains the three lines
    #   2.71340271 t - 0.7990164,  1.92926933 t - 0.57571664,  1.04318002 t - 0.31402848,
    # t_0..t_3 = 0.274976, 0.284773, 0.295329, 0.30103, theta_1..3 = 0.368541, 0.450805, 0.602873,
    # dim_B eta(K) = 0.900824 and 1 - 1/kappa_max = 0.63145869.
    # A carpet that gives these lines (my reconstruction, not stated in the paper):
    #   widths 0.42, 0.3, 0.11 with two maps of height 0.095, 0.098, 0.1; a fourth column of width 0.05
    #   with one map. The height of that map is fixed by t_0 = 0.274976.
    base = [("0.42", ["0.095"] * 2), ("0.3", ["0.098"] * 2), ("0.11", ["0.1"] * 2)]
    target = mpf("0.274976")

    def tmin(b4):
        return Carpet(base + [("0.05", [b4])]).t_min - target
    b4 = mpmath.findroot(tmin, (mpf("0.001"), mpf("0.049")), solver="bisect", tol=1e-30, maxsteps=200)
    print(f"    reconstruction of the fourth column: one map of height {mpmath.nstr(b4, 8)}")
    b4r = mpmath.nstr(b4, 3)
    C = Carpet(base + [("0.05", [b4r])])
    rows = show(C, f"figure homog, reconstructed (fourth column 0.05 x {b4r})")
    parts = C.partition()
    ok = (len(rows) == 3 and all(r["order"] == "1" for r in rows)
          and all(close(r["theta"], v, 6e-7) for r, v in zip(rows, [0.368541, 0.450805, 0.602873]))
          and close(C.d, 0.900824, 6e-7) and close(C.rho, 0.63145869, 6e-7)
          # the three lines of the figure: slope kappa_j and intercept -kappa_j s_j
          and all(close(C.la[j] and C.lb[j][0] / C.la[j], k, 6e-9) and close(-C.lb[j][0] / C.la[j] * C.s[j], c, 6e-9)
                  for j, (k, c) in enumerate([(2.71340271, -0.7990164), (1.92926933, -0.57571664), (1.04318002, -0.31402848)]))
          and close(parts[0][1], 0.284773, 6e-7) and close(parts[1][1], 0.295329, 6e-7)
          and close(parts[2][1], 0.30103, 6e-6) and close(C.t_min, 0.274976, 2e-5)
          and close(C.g(parts[0][1]), -0.0263135, 6e-8) and close(C.g(parts[1][1]), -0.00594682, 6e-9))
    report("(b) figure 'homog': three corners at theta_1, theta_2, theta_3 and the plotted t_n, g(t_n)", ok,
           "thetas " + " ".join(mpmath.nstr(r["theta"], 8) for r in rows))
    report("(b) figure 'homog': each corner is a jump of the first derivative, equal to the predicted jump",
           all(abs(r["jump1"]) > 1e-4 and abs(r["jump1"] - r["jump1_predicted"]) < 1e-20 and r["err1"] < 1e-20 for r in rows))
    return C, rows


def test_carpet_figure():
    # Figure "carpets" (maps and attractor): widths 1/3 and 1/2; heights 1/4, 1/10 and 1/3, 1/4.
    C = Carpet([((1, 3), [(1, 4), (1, 10)]), ((1, 2), [(1, 3), (1, 4)])])
    rows = show(C, "figure 'carpets'")
    # Figure "piecewise" shows t_min = 0.118585, t_1 = 0.166828, t_max = 0.430605. Is it this carpet?
    same = close(C.t_min, 0.118585, 1e-5) and close(C.t_max, 0.430605, 1e-5)
    print(f"    figure 'piecewise' (t_min=0.118585, t_max=0.430605) is {'' if same else 'NOT '}the carpet of figure 'carpets'")
    return C, rows


# ------------------------------------------------------------------ (c) limits
def test_limits(carpets):
    for name, C in carpets:
        lo = C.spectrum_direct(mpf("1e-12"))
        tr = C.transitions()
        th_max = tr[-1]["theta"]
        hi_vals = [C.spectrum_direct(th_max + (1 - th_max) * mpf(k) / 5) for k in range(0, 5)]
        below = C.spectrum_direct(th_max * (1 - mpf("1e-6")))
        report(f"(c) limits for {name}",
               abs(lo - C.dim_box) < 1e-10 and all(abs(v - C.dim_assouad) < 1e-35 for v in hi_vals)
               and below < C.dim_assouad,
               f"f(1e-12)-dimB={mpmath.nstr(lo - C.dim_box, 3)}; f=dimA on [theta_max,1), theta_max={mpmath.nstr(th_max, 8)}; "
               f"dimA-f(theta_max(1-1e-6))={mpmath.nstr(C.dim_assouad - below, 3)}")


# ------------------------------------------------------------------ (d) internal consistency
def random_carpet(rng, sizes):
    c = len(sizes)
    w = [rng.random() + 0.05 for _ in range(c + 1)]
    tot = sum(w)
    cols = []
    for j, n in enumerate(sizes):
        a = w[j] / tot
        bs = [a * 10 ** (-rng.uniform(0.05, rng.choice([1, 3, 8]))) for _ in range(n)]
        sb = sum(bs)
        if sb > 1:
            bs = [x / sb for x in bs]
        cols.append((a, bs))
    return cols


def test_consistency():
    rng = random.Random(12345)
    worst_pw = worst_grid = mpf(0)
    n_tr = 0
    for trial in range(40):
        sizes = [rng.randint(1, 4) for _ in range(rng.randint(2, 5))]
        cols = random_carpet(rng, sizes)
        C = Carpet(cols, dps=40)
        if C.trivial:
            continue
        n_tr += len(C.transitions())
        # brute force: tau^*(alpha) = min over a fine grid of t (numpy, independent of everything else)
        ts = np.linspace(float(C.t_min), float(C.t_max), 200001)
        tau = np.min(np.array([np.log(sum(float(x) ** ts for x in C.b[j])) / math.log(float(C.a[j]))
                               for j in range(C.ncols)]), axis=0)
        for k in range(1, 20):
            th = mpf(k) / 20
            d = C.spectrum_direct(th)
            worst_pw = max(worst_pw, abs(d - C.spectrum_piecewise(th)))
            alpha = float(C.phi(th))
            brute = float(C.d) + float(np.min(ts * alpha - tau)) / alpha
            worst_grid = max(worst_grid, abs(d - brute))
    report("(d) Theorem A (golden section) = Corollary B (piecewise) on 40 random carpets", worst_pw < 1e-25,
           f"max difference {mpmath.nstr(worst_pw, 3)}; {n_tr} transitions in total")
    report("(d) Theorem A (golden section) = brute-force minimum on a grid of 200001 points", worst_grid < 1e-6,
           f"max difference {mpmath.nstr(worst_grid, 3)}")
    # float version of the partition against the mp version
    bad = 0
    for trial in range(300):
        sizes = [rng.randint(1, 4) for _ in range(rng.randint(2, 5))]
        cols = random_carpet(rng, sizes)
        A = Carpet(cols, ctx="float")
        B = Carpet(cols, dps=30)
        if A.count() != B.count():
            bad += 1
    report("(d) float and mpmath versions give the same counts on 300 random carpets", bad == 0, f"{bad} differ")


if __name__ == "__main__":
    test_bm()
    C1, r1 = test_two_int()
    C2, r2 = test_convex()
    C3, r3 = test_homog_figure()
    C4, r4 = test_carpet_figure()
    test_limits([("paper 2.4.2", C1), ("paper 2.4.3", C2), ("figure homog (reconstructed)", C3),
                 ("BM 3x5 [1,3,2]", bm(3, 5, [1, 3, 2]))])
    test_consistency()
    print("\nALL PASS" if OK else "\nSOME CHECKS FAILED")
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "validate.txt"), "w") as fh:
        fh.write("\n".join(LOG) + ("\nALL PASS\n" if OK else "\nSOME CHECKS FAILED\n"))
