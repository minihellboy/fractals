"""Assouad spectrum of Gatzouras-Lalley carpets.

Source of every formula: A. Banaji, J. M. Fraser, I. Kolossvary, A. Rutar,
"Assouad spectrum of Gatzouras-Lalley carpets", arXiv:2401.07168 (Adv. Math. 484, 2026).
Names below follow the paper: Theorem A is \\cref{it:spectrum-formula}, Corollary B is \\cref{ic:piecewise},
Corollary D is \\cref{ic:phasetrans}.

A carpet is a list of columns. A column is (a, [b_1, ..., b_k]): one width a and the heights of its maps.
The translations do not enter the formula. They only have to exist, which needs
    0 < b_i < a < 1,  sum of the widths <= 1,  sum of the heights in each column <= 1.

Two number systems are supported: mpmath (default, for checks) and Python floats (ctx="float", for search).

Nothing here is taken from the book code. Run `validate.py` for the checks against the paper.
"""
from __future__ import annotations

import math
from fractions import Fraction

import mpmath
from mpmath import mp


# ---------------------------------------------------------------- number systems
class MpCtx:
    name = "mp"

    def __init__(self, dps=50):
        self.dps = dps
        mp.dps = dps
        self.tol = mpmath.mpf(10) ** (-(dps - 12))      # "equal" for derived quantities
        self.bisect_steps = int(3.4 * dps) + 10

    def num(self, x):
        if isinstance(x, Fraction):
            return mpmath.mpf(x.numerator) / mpmath.mpf(x.denominator)
        if isinstance(x, tuple):                     # (p, q) means p/q
            return mpmath.mpf(x[0]) / mpmath.mpf(x[1])
        return mpmath.mpf(x)                         # str, int, float (exact binary value), mpf

    log = staticmethod(mpmath.log)
    exp = staticmethod(mpmath.exp)


class FloatCtx:
    name = "float"
    tol = 1e-11
    bisect_steps = 60

    def num(self, x):
        if isinstance(x, tuple):
            return x[0] / x[1]
        return float(x)

    log = staticmethod(math.log)
    exp = staticmethod(math.exp)


def _bisect(f, lo, hi, steps):
    """Root of a monotone function with a sign change on [lo, hi]."""
    flo = f(lo)
    if flo == 0:
        return lo
    for _ in range(steps):
        mid = (lo + hi) / 2
        fm = f(mid)
        if fm == 0:
            return mid
        if (fm > 0) == (flo > 0):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def expsum_roots(c, mu, lo, hi, ctx, touch=None):
    """All real roots in [lo, hi] of E(t) = sum_r c_r exp(mu_r t).

    Method: the classical proof of Descartes' rule for exponential sums. Divide by exp(mu_0 t); the
    derivative has one term less; its roots (found by recursion) cut [lo, hi] into pieces on which the
    function is monotone; each piece holds at most one root, found by bisection.
    Returns None if E is identically zero. A root where E only touches zero (double root) is returned
    once and also appended to `touch` when that list is given.
    """
    # merge equal exponents, drop zero coefficients
    terms = sorted(zip(mu, c), key=lambda p: p[0])
    merged = []
    for m, cc in terms:
        if merged and abs(m - merged[-1][0]) <= ctx.tol * (1 + abs(m)):
            merged[-1][1] += cc
        else:
            merged.append([m, cc])
    scale = max((abs(cc) for _, cc in merged), default=0)
    merged = [(m, cc) for m, cc in merged if abs(cc) > ctx.tol * scale]
    if not merged:
        return None
    if len(merged) == 1:
        return []
    m0 = merged[0][0]
    c0 = merged[0][1]
    rest = [(m - m0, cc) for m, cc in merged[1:]]

    def G(t):
        return c0 + sum(cc * ctx.exp(m * t) for m, cc in rest)

    crit = expsum_roots([cc * m for m, cc in rest], [m for m, _ in rest], lo, hi, ctx)
    pts = [lo] + [p for p in crit if lo < p < hi] + [hi]
    vals = [G(p) for p in pts]
    # "zero" is judged against the size of the terms at the same point. (A scale taken over the whole
    # interval hides every root when the rates differ by many orders: exp(m * hi) is then huge.)
    scales = [abs(c0) + sum(abs(cc) * ctx.exp(m * p) for m, cc in rest) for p in pts]
    roots = []
    for k, (p, v) in enumerate(zip(pts, vals)):
        if abs(v) <= ctx.tol * scales[k]:
            if not roots or abs(roots[-1] - p) > ctx.tol:
                roots.append(p)
                if touch is not None and 0 < k < len(pts) - 1:
                    touch.append(p)
            continue
        if k + 1 < len(pts):
            w = vals[k + 1]
            if abs(w) > ctx.tol * scales[k + 1] and (v > 0) != (w > 0):
                roots.append(_bisect(G, p, pts[k + 1], ctx.bisect_steps))
    return roots


# ---------------------------------------------------------------- the carpet
class Carpet:
    def __init__(self, cols, ctx=None, dps=50, logs=False):
        """cols: list of (a, [b...]). With logs=True the entries are log a and log b (natural logarithms);
        this is for carpets with heights far below the range of floats."""
        if ctx is None or ctx == "mp":
            ctx = MpCtx(dps)
        elif ctx == "float":
            ctx = FloatCtx()
        self.ctx = ctx
        self.raw = cols
        if logs:
            self.la = [ctx.num(a) for a, _ in cols]
            self.lb = [sorted(ctx.num(x) for x in bs) for _, bs in cols]
            self.a = [ctx.exp(l) for l in self.la]
            self.b = [[ctx.exp(l) for l in ls] for ls in self.lb]
        else:
            self.a = [ctx.num(a) for a, _ in cols]
            self.b = [sorted(ctx.num(x) for x in bs) for _, bs in cols]
            self.la = [ctx.log(a) for a in self.a]                     # log a_j  (< 0)
            self.lb = [[ctx.log(x) for x in bs] for bs in self.b]      # log b_i  (< 0)
        self.ncols = len(cols)
        self.nmaps = sum(len(bs) for bs in self.b)
        self._check()
        self._dims()
        self._parts = None
        self._trans = None

    # -- definition (paper, Section 1.2): open set conditions in the square and in the projection
    def _check(self):
        tol = self.ctx.tol
        assert sum(self.a) <= 1 + tol, "widths of the columns sum to more than 1"
        for a, bs in zip(self.a, self.b):
            assert 0 < a < 1, "need 0 < a < 1"
            assert sum(bs) <= 1 + tol, "heights in a column sum to more than 1"
        for la, lbs in zip(self.la, self.lb):
            for lb in lbs:
                assert lb < la < 0, "need 0 < b_i < a_i < 1 (height strictly less than width)"

    def P(self, j, t):
        """sum of b_i^t over column j"""
        return sum(self.ctx.exp(l * t) for l in self.lb[j])

    def _dims(self):
        ctx = self.ctx
        steps = ctx.bisect_steps
        one = ctx.num(1)
        zero = ctx.num(0)
        # dim_B eta(K): sum_j a_j^d = 1
        if self.ncols == 1:
            self.d = zero
        elif abs(sum(self.a) - 1) <= ctx.tol:
            self.d = one
        else:
            self.d = _bisect(lambda d: sum(ctx.exp(l * d) for l in self.la) - 1, zero, one, steps)
        self.w = [ctx.exp(l * self.d) for l in self.la]            # a_j^d
        # s_j: sum_i b_i^s = 1
        self.s = []
        for j in range(self.ncols):
            if len(self.b[j]) == 1:
                self.s.append(zero)
            elif abs(sum(self.b[j]) - 1) <= ctx.tol:
                self.s.append(one)
            else:
                self.s.append(_bisect(lambda t, j=j: self.P(j, t) - 1, zero, one, steps))
        self.t_max = max(self.s)
        # t_min: sum_j a_j^d sum_i b_i^t = 1
        f = lambda t: sum(self.w[j] * self.P(j, t) for j in range(self.ncols)) - 1
        if f(zero) <= 0:
            self.t_min = zero
        else:
            self.t_min = _bisect(f, zero, one, steps)
        if self.t_min > self.t_max:          # rounding only
            self.t_min = self.t_max
        self.kappa_max = max(lb / la for la, lbs in zip(self.la, self.lb) for lb in lbs)
        self.rho = 1 - 1 / self.kappa_max                           # 1 - 1/kappa_max
        self.dim_box = self.d + self.t_min
        self.dim_assouad = self.d + self.t_max
        # dim_B K = dim_A K: the spectrum is constant (Corollary B, first sentence)
        self.trivial = (self.t_max - self.t_min) <= (1e-6 if ctx.name == "float" else mpmath.sqrt(ctx.tol))

    # -- column functions psi_j (paper, Section 1.3)
    def psi(self, j, t):
        return self.ctx.log(self.P(j, t)) / self.la[j]

    def dpsi(self, j, t):
        e = [self.ctx.exp(l * t) for l in self.lb[j]]
        return sum(l * x for l, x in zip(self.lb[j], e)) / (sum(e) * self.la[j])

    def d2psi(self, j, t):
        e = [self.ctx.exp(l * t) for l in self.lb[j]]
        S0 = sum(e)
        S1 = sum(l * x for l, x in zip(self.lb[j], e))
        S2 = sum(l * l * x for l, x in zip(self.lb[j], e))
        return (S2 / S0 - (S1 / S0) ** 2) / self.la[j]

    def homogeneous(self, j):
        return all(x == self.lb[j][0] for x in self.lb[j])

    def g(self, t):
        return min(self.psi(j, t) for j in range(self.ncols))

    def phi(self, theta):
        return (1 / theta - 1) / self.rho

    def phi_inv(self, alpha):
        return 1 / (1 + alpha * self.rho)

    # -- Theorem A, as written: dim_A^theta K = dim_B eta(K) + tau^*(phi(theta)) / phi(theta),
    #    tau = min_j psi_j on [t_min, t_max], tau^*(alpha) = inf_t (t alpha - tau(t)).
    def spectrum_direct(self, theta, width=None):
        """Golden-section minimisation of the convex function t*alpha - tau(t) on [t_min, t_max]."""
        ctx = self.ctx
        theta = ctx.num(theta)
        alpha = self.phi(theta)
        lo, hi = self.t_min, self.t_max
        if hi - lo <= 0:
            return self.d + lo - self.g(lo) / alpha
        h = lambda t: t * alpha - self.g(t)
        if width is None:
            width = mpmath.mpf(10) ** (-(ctx.dps - 5)) if ctx.name == "mp" else 1e-13
        r = (ctx.num(5) ** 0.5 - 1) / 2
        x1 = hi - r * (hi - lo)
        x2 = lo + r * (hi - lo)
        f1, f2 = h(x1), h(x2)
        best = min(h(lo), h(hi), f1, f2)
        while hi - lo > width:
            if f1 <= f2:
                hi, x2, f2 = x2, x1, f1
                x1 = hi - r * (hi - lo)
                f1 = h(x1)
                best = min(best, f1)
            else:
                lo, x1, f1 = x1, x2, f2
                x2 = lo + r * (hi - lo)
                f2 = h(x2)
                best = min(best, f2)
        return self.d + best / alpha

    # -- spectrum partition (paper, Section 2.1)
    def crossings(self, i, j, lo, hi, touch=None):
        """Points of [lo, hi] where psi_i = psi_j. None if the two functions are identical.

        psi_i = psi_j  <=>  D(t) := log a_j * log P_i(t) - log a_i * log P_j(t) = 0.
        D' has the sign of  N(t) = sum_{k in i, l in j} (log a_j log b_k - log a_i log b_l) (b_k b_l)^t,
        an exponential sum with at most n_i * n_j terms. So D has at most n_i * n_j zeros (Rolle).
        """
        ctx = self.ctx
        c, mu = [], []
        for lk in self.lb[i]:
            for ll in self.lb[j]:
                c.append(self.la[j] * lk - self.la[i] * ll)
                mu.append(lk + ll)
        D = lambda t: self.la[j] * ctx.log(self.P(i, t)) - self.la[i] * ctx.log(self.P(j, t))
        crit = expsum_roots(c, mu, lo, hi, ctx)
        if crit is None:                     # D is constant
            return None if abs(D(lo)) <= ctx.tol else []
        pts = [lo] + [p for p in crit if lo < p < hi] + [hi]
        vals = [D(p) for p in pts]
        roots = []
        for k, (p, v) in enumerate(zip(pts, vals)):
            if abs(v) <= ctx.tol:
                if not roots or abs(roots[-1] - p) > ctx.tol:
                    roots.append(p)
                    if touch is not None and 0 < k < len(pts) - 1:
                        touch.append((i, j, p))
                continue
            if k + 1 < len(pts):
                w = vals[k + 1]
                if abs(w) > ctx.tol and (v > 0) != (w > 0):
                    roots.append(_bisect(D, p, pts[k + 1], ctx.bisect_steps))
        return roots

    def partition(self):
        """List of parts (t_{n-1}, t_n, column j_n) with g = psi_{j_n} on [t_{n-1}, t_n]."""
        if self._parts is not None:
            return self._parts
        ctx = self.ctx
        if self.trivial:
            self._parts = []
            return self._parts
        lo, hi = self.t_min, self.t_max
        # one representative for each distinct function psi_j
        rep = list(range(self.ncols))
        seen = {}
        for j in range(self.ncols):
            key = (self.la[j], tuple(self.lb[j]))
            rep[j] = seen.setdefault(key, j)
        reps = sorted(set(rep))
        # a column with s_j <= t_min has psi_j >= 0 on [t_min, t_max], and g < 0 there: never active
        live = [j for j in reps if self.s[j] > self.t_min]
        self.touches = []
        cands = []
        same = {j: j for j in live}
        for x in range(len(live)):
            for y in range(x + 1, len(live)):
                i, j = live[x], live[y]
                r = self.crossings(i, j, lo, hi, self.touches)
                if r is None:
                    same[j] = same[i]
                else:
                    cands.extend(r)
        live = sorted(set(same.values()))
        cands = sorted(t for t in cands if lo < t < hi)
        pts = [lo]
        for t in cands:
            if t - pts[-1] > ctx.tol:
                pts.append(t)
        if hi - pts[-1] > ctx.tol:
            pts.append(hi)
        else:
            pts[-1] = hi
        parts = []
        for p, q in zip(pts, pts[1:]):
            mid = (p + q) / 2
            j = min(live, key=lambda j: self.psi(j, mid))
            if parts and parts[-1][2] == j:
                parts[-1] = (parts[-1][0], q, j)
            else:
                parts.append((p, q, j))
        self._parts = parts
        return parts

    # -- Corollary D: where the spectrum is not analytic, and of which order
    def transitions(self):
        """List of dicts: theta, order ('1', '2' or 'odd>=3'), and the data behind it.

        H   = { theta_{n,min}, theta_{n,max} : n = 1..m }                (all points of non-analyticity)
        H_1 = { theta_{n,min} = theta_{n,max} }  <=>  part n homogeneous  (corners: no first derivative)
        H_higher = { theta_{n,max} = theta_{n+1,min} } minus H_1          (odd order >= 3)
        H_2 = the rest                                                    (no second derivative)
        """
        if self._trans is not None:
            return self._trans
        ctx = self.ctx
        parts = self.partition()
        raw = []
        for n, (t0, t1, j) in enumerate(parts):
            if self.homogeneous(j):
                th = self.phi_inv(self.dpsi(j, t0))
                raw.append(dict(theta=th, order="1", part=n + 1, col=j, t_left=t0, t_right=t1, end="both"))
            else:
                raw.append(dict(theta=self.phi_inv(self.dpsi(j, t0)), order="2", part=n + 1, col=j,
                                t_left=t0, t_right=t0, end="min"))
                raw.append(dict(theta=self.phi_inv(self.dpsi(j, t1)), order="2", part=n + 1, col=j,
                                t_left=t1, t_right=t1, end="max"))
        out = []
        for r in raw:
            if out and abs(r["theta"] - out[-1]["theta"]) <= (1e3 * ctx.tol if ctx.name == "mp" else 1e-10):
                # theta_{n,max} = theta_{n+1,min}: a tangential change of column
                if out[-1]["order"] != "1" and r["order"] != "1":
                    out[-1]["order"] = "odd>=3"
                elif r["order"] == "1":
                    out[-1] = r
            else:
                out.append(r)
        self._trans = out
        return out

    def count(self):
        """(number of non-analytic points, number of corners, number of parts)"""
        tr = self.transitions()
        return len(tr), sum(1 for r in tr if r["order"] == "1"), len(self.partition())

    # -- Corollary B: the piecewise formula
    def spectrum_piecewise(self, theta):
        ctx = self.ctx
        theta = ctx.num(theta)
        if self.trivial:
            return self.dim_box
        parts = self.partition()
        alpha = self.phi(theta)
        t0, t1, j = parts[0]
        if alpha >= self.dpsi(j, t0):                                   # (i)  theta <= theta_min
            return self.dim_box - self.g(self.t_min) / alpha
        for n, (t0, t1, j) in enumerate(parts):
            hi_slope, lo_slope = self.dpsi(j, t0), self.dpsi(j, t1)
            if lo_slope < alpha < hi_slope:                             # (ii) inside an inhomogeneous part
                t = _bisect(lambda t: self.dpsi(j, t) - alpha, t0, t1, ctx.bisect_steps)
                return self.d + t - self.psi(j, t) / alpha
            if n + 1 < len(parts):
                nxt = parts[n + 1]
                if self.dpsi(nxt[2], nxt[0]) <= alpha <= lo_slope:      # (iii) between two parts
                    return self.d + t1 - self.psi(j, t1) / alpha
        return self.dim_assouad                                         # (iv) theta >= theta_max

    def describe(self):
        return [[str(a), [str(x) for x in bs]] for a, bs in self.raw]


# ---------------------------------------------------------------- one-sided derivatives
def one_sided(f, x, h, side, order=1, levels=6):
    """One-sided derivative of f at x (side = +1: from the right, -1: from the left), by forward
    differences with steps h, h/2, ... and Richardson extrapolation. Returns (value, error estimate).
    Needs f analytic on the closed side interval [x, x + side*2h]."""
    fx = f(x)
    T = []
    for k in range(levels):
        hk = h / 2 ** k
        if order == 1:
            d = (f(x + side * hk) - fx) / (side * hk)
        else:
            d = (fx - 2 * f(x + side * hk) + f(x + side * 2 * hk)) / (hk * hk)
        row = [d]
        for m in range(1, k + 1):
            row.append(row[m - 1] + (row[m - 1] - T[k - 1][m - 1]) / (2 ** m - 1))
        T.append(row)
    val = T[-1][-1]
    err = abs(T[-1][-1] - T[-1][-2]) if levels > 1 else abs(val)
    return val, err


def one_sided_best(f, x, hmax, side, order=1, levels=6):
    """`one_sided` with the first step hmax, hmax/1e3, hmax/1e6, hmax/1e9; keeps the smallest error
    estimate. Some spectra change on a very small scale of theta next to a transition."""
    best = None
    for k in range(4):
        v, e = one_sided(f, x, hmax / mpmath.mpf(10) ** (3 * k), side, order, levels)
        if best is None or e < best[1]:
            best = (v, e)
    return best


def check_transitions(C, h0=None, levels=6):
    """For every transition of an mp carpet: one-sided first and second derivatives of the spectrum,
    computed from `spectrum_direct` (Theorem A, no use of the partition), and their jumps.
    Also the jump of the first derivative that Corollary B predicts.
    """
    tr = C.transitions()
    thetas = [r["theta"] for r in tr]
    f = C.spectrum_direct
    rows = []
    for k, r in enumerate(tr):
        th = r["theta"]
        gap_l = th - (thetas[k - 1] if k > 0 else 0)
        gap_r = (thetas[k + 1] if k + 1 < len(tr) else 1) - th
        hl = min(gap_l / 8, mpmath.mpf("1e-5")) if h0 is None else h0
        hr = min(gap_r / 8, mpmath.mpf("1e-5")) if h0 is None else h0
        dl, el = one_sided_best(f, th, hl, -1, 1, levels)
        dr, er = one_sided_best(f, th, hr, +1, 1, levels)
        d2l, e2l = one_sided_best(f, th, hl, -1, 2, levels)
        d2r, e2r = one_sided_best(f, th, hr, +1, 2, levels)
        # prediction: d/dtheta = -g(t*(theta)) * rho / (1-theta)^2, t* the minimiser
        pred = -(C.g(r["t_right"]) - C.g(r["t_left"])) * C.rho / (1 - th) ** 2
        rows.append(dict(theta=th, order=r["order"], part=r["part"], col=r["col"], end=r["end"],
                         d_left=dl, d_right=dr, jump1=dr - dl, err1=el + er, jump1_predicted=pred,
                         d2_left=d2l, d2_right=d2r, jump2=d2r - d2l, err2=e2l + e2r,
                         gap_left=gap_l, gap_right=gap_r))
    return rows
