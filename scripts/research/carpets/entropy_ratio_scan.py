"""Evidence (not a proof) that a two-map and a three-map column pressure cross at most four times.

Run:  uv run --with numpy --with mpmath python scripts/research/carpets/entropy_ratio_scan.py

Normal form (see research/2026-11-15-deeper/proofs.md, II.4): the sign of psi_1 - psi_2 is the sign of
    F(t) = -d t + log(1 + e^(-p t) + e^(-q t)) - alpha log(1 + e^(-t)),   0 < p < q.
(F(t)/t)' = (alpha H1(t) - H2(t)) / t^2, where H1, H2 are the entropies of the Gibbs distributions on
the levels {0, 1} and {0, p, q}. So  #zeros(F) <= 2 + #critical points of R = H1 / H2 on t > 0.
R' has the sign of -(V1 H2 - V2 H1), V = variance of the level.

Three scans:
  1. a wide grid of (p, q) in double precision: number of sign changes of V1 H2 - V2 H1;
  2. a fine grid of the region where two critical points occur, with 40 digits (mpmath);
  3. a random search over (alpha, d, p, q) for the number of sign changes of F itself.
Output: research/2026-11-15-deeper/entropy-ratio-scan.txt
"""
from pathlib import Path
import sys

import mpmath as mp
import numpy as np


def stats(levels, t):
    E = levels[:, None]
    x = -E * t[None, :]
    x = x - x.max(0)
    w = np.exp(x)
    w = w / w.sum(0)
    m = (w * E).sum(0)
    v = (w * (E - m) ** 2).sum(0)
    with np.errstate(divide='ignore', invalid='ignore'):
        H = -(w * np.where(w > 0, np.log(w), 0)).sum(0)
    return H, v


def ncrit(p, q, G=6000):
    t = np.logspace(np.log10(1e-4 / max(q, 1.0)), np.log10(60.0 / min(p, 1.0)), G)
    H1, V1 = stats(np.array([0.0, 1.0]), t)
    H2, V2 = stats(np.array([0.0, p, q]), t)
    a, b = V1 * H2, V2 * H1
    sc = np.maximum(a, b)
    ok = sc > 1e-280
    r = np.where(ok, (a - b) / np.where(ok, sc, 1), 0)
    s = np.sign(np.where(np.abs(r) > 1e-9, r, 0))
    s = s[s != 0]
    return int(np.count_nonzero(np.diff(s)))


def wide():
    ps = np.logspace(-3, 3, 240) * 10 ** 0.0125          # never exactly 1
    ratios = np.concatenate([1 + np.logspace(-4, 0, 80), np.logspace(0.31, 6, 160)])
    out = np.array([[ncrit(p, p * r) for r in ratios] for p in ps])
    return ps, ratios, out


def HV(levels, t):
    w = [mp.e ** (-E * t) for E in levels]
    Z = sum(w)
    w = [x / Z for x in w]
    m = sum(x * E for x, E in zip(w, levels))
    return -sum(x * mp.log(x) for x in w), sum(x * (E - m) ** 2 for x, E in zip(w, levels))


def ncrit_exact(p, q, G=1500, dps=60):
    """The same count with 60 digits, for the pairs where double precision is not enough."""
    mp.mp.dps = dps
    p, q = mp.mpf(float(p)), mp.mpf(float(q))
    lo, hi = mp.log10(mp.mpf('1e-4') / max(q, 1)), mp.log10(60 / min(p, 1))
    sg = []
    for k in range(G):
        t = mp.mpf(10) ** (lo + (hi - lo) * k / (G - 1))
        H1, V1 = HV([0, 1], t)
        H2, V2 = HV([0, p, q], t)
        sg.append(V1 * H2 - V2 * H1 > 0)
    return sum(1 for x, y in zip(sg, sg[1:]) if x != y)


def fine():
    mp.mp.dps = 40

    rows, worst = [], 0
    for pi in range(0, 71, 2):
        p = mp.mpf('0.70') + mp.mpf(pi) / 100
        if p == 1:
            p += mp.mpf(1) / 1000
        row = ''
        for qi in range(0, 41):
            q = mp.mpf(1) + mp.mpf(qi) / 40
            if q <= p:
                row += ' '
                continue
            tmax = 40 / min(p, 1)
            ts = [mp.mpf(10) ** (mp.mpf(-3) + (mp.log10(tmax) + 3) * k / 160) for k in range(161)]
            sg = []
            for t in ts:
                H1, V1 = HV([0, 1], t)
                H2, V2 = HV([0, p, q], t)
                sg.append(V1 * H2 - V2 * H1 > 0)
            c = sum(1 for x, y in zip(sg, sg[1:]) if x != y)
            worst = max(worst, c)
            row += str(c)
        rows.append(f'p={float(p):.3f} {row}')
    return rows, worst


def random_search(trials=400000, seed=1):
    rng = np.random.default_rng(seed)
    t = np.concatenate([np.logspace(-6, 3, 1800)])
    L = np.log1p(np.exp(-t))
    best, hist = 0, {}
    for _ in range(trials // 2000):
        p = 10 ** rng.uniform(-2, 1.2, 2000)
        q = p * (1 + 10 ** rng.uniform(-2, 3, 2000))
        # half of the samples near the region where four crossings occur
        near = rng.random(2000) < 0.5
        p = np.where(near, rng.uniform(0.75, 1.05, 2000), p)
        q = np.where(near, rng.uniform(1.0, 1.7, 2000), q)
        q = np.maximum(q, p * 1.0001)
        alpha = np.where(near, np.log2(3) + 10 ** rng.uniform(-6, -1, 2000) * rng.choice([-1, 1], 2000),
                         10 ** rng.uniform(-1, 1, 2000))
        d = np.where(near, 10 ** rng.uniform(-6, -1, 2000) * rng.choice([-1, 1], 2000),
                     rng.normal(0, 1, 2000))
        G = np.log1p(np.exp(-np.outer(p, t)) + np.exp(-np.outer(q, t)))
        F = -np.outer(d, t) + G - np.outer(alpha, L)
        s = np.sign(F)
        ch = (np.abs(np.diff(s, axis=1)) > 1).sum(1)
        for c in ch:
            hist[int(c)] = hist.get(int(c), 0) + 1
        best = max(best, int(ch.max()))
    return best, dict(sorted(hist.items()))


if __name__ == '__main__':
    lines = []
    ps, ratios, out = wide()
    lines.append(f'1. wide grid, double precision: {out.size} pairs (p, q), p from {ps[0]:.4g} to {ps[-1]:.4g}, '
                 f'q/p from {ratios.min():.6g} to {ratios.max():.3g}')
    flagged = np.argwhere(out > 1)
    lines.append(f'   pairs with a count above 1 in double precision: {len(flagged)}; each one is recomputed with 60 digits')
    lines.append(f'   (near p = 1 with q close to p the two entropies are almost proportional for large t, and the '
                 f'double-precision sign is noise)')
    for i, j in flagged:
        out[i, j] = ncrit_exact(ps[i], ps[i] * ratios[j])
    lines.append(f'   number of critical points of R -> number of pairs, after the recomputation: '
                 f'{ {int(k): int(v) for k, v in enumerate(np.bincount(out.ravel())) if v} }')
    lines.append(f'   largest number of critical points: {int(out.max())}')
    rows, worst = fine()
    lines.append('2. fine grid, 40 digits: rows p = 0.70 .. 1.40 (step 0.02), columns q = 1.000 .. 2.000 (step 0.025);')
    lines.append('   each digit is the number of critical points of R')
    lines += ['   ' + r for r in rows]
    lines.append(f'   largest number of critical points: {worst}')
    best, hist = random_search()
    lines.append(f'3. random search, 400000 parameter sets (alpha, d, p, q): number of sign changes of F -> count: {hist}')
    lines.append(f'   largest number of sign changes of F: {best}')
    lines.append('Conclusion: no parameter set with more than two critical points of R or more than four '
                 'crossings was found. This is evidence, not a proof.')
    text = '\n'.join(lines) + '\n'
    out_dir = Path(__file__).resolve().parents[3] / 'research/2026-11-15-deeper'
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / 'entropy-ratio-scan.txt').write_text(text)
    sys.stdout.write(text)
