// The dust of zeros: a simple random walk, the steps where it returns to zero, a box count of that set, the first
// return time and the longest gap between returns. Pure functions, no DOM; every walk comes from a seeded generator.
import {seededRandom, logSlope} from './engine.mjs';

// ——— The walk ———
// A source of fair ±1 steps. One call of the seeded generator gives 32 random bits, and each bit is one step.
export function coin(seed) {
  const random = seededRandom(seed);
  let bits = 0, left = 0;
  return () => {
    if (!left) { bits = Math.floor(random() * 4294967296) >>> 0; left = 32; }
    const b = bits & 1; bits >>>= 1; left--;
    return b ? 1 : -1;
  };
}

// The positions s[0 … L] of a walk with s[0] = 0 and s[t] = s[t − 1] ± 1.
export function walk(L, seed = 1) {
  const step = coin(seed), s = new Int32Array(L + 1);
  for (let t = 1; t <= L; t++) s[t] = s[t - 1] + step();
  return s;
}

// The program of the chapter: the steps t = 1 … L with s[t] = 0. The start t = 0 is not recorded.
export function zeros(s) {
  const z = [];
  for (let t = 1; t < s.length; t++) if (s[t] === 0) z.push(t);
  return z;
}

// ——— Exact probabilities ———
// u(m) = P(s[2m] = 0) = C(2m, m) / 4^m, by the recurrence u(m) = u(m − 1) · (2m − 1) / (2m). Exact to rounding.
export function u(m) {
  let p = 1;
  for (let k = 1; k <= m; k++) p *= (2 * k - 1) / (2 * k);
  return p;
}
// u(0 … M) in one pass.
export function uTable(M) {
  const t = new Float64Array(M + 1); t[0] = 1;
  for (let k = 1; k <= M; k++) t[k] = t[k - 1] * (2 * k - 1) / (2 * k);
  return t;
}
// The first return time T = the first t ≥ 1 with s[t] = 0. Its tail is P(T > 2m) = u(m), and
// P(T = 2m) = f(m) = u(m) / (2m − 1) = u(m − 1) − u(m) for m ≥ 1.
export const tail = m => u(m);
export const firstReturn = m => u(m) / (2 * m - 1);
// The approximation of the tail by Stirling's formula: u(m) ~ 1 / √(π m).
export const tailAsymptote = m => 1 / Math.sqrt(Math.PI * m);
// E[min(T, 2M)] = Σ_{k=0}^{2M−1} P(T > k) = 2 Σ_{m=0}^{M−1} u(m): it grows without bound with M, so E[T] = ∞.
export function truncatedMean(M) {
  const t = uTable(M); let s = 0;
  for (let m = 0; m < M; m++) s += 2 * t[m];
  return s;
}

// The expected number of returns in the steps 1 … L: Σ_{m=1}^{⌊L/2⌋} u(m) = (2M + 1) u(M) − 1 with M = ⌊L/2⌋.
export function expectedReturns(L) {
  const M = Math.floor(L / 2);
  return (2 * M + 1) * u(M) - 1;
}
export const expectedReturnsSum = L => { const t = uTable(Math.floor(L / 2)); let s = 0; for (let m = 1; m < t.length; m++) s += t[m]; return s; };

// ——— Exact values by enumeration (for small cases): all 2^L walks of length L ———
// Returns the number of walks with no return in 1 … L, and the total number of returns over all walks.
export function enumerate(L) {
  let away = 0, returns = 0;
  for (let w = 0; w < 2 ** L; w++) {
    let s = 0, hit = 0;
    for (let t = 0; t < L; t++) { s += (w >> t) & 1 ? 1 : -1; if (s === 0) hit++; }
    if (!hit) away++;
    returns += hit;
  }
  return {walks: 2 ** L, away, returns};
}

// ——— Box counting ———
// Cut the steps 1 … L into boxes of b steps (box j holds the steps jb + 1 … (j + 1)b) and count the boxes that hold
// a recorded zero. z is sorted.
export function boxCount(z, b) {
  let n = 0, last = -1;
  for (const t of z) { const j = Math.floor((t - 1) / b); if (j !== last) { n++; last = j; } }
  return n;
}
// The counts for b = 1, 2, 4, …, L (L a power of 2). δ = b / L is the box size as a fraction of the run.
export function boxCurve(z, L) {
  const rows = [];
  for (let b = 1; b <= L; b *= 2) rows.push({b, delta: b / L, count: boxCount(z, b)});
  return rows;
}
// The fitted slope of ln N(δ) against ln δ over the boxes of FIT[0] … FIT[1] steps. Below 8 steps the lattice shows
// (a box of 1 or 2 steps holds at most one even step, so N(1) = N(2)); above L/16 there are too few boxes.
export const FIT = [8, 4096];
export function boxSlope(rows, [lo, hi] = FIT) {
  const use = rows.filter(r => r.b >= lo && r.b <= hi && r.count > 0);
  return logSlope(use.map(r => r.delta), use.map(r => r.count));
}

// ——— First return times by simulation ———
// A sampler of T: each call runs one fresh walk from 0 until it returns, or until `cap` steps; it returns T, or
// Infinity if the walk is still away after cap steps. All walks of one seed share one stream of coin flips.
export function returnSampler(seed, cap) {
  const step = coin(seed);
  return () => {
    let s = step();
    for (let t = 1; t < cap; t++) { s += step(); if (s === 0) return t + 1; }
    return Infinity;
  };
}
// n return times at once (for tests and Node).
export function returnTimes(n, seed, cap) {
  const next = returnSampler(seed, cap), ts = new Float64Array(n);
  for (let i = 0; i < n; i++) ts[i] = next();
  return ts;
}
// The fraction of the times that are > k.
export function fractionAbove(ts, k, count = ts.length) {
  let a = 0;
  for (let i = 0; i < count; i++) if (ts[i] > k) a++;
  return count ? a / count : NaN;
}
// The points of the tail plot: 2m = 2, 4, 8, … up to the cap, and between them a point at about √2 times each.
export function tailSteps(cap) {
  const ks = [];
  for (let k = 2; k <= cap; k *= 2) { ks.push(k); const mid = 2 * Math.round(k * Math.SQRT2 / 2); if (mid < cap && mid > k) ks.push(mid); }
  return ks;
}

// ——— Gaps ———
// The stretches between consecutive zeros, with the start t = 0 and the end t = L as boundaries. The last stretch
// is open: the walk has not come back yet. Returns the gaps [from, to] and the longest one.
export function gaps(z, L) {
  const cuts = [0, ...z.filter(t => t < L), L], list = [];
  for (let i = 1; i < cuts.length; i++) list.push([cuts[i - 1], cuts[i]]);
  let best = list[0];
  for (const g of list) if (g[1] - g[0] > best[1] - best[0]) best = g;
  return {list, longest: best, share: (best[1] - best[0]) / L};
}
export const longestShare = (L, seed) => gaps(zeros(walk(L, seed)), L).share;

// The share of the longest gap in `runs` walks of L steps with the seeds 1 … runs.
export const SHARE = {L: 4096, runs: 1000};
export function shares({L = SHARE.L, runs = SHARE.runs} = {}) {
  const out = new Float64Array(runs);
  for (let i = 0; i < runs; i++) out[i] = longestShare(L, i + 1);
  return out;
}
export function shareSummary(xs) {
  let mean = 0, half = 0;
  for (const x of xs) { mean += x; if (x > .5) half++; }
  return {mean: mean / xs.length, aboveHalf: half / xs.length};
}

// ——— Windows for the zoom ———
// The window of length w whose centre is the zero nearest to `at`, kept inside [lo, hi]. z is sorted.
export function windowAt(z, at, w, lo, hi) {
  let best = null;
  for (const t of z) if (t >= lo && t <= hi && (best === null || Math.abs(t - at) < Math.abs(best - at))) best = t;
  const c = best === null ? at : best;
  const a = Math.max(lo, Math.min(hi - w, Math.round(c - w / 2)));
  return {from: a, to: a + w, centre: c};
}
export const countIn = (z, a, b) => z.reduce((n, t) => n + (t > a && t <= b ? 1 : 0), 0);
