// A walk hits a wall (the gambler's ruin). The state is an integer k, the money of one player; the walls are 0 and N.
// Each step adds +1 with probability p and −1 with probability q = 1 − p, until k = 0 (ruin) or k = N (win).
// Pure functions, no DOM. The walks are made with a seeded generator, so a figure and its test see the same walks.
import {seededRandom} from './engine.mjs';

export const N_WALK = 48;          // the walls of the live figures: 0 and 48
export const N_BIAS = 200;         // the walls of the small multiples on bias

// The exact probability of ruin from k: u_k = ((q/p)^k − (q/p)^N) / (1 − (q/p)^N), and u_k = 1 − k/N for p = 1/2.
// For q/p > 1 the powers are divided by (q/p)^N first, so that a large N does not overflow.
export function ruinExact(k, N, p) {
  if (k <= 0) return 1;
  if (k >= N) return 0;
  if (Math.abs(p - .5) < 1e-12) return 1 - k / N;
  const lr = Math.log((1 - p) / p);              // ln(q/p)
  if (lr > 0) {
    // (r^{k−N} − 1) / (r^{−N} − 1), with both powers ≤ 1
    return (Math.exp((k - N) * lr) - 1) / (Math.exp(-N * lr) - 1);
  }
  // r < 1: r^k and r^N are ≤ 1 already; expm1 keeps the digits when r is close to 1
  return (Math.exp(k * lr) - Math.exp(N * lr)) / -Math.expm1(N * lr);
}
export const ruinCurve = (N, p) => Array.from({length: N + 1}, (_, k) => ruinExact(k, N, p));

// The exact mean number of steps until a wall: D_k = k(N − k) for p = 1/2, and otherwise
// D_k = (k − N · (1 − u_k)) / (q − p), where 1 − u_k is the probability to reach N.
export function durationExact(k, N, p) {
  if (k <= 0 || k >= N) return 0;
  if (Math.abs(p - .5) < 1e-12) return k * (N - k);
  return (k - N * (1 - ruinExact(k, N, p))) / (1 - 2 * p);
}

// Solve the linear system x_k = p x_{k+1} + q x_{k−1} + c for k = 1 … N − 1, with x_0 = a and x_N = b,
// by Gaussian elimination on the tridiagonal matrix (the Thomas algorithm). c = 0, a = 1, b = 0 gives u;
// c = 1, a = b = 0 gives D. Independent of the closed forms, for the tests.
export function solveChain(N, p, {a = 1, b = 0, c = 0} = {}) {
  const q = 1 - p, n = N - 1;
  // row k (1 … N−1):  −q x_{k−1} + x_k − p x_{k+1} = c
  const cp = new Float64Array(n), dp = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const lower = i > 0 ? -q : 0, upper = i < n - 1 ? -p : 0;
    let rhs = c; if (i === 0) rhs += q * a; if (i === n - 1) rhs += p * b;
    const m = 1 - lower * (i > 0 ? cp[i - 1] : 0);
    cp[i] = upper / m; dp[i] = (rhs - lower * (i > 0 ? dp[i - 1] : 0)) / m;
  }
  const x = new Float64Array(N + 1); x[0] = a; x[N] = b;
  for (let i = n - 1; i >= 0; i--) x[i + 1] = dp[i] - cp[i] * (i < n - 1 ? x[i + 2] : 0);
  return x;
}

// ——— Value iteration: solve u_k = p u_{k+1} + q u_{k−1} as a program ———
// Start from u = (1, 0, 0, …, 0) and sweep k = 1 … N − 1 again and again, each time replacing u_k by the right side
// with the newest values (Gauss–Seidel). Because each updated u_k is reused at once, pass 1 already carries q^k across the whole array.
export function startVector(N) { const u = new Float64Array(N + 1); u[0] = 1; return u; }
export function gaussSeidelPass(u, p) {
  const q = 1 - p, N = u.length - 1;
  for (let k = 1; k < N; k++) u[k] = p * u[k + 1] + q * u[k - 1];
  return u;
}
export function maxError(u, p) {
  const N = u.length - 1; let e = 0;
  for (let k = 0; k <= N; k++) e = Math.max(e, Math.abs(u[k] - ruinExact(k, N, p)));
  return e;
}
// The vector after `passes` passes.
export function afterPasses(N, p, passes) {
  const u = startVector(N);
  for (let i = 0; i < passes; i++) gaussSeidelPass(u, p);
  return u;
}
// The number of passes until the largest error is below tol.
export function passesTo(N, p, tol, limit = 1e6) {
  const u = startVector(N);
  for (let i = 1; i <= limit; i++) { gaussSeidelPass(u, p); if (maxError(u, p) < tol) return i; }
  return Infinity;
}

// ——— Random walks ———
// One walk from k: the list of states until a wall (if keep), its end (0 or N) and its number of steps T.
// limit stops a walk that has not ended; with p = 1/2 and N = 48 the walls are reached long before.
export function walk(k, N, p, random, keep = true, limit = 1e7) {
  const path = keep ? [k] : null; let x = k, t = 0;
  while (x > 0 && x < N && t < limit) { x += random() < p ? 1 : -1; t++; if (keep) path.push(x); }
  return {path, end: x, steps: t};
}

// `count` walks from the same start with one seeded generator. The first `keep` walks keep their paths.
export function sampleWalks(k, N, p, count, seed = 1, keep = count) {
  const random = seededRandom(seed), walks = [];
  let ruined = 0, total = 0, longest = 0;
  for (let i = 0; i < count; i++) {
    const w = walk(k, N, p, random, i < keep);
    walks.push(w);
    if (w.end === 0) ruined++;
    total += w.steps; longest = Math.max(longest, w.steps);
  }
  return {walks, ruined, count, fraction: ruined / count, mean: total / count, longest};
}

// The same as sampleWalks without the paths, in slices: each next() runs `chunk` more walks and returns the
// summary so far, with the stopping times. Used by the histogram, which fills while the figure is on screen.
export function* durationStudy(k, N, p, count, seed = 1, chunk = 50) {
  const random = seededRandom(seed), steps = [];
  let total = 0, ruined = 0, longest = 0;
  while (steps.length < count) {
    const stop = Math.min(count, steps.length + chunk);
    while (steps.length < stop) {
      const w = walk(k, N, p, random, false);
      steps.push(w.steps); total += w.steps; longest = Math.max(longest, w.steps); if (w.end === 0) ruined++;
    }
    const summary = {steps, count: steps.length, mean: total / steps.length, longest, ruined};
    if (steps.length < count) yield summary; else return summary;
  }
}
export function runDurations(k, N, p, count, seed = 1) {
  const it = durationStudy(k, N, p, count, seed); let s;
  do s = it.next(); while (!s.done);
  return s.value;
}

// A histogram of stopping times with bins of the given width: counts[i] holds the times in [i·width, (i+1)·width).
export function histogram(steps, width) {
  let top = 0; for (const t of steps) top = Math.max(top, t);
  const counts = new Array(Math.floor(top / width) + 1).fill(0);
  for (const t of steps) counts[Math.floor(t / width)]++;
  return counts;
}
// The fraction of stopping times above c times the mean.
export const fractionAbove = (steps, limit) => steps.filter(t => t > limit).length / steps.length;

// The settings of the figures, shared with the tests.
export const WALKS = {N: N_WALK, p: .5, k: 13, count: 200, seed: 1};
export const DURATIONS = {N: N_WALK, p: .5, k: 24, count: 2000, seed: 1};
export const ITERATION = {N: N_WALK, ps: [.5, .49, .47], tol: 1e-4};
export const BIAS = {N: N_BIAS, ps: [.5, .49, .45], k: 100};
