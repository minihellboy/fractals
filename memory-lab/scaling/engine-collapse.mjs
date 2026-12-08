// Data collapse: the spanning probability of site percolation on L × L grids, and a made-up family of curves.
// Pure functions, no DOM. The Monte Carlo runs are deterministic for a given seed.
import {seededRandom} from '../engine.mjs';

export const P_C = 0.59274621;          // Newman and Ziff (2000), site percolation on the square lattice
export const NU = 4 / 3;                // the correlation length exponent in two dimensions
export const SIZES = [8, 16, 32, 64];
export const P_RANGE = [0.4, 0.8];      // the window of p that the figure shows and the mismatch uses
export const GRID_STEP = 0.001;         // the curves of the simulation are stored on this grid of p
export const TRIALS = 10000;            // samples per size

// The made-up family of the warm-up: y = Φ((p − 0.6)·L^0.5) with a logistic Φ. Its exact values are known.
export const WARM = {centre: 0.6, exponent: 0.5, width: 0.06};
export const warmShape = u => 1 / (1 + Math.exp(-u / WARM.width));
export const warmCurve = L => ({L, at: p => warmShape((p - WARM.centre) * L ** WARM.exponent)});

// ---- Site percolation on an L × L grid, the method of Newman and Ziff ----
// Sites are occupied one by one in a random order. A union–find structure joins neighbours, and each cluster
// remembers whether it touches the top row and the bottom row. The run of one sample stops at the number n of occupied sites at which an occupied
// cluster first joins the top row to the bottom row. That number is the sample's threshold.
export function createSpanRun(L, seed = 2026) {
  const N = L * L, random = seededRandom(seed);
  // edge[root] has bit 1 if the cluster touches the top row and bit 2 if it touches the bottom row
  const parent = new Int32Array(N), size = new Int32Array(N), edge = new Uint8Array(N), open = new Uint8Array(N), order = new Int32Array(N);
  const counts = new Float64Array(N + 1);     // counts[n] = number of samples whose threshold is n
  const find = i => { while (parent[i] !== i) { parent[i] = parent[parent[i]]; i = parent[i]; } return i; };
  const union = (a, b) => {
    a = find(a); b = find(b); if (a === b) return;
    if (size[a] < size[b]) [a, b] = [b, a];
    parent[b] = a; size[a] += size[b]; edge[a] |= edge[b];
  };
  function sample() {
    open.fill(0); for (let i = 0; i < N; i++) order[i] = i;
    for (let k = 0; k < N; k++) {
      // one step of a Fisher–Yates shuffle: the next site in a uniformly random order
      const j = k + Math.floor(random() * (N - k)), s = order[j]; order[j] = order[k]; order[k] = s;
      const x = s % L, y = (s - x) / L;
      open[s] = 1; parent[s] = s; size[s] = 1; edge[s] = (y === 0 ? 1 : 0) | (y === L - 1 ? 2 : 0);
      if (x > 0 && open[s - 1]) union(s, s - 1);
      if (x < L - 1 && open[s + 1]) union(s, s + 1);
      if (y > 0 && open[s - L]) union(s, s - L);
      if (y < L - 1 && open[s + L]) union(s, s + L);
      // a spanning cluster appears first when the new site joins the top to the bottom, so it contains this site
      if (edge[find(s)] === 3) return k + 1;
    }
    return N;   // not reached: a full grid always spans
  }
  const run = {L, N, seed, trials: 0, counts, step(k) { for (let i = 0; i < k; i++) { counts[sample()]++; run.trials++; } return run; }};
  return run;
}

// R_n: the share of samples that span when n sites are occupied (a sample spans from its threshold on).
export function microcanonical(run) {
  const R = new Float64Array(run.N + 1); let sum = 0;
  for (let n = 0; n <= run.N; n++) { sum += run.counts[n]; R[n] = run.trials ? sum / run.trials : 0; }
  return R;
}

// ln n! for n = 0 … N
const logFactorials = new Map();
function logFactorial(N) {
  if (!logFactorials.has(N)) { const t = new Float64Array(N + 1); for (let n = 1; n <= N; n++) t[n] = t[n - 1] + Math.log(n); logFactorials.set(N, t); }
  return logFactorials.get(N);
}
// The binomial weights C(N, n) pⁿ (1 − p)^(N − n), for n = 0 … N.
export function binomialWeights(N, p) {
  const w = new Float64Array(N + 1);
  if (p <= 0) { w[0] = 1; return w; }
  if (p >= 1) { w[N] = 1; return w; }
  const lf = logFactorial(N), lp = Math.log(p), lq = Math.log1p(-p);
  for (let n = 0; n <= N; n++) w[n] = Math.exp(lf[N] - lf[n] - lf[N - n] + n * lp + (N - n) * lq);
  return w;
}
// R(p) = Σ_n C(N, n) pⁿ (1 − p)^(N − n) R_n: from a fixed number of sites to independent sites with probability p.
// Only the terms within 9 standard deviations of the mean are summed; the others are below 10^-17.
export function canonical(R, p) {
  const N = R.length - 1;
  if (p <= 0) return R[0];
  if (p >= 1) return R[N];
  const lf = logFactorial(N), lp = Math.log(p), lq = Math.log1p(-p), mean = N * p, sd = Math.sqrt(N * p * (1 - p));
  const lo = Math.max(0, Math.floor(mean - 9 * sd - 1)), hi = Math.min(N, Math.ceil(mean + 9 * sd + 1));
  let sum = 0;
  for (let n = lo; n <= hi; n++) sum += Math.exp(lf[N] - lf[n] - lf[N - n] + n * lp + (N - n) * lq) * R[n];
  return sum;
}

// The curve of one size on the grid of p, and a function that reads it by linear interpolation.
export const gridPoints = () => Math.round((P_RANGE[1] - P_RANGE[0]) / GRID_STEP) + 1;
export function curveOf(run) {
  const R = microcanonical(run), n = gridPoints(), ys = new Float64Array(n);
  for (let k = 0; k < n; k++) ys[k] = canonical(R, P_RANGE[0] + k * GRID_STEP);
  return {L: run.L, ys, at: p => interpolate(ys, p)};
}
export function interpolate(ys, p) {
  const t = (p - P_RANGE[0]) / GRID_STEP, k = Math.max(0, Math.min(ys.length - 2, Math.floor(t))), f = t - k;
  return ys[k] + (ys[k + 1] - ys[k]) * f;
}

// ---- The rescaled axis and the mismatch ----
// u = (p − c)·L^a. The part of the u axis where every curve has data, for p in P_RANGE.
export const rescale = (p, L, c, a) => (p - c) * L ** a;
export function overlap(curves, c, a) {
  const lo = Math.max(...curves.map(k => rescale(P_RANGE[0], k.L, c, a))), hi = Math.min(...curves.map(k => rescale(P_RANGE[1], k.L, c, a)));
  return hi > lo ? [lo, hi] : null;
}
// The mismatch: the root mean square distance of the curves from their mean, at `points` equally spaced values of u
// in the overlap. It is 0 exactly when the curves agree at all these points.
export function mismatch(curves, c, a, points = 100) {
  const range = overlap(curves, c, a); if (!range) return NaN;
  const [lo, hi] = range; let sum = 0;
  for (let j = 0; j < points; j++) {
    const u = lo + (hi - lo) * (j + .5) / points, ys = curves.map(k => k.at(c + u * k.L ** -a));
    const mean = ys.reduce((s, y) => s + y, 0) / ys.length;
    sum += ys.reduce((s, y) => s + (y - mean) ** 2, 0) / ys.length;
  }
  return Math.sqrt(sum / points);
}

// The centre c and exponent a with the least mismatch: a coarse grid, then two finer grids around the best point.
export const C_RANGE = [0.55, 0.65], A_RANGE = [0, 1.5];
export function bestFit(curves) {
  let best = {c: NaN, a: NaN, mismatch: Infinity};
  const search = (c0, c1, nc, a0, a1, na) => {
    for (let i = 0; i <= nc; i++) for (let j = 0; j <= na; j++) {
      const c = c0 + (c1 - c0) * i / nc, a = a0 + (a1 - a0) * j / na;
      if (c < C_RANGE[0] || c > C_RANGE[1] || a < A_RANGE[0] || a > A_RANGE[1]) continue;
      const m = mismatch(curves, c, a, 60); if (m < best.mismatch) best = {c, a, mismatch: m};
    }
  };
  search(C_RANGE[0], C_RANGE[1], 50, .05, A_RANGE[1], 29);
  let {c, a} = best; search(c - .002, c + .002, 20, a - .05, a + .05, 20);
  ({c, a} = best); search(c - .0002, c + .0002, 20, a - .005, a + .005, 10);
  return {...best, mismatch: mismatch(curves, best.c, best.a)};
}

// The crossing probability of every size at one value of p.
export const valuesAt = (curves, p) => curves.map(k => k.at(p));

// ---- Exact results for small grids, used by the tests ----
// Does the set of occupied sites (bit i of mask = site i) join the top row to the bottom row?
export function spansMask(L, mask) {
  const seen = new Uint8Array(L * L), stack = [];
  for (let x = 0; x < L; x++) if (mask & (1 << x)) { seen[x] = 1; stack.push(x); }
  while (stack.length) {
    const s = stack.pop(), x = s % L, y = (s - x) / L;
    if (y === L - 1) return true;
    for (const t of [x > 0 ? s - 1 : -1, x < L - 1 ? s + 1 : -1, y > 0 ? s - L : -1, y < L - 1 ? s + L : -1])
      if (t >= 0 && !seen[t] && (mask & (1 << t))) { seen[t] = 1; stack.push(t); }
  }
  return false;
}
// For every n, the exact share of the sets of n occupied sites that span (all 2^(L²) sets; L ≤ 4).
export function exactMicrocanonical(L) {
  const N = L * L, span = new Float64Array(N + 1), all = new Float64Array(N + 1);
  for (let mask = 0; mask < 2 ** N; mask++) {
    let n = 0; for (let m = mask; m; m &= m - 1) n++;
    all[n]++; if (spansMask(L, mask)) span[n]++;
  }
  return span.map((s, n) => s / all[n]);
}

// ---- One grid, for the pictures: one random number per cell ----
// Cell i is open at the setting p when values[i] < p. Raising p opens the cells in the order of their numbers, so the
// grids for all p come from one list of numbers, and from one order of the cells.
export function cellValues(L, seed = 2026) {
  const random = seededRandom(seed), v = new Float64Array(L * L);
  for (let i = 0; i < v.length; i++) v[i] = random();
  return v;
}
// The cells sorted by their numbers: the order in which they open as p grows.
export const openingOrder = values => Int32Array.from(values.keys()).sort((a, b) => values[a] - values[b]);
// The number of cells that are open at the setting p.
export function openCount(values, p) { let n = 0; for (const v of values) if (v < p) n++; return n; }

// Union–find with union by size and path halving; edge[root] has bit 1 for the top row and bit 2 for the bottom row.
function unionFind(L) {
  const N = L * L, parent = new Int32Array(N), size = new Int32Array(N), edge = new Uint8Array(N), open = new Uint8Array(N);
  const find = i => { while (parent[i] !== i) { parent[i] = parent[parent[i]]; i = parent[i]; } return i; };
  const union = (a, b) => { a = find(a); b = find(b); if (a === b) return; if (size[a] < size[b]) [a, b] = [b, a]; parent[b] = a; size[a] += size[b]; edge[a] |= edge[b]; };
  // open cell s and join it to its open neighbours; returns true if the cluster of s now joins the top to the bottom
  const openCell = s => {
    const x = s % L, y = (s - x) / L;
    open[s] = 1; parent[s] = s; size[s] = 1; edge[s] = (y === 0 ? 1 : 0) | (y === L - 1 ? 2 : 0);
    if (x > 0 && open[s - 1]) union(s, s - 1);
    if (x < L - 1 && open[s + 1]) union(s, s + 1);
    if (y > 0 && open[s - L]) union(s, s - L);
    if (y < L - 1 && open[s + L]) union(s, s + L);
    return edge[find(s)] === 3;
  };
  return {N, open, size, edge, find, openCell};
}

// The clusters after the first n cells of the order are open. kind[i] is 0 for a closed cell, 1 for an open cell,
// 2 for a cell of the largest cluster when no cluster spans, and 3 for a cell of a spanning cluster.
export function clustersAfter(L, order, n) {
  const uf = unionFind(L);
  for (let k = 0; k < n; k++) uf.openCell(order[k]);
  const kind = new Uint8Array(uf.N);
  let spans = false, biggest = -1, largest = 0;
  for (let i = 0; i < uf.N; i++) if (uf.open[i]) {
    const r = uf.find(i);
    if (uf.edge[r] === 3) spans = true;
    if (uf.size[r] > largest) { largest = uf.size[r]; biggest = r; }
  }
  for (let i = 0; i < uf.N; i++) if (uf.open[i]) {
    const r = uf.find(i);
    kind[i] = uf.edge[r] === 3 ? 3 : !spans && r === biggest ? 2 : 1;
  }
  return {kind, spans, largest, open: n};
}
// The threshold of one order: the least n at which the first n cells contain a cluster from the top to the bottom.
export function firstSpan(L, order) {
  const uf = unionFind(L);
  for (let k = 0; k < order.length; k++) if (uf.openCell(order[k])) return k + 1;
  return order.length;
}
// A uniformly random order of the cells, from a seed (Fisher–Yates).
export function shuffledOrder(L, seed = 2026) {
  const random = seededRandom(seed), order = Int32Array.from({length: L * L}, (_, i) => i);
  for (let k = order.length - 1; k > 0; k--) { const j = Math.floor(random() * (k + 1)); [order[k], order[j]] = [order[j], order[k]]; }
  return order;
}
