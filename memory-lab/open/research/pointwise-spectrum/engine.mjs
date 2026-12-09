// The Assouad spectrum at one point: the mathematics behind the figures of this page. No DOM here.
// Sizes are powers of two: a window has the half-side R = 2^(-θu), a cell has the side r = 2^(-u).
// The exponent of a count N is log2 N / (u (1 - θ)), as in lean/Fractals/Pointwise/Basic.lean.

// ---- The comb: the segments [0, 1] × {1/n} for n = 1, 2, … and the segment [0, 1] × {0} ------------------------

// The first line that is at most one cell above the next line: the least n with n (n + 1) ≥ 2^u.
export function firstMerged(u) {
  const inv = 2 ** u;
  let n = Math.max(1, Math.floor((Math.sqrt(1 + 4 * inv) - 1) / 2));
  while (n * (n + 1) < inv) n++;
  while (n > 1 && (n - 1) * n >= inv) n--;
  return n;
}

// The rows of cells (height 2^-u) that hold a line of the comb with height in [lo, hi].
// lines: [first n, last n] of the lines that are more than one cell apart, so each has its own row (or null).
// band: [bottom row, top row] of the rows under them, which are all occupied (or null). rows: the number of rows.
export function combRows(lo, hi, u) {
  const inv = 2 ** u, zero = lo <= 0;
  hi = Math.min(hi, 1);
  if (hi <= 0) return {lines: null, band: zero && hi === 0 ? [0, 0] : null, rows: zero && hi === 0 ? 1 : 0};
  const nMin = Math.max(1, Math.ceil(1 / hi)), nMax = zero ? Infinity : Math.floor(1 / lo);
  if (nMin > nMax) return {lines: null, band: null, rows: 0};
  const nStar = firstMerged(u);
  const last = Math.min(nStar - 1, nMax), lines = last >= nMin ? [nMin, last] : null;
  const first = Math.max(nStar, nMin);
  const band = first <= nMax ? [zero ? 0 : Math.floor(inv / nMax), Math.floor(inv / first)] : null;
  return {lines, band, rows: (lines ? last - nMin + 1 : 0) + (band ? band[1] - band[0] + 1 : 0)};
}

// The cells of side 2^-u that the comb occupies in the square window about the point (c, 1/n0), or (c, 0) for n0 = 0.
export function combCount({theta, u, n0 = 0, c = .5}) {
  const R = 2 ** (-theta * u), inv = 2 ** u, y0 = n0 ? 1 / n0 : 0;
  const cols = Math.floor(Math.min(1, c + R) * inv) - Math.floor(Math.max(0, c - R) * inv) + 1;
  const part = combRows(y0 - R, y0 + R, u);
  return {...part, cols, N: cols * part.rows, R, r: 1 / inv, y0};
}

// The pointwise Assouad spectrum of the comb at a point of the bottom segment.
export const combSpectrum = theta => Math.min(2, 1 + 1 / (2 * (1 - theta)));

// log2 of the count against log2 (R/r) = (1 - θ) u, for u = from, from + step, …, to.
export function combSeries(theta, {from = 6, to = 50, step = 1, n0 = 0} = {}) {
  const out = [];
  for (let u = from; u <= to; u += step) out.push({u, x: (1 - theta) * u, y: Math.log2(combCount({theta, u, n0}).N)});
  return out;
}

// The slope of the least-squares line through the points (x, y).
export function fitSlope(points) {
  const n = points.length, mx = points.reduce((s, p) => s + p.x, 0) / n, my = points.reduce((s, p) => s + p.y, 0) / n;
  let a = 0, b = 0;
  for (const p of points) { a += (p.x - mx) * (p.y - my); b += (p.x - mx) ** 2; }
  return {slope: a / b, at: x => my + a / b * (x - mx)};
}

// ---- A set without a rule, for the two counting rules ------------------------------------------------------------

// A square is cut into four, and each part is kept with probability keep; this is done `levels` times.
// Returns the kept squares of the last level as cells [i, j] of the grid with 2^levels cells on a side.
export function dust(levels = 6, keep = .72, seed = 7) {
  let s = seed >>> 0;
  const random = () => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s / 2 ** 32; };
  let cells = [[0, 0]];
  for (let l = 0; l < levels; l++) {
    const next = [];
    for (const [i, j] of cells) for (const [a, b] of [[0, 0], [1, 0], [0, 1], [1, 1]]) if (random() < keep) next.push([2 * i + a, 2 * j + b]);
    cells = next;
  }
  return cells;
}

// The cells of the grid with 2^level cells on a side that hold a square of the dust inside the window
// |x - cx| ≤ R, |y - cy| ≤ R (the centre of a small square decides). Returns a Set of keys i * 4096 + j.
export function dustCells(cells, levels, level, {cx = .5, cy = .5, R = 1} = {}) {
  const fine = 2 ** levels, shift = levels - level, out = new Set();
  for (const [i, j] of cells) {
    const x = (i + .5) / fine, y = (j + .5) / fine;
    if (Math.abs(x - cx) <= R && Math.abs(y - cy) <= R) out.add((i >> shift) * 4096 + (j >> shift));
  }
  return out;
}

// ---- The two rules, and the functions that obey them --------------------------------------------------------------

// The least and the greatest value at θ of a function that obeys the two rules and has the value v at θ0.
// (lowerEnvelope is the function of the same name in lean/Fractals/Pointwise/Shape.lean.)
export function lowerEnvelope(d, t0, v, t) {
  const h = (1 - t0) * v;
  return (t <= t0 ? h : Math.max(0, d - t * (d - h) / t0)) / (1 - t);
}
export function upperEnvelope(d, t0, v, t) {
  const h = (1 - t0) * v;
  return Math.min(d, (t <= t0 ? d - t * (d - h) / t0 : h) / (1 - t));
}

// Example functions in dimension d. witness: a pair [η, θ] at which the third rule fails.
export const EXAMPLES = {
  flat: {name: 'Constant', phi: d => () => .63 * d},
  comb: {name: 'Comb', phi: d => t => Math.min(d, d / 2 + d / (4 * (1 - t)))},
  line: {name: 'Line', phi: d => t => d * (1 - t), witness: [.25, .5]},
  drop: {name: 'Fast drop', phi: d => t => d * Math.max(0, 1 - t / .4) / (1 - t), witness: [.2, .5]},
  wave: {name: 'Wave', phi: d => t => d * (.5 + Math.sin(Math.log(1 / (1 - t))) / 4)}
};
// The two sides of the third rule at the pair η < θ.
export const thirdSides = (phi, eta, theta) => ({eta, theta, left: (1 - eta) * phi(eta), right: (theta - eta) * phi(eta / theta) + (1 - theta) * phi(theta)});

// Do the two rules hold on a grid of n parameters? Rule 1: (1 - θ) φ(θ) does not increase.
// Rule 2: (d - (1 - θ) φ(θ)) / θ does not increase.
export function checkRules(phi, d, n = 400, tol = 1e-9) {
  let rule1 = true, rule2 = true, range = true, g0 = Infinity, h0 = Infinity;
  for (let i = 1; i <= n; i++) {
    const t = i / (n + 1), v = phi(t), g = (1 - t) * v, h = (d - g) / t;
    if (v < -tol || v > d + tol) range = false;
    if (g > g0 + tol) rule1 = false;
    if (h > h0 + tol) rule2 = false;
    g0 = g; h0 = h;
  }
  return {range, rule1, rule2};
}

// The third rule (Rutar): (1 - η) φ(η) ≤ (θ - η) φ(η/θ) + (1 - θ) φ(θ) for η < θ.
// Tests the pairs of a grid; returns the number of pairs and the pair where the left side exceeds the right side most.
export function thirdRule(phi, n = 99, tol = 1e-9) {
  let worst = {gap: -Infinity}, pairs = 0;
  for (let j = 2; j <= n; j++) for (let i = 1; i < j; i++) {
    const eta = i / (n + 1), theta = j / (n + 1);
    const left = (1 - eta) * phi(eta), right = (theta - eta) * phi(eta / theta) + (1 - theta) * phi(theta);
    pairs++;
    if (left - right > worst.gap) worst = {gap: left - right, eta, theta, left, right};
  }
  return {ok: worst.gap <= tol, pairs, ...worst};
}

// ---- The construction: one family of grids for each parameter ----------------------------------------------------

// The parameters in the order 1/2, 1/4, 3/4, 1/8, 3/8, …: every number of (0, 1) is close to one of them.
export function dyadic(k) {
  const level = Math.floor(Math.log2(k + 1)), first = 2 ** level - 1;
  return (2 * (k - first) + 1) / 2 ** (level + 1);
}
// The spectrum at 0 of the families with the first n parameters: the largest of their curves.
export function familiesSpectrum(d, phi, n, t) {
  let best = 0;
  for (let k = 0; k < n; k++) { const a = dyadic(k); best = Math.max(best, lowerEnvelope(d, a, phi(a), t)); }
  return best;
}

// ---- The set that hides its crowding (lean/Fractals/Pointwise/Invisible.lean) ------------------------------------

// Grid k: its corner is at the distance 2^-k from 0, its side is 2^-E and its points are 2^-T apart.
export const hiddenGrid = k => ({k, E: k * k + 2, T: (k + 2) * (k * k + 2)});

// log2 of the number of cells of side 2^-u that the whole grid j occupies.
const wholeGrid = (j, u, d) => { const {E, T} = hiddenGrid(j); return u > E ? d * Math.log2(Math.floor(2 ** (Math.min(u, T) - E)) + 1) : 0; };

// The exponent at the cell size 2^-u in the window of half-side 2^-(θu), for the centre 0 (centre = 'zero') or the
// corner of the grid k (centre = k). The count is the count of the cells up to a bounded factor: it takes each grid
// as a whole, or the part of the centre's own grid that the window holds.
export function hiddenExponent({theta, u, centre, d = 2}) {
  const w = theta * u, R = 2 ** -w;
  let N = 0;
  const add = log => { N += 2 ** log; };
  if (centre === 'zero') {
    add(0);                                                  // the point 0 and all the grids that lie in its cell
    for (let j = Math.ceil(w); j <= u; j++) add(wholeGrid(j, u, d));
  } else {
    const {E, T} = hiddenGrid(centre), own = Math.min(u, T) - Math.max(w, E);
    add(d * Math.log2((own >= 0 ? Math.floor(2 ** own) : 0) + 1));
    const p = 2 ** -centre;
    for (let j = 0; j <= u; j++) if (j !== centre && Math.abs(2 ** -j - p) <= R) add(wholeGrid(j, u, d));
    if (p <= R) add(0);
  }
  return Math.log2(N) / (u * (1 - theta));
}
// The largest exponent over the centres 0 and the corners of the grids 0, …, last.
export function hiddenBest({theta, u, d = 2, last = 9}) {
  let best = hiddenExponent({theta, u, centre: 'zero', d});
  for (let k = 0; k <= last; k++) best = Math.max(best, hiddenExponent({theta, u, centre: k, d}));
  return best;
}
