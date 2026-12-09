// The mathematics behind the page "The spectrum at one point: five further results". Pure functions, no drawing.
// The statements and proofs are in research/2026-12-09-pointwise/five-directions.md (a copy is among the downloads).

// ---- Step 1: the best error at a point --------------------------------------------------------------------------
// A profile is G(θ) = log N / log(1/r) for the window R = r^θ and the cell size r: G(θ) = (1 − θ) φ(θ).
export const SETS = {
  lines1: {name: 'segments at the heights 1/n', p: 1, G: t => Math.min(2 - 2 * t, 1.5 - t)},
  lines2: {name: 'segments at the heights 1/n²', p: 2, G: t => Math.min(2 - 2 * t, 4 / 3 - t)},
  segment: {name: 'one segment', G: t => 1 - t},
  plane: {name: 'the full plane', G: t => 2 - 2 * t}
};

// The crossing of the line 2αθ and a profile that does not increase: the parameter, the exponent Λ of the error
// r^Λ, and the dimension that counts, φ(θ*) = G(θ*) / (1 − θ*).
export function crossing(alpha, G) {
  let lo = 0, hi = 1;
  for (let i = 0; i < 60; i++) { const mid = (lo + hi) / 2; if (2 * alpha * mid <= G(mid)) lo = mid; else hi = mid; }
  const theta = (lo + hi) / 2;
  return {theta, rate: 2 * alpha * theta, dim: G(theta) / (1 - theta)};
}
export const classicalRate = (s, alpha) => 2 * alpha * s / (2 * alpha + s);
// The closed form for the segments at the heights n^(−p), at a point of the bottom segment.
export const linesRate = (p, alpha) => alpha <= 1 / p ? 2 * alpha / (1 + alpha) : 2 * alpha * (p + 2) / ((p + 1) * (2 * alpha + 1));

// The rows of grid cells (of side 2^−u) that the segments at the heights n^(−p) and 0 meet: sorted row numbers.
export function lineRows(u, p) {
  const inv = 2 ** u, rows = new Set([0]), last = Math.ceil((2 * inv) ** (1 / p)) + 2;
  for (let n = 1; n <= last; n++) rows.add(Math.round(inv / n ** p));
  return Float64Array.from(rows).sort();
}
// The least mean squared error of the mean over a window at the bottom point, over all windows. The data points are
// the grid points of the occupied rows; the function is |y − x|^α (the worst case); the noise has variance 1.
// rows = null: one segment. rows = 'plane': every row.
export function bestError(u, alpha, rows) {
  const top = 2 ** (u - 1), P = new Float64Array(top + 1);
  for (let a = 1; a <= top; a++) P[a] = P[a - 1] + a ** alpha;
  const js = rows === 'plane' ? Float64Array.from({length: top + 1}, (_, j) => j) : rows ?? Float64Array.of(0);
  let best = Infinity, window = 0, k = 0, rowPart = 0;
  for (let H = 1; H <= top; H++) {
    while (k < js.length && js[k] <= H) { const j = js[k]; rowPart += (2 * j + 1) * j ** alpha - 2 * P[j]; k++; }
    const count = k * (2 * H + 1), bias = (rowPart + 2 * k * P[H]) / count * 2 ** (-u * alpha), mse = bias * bias + 1 / count;
    if (mse < best) { best = mse; window = H / 2 ** u; }
  }
  return {error: best, window};
}
// The exponent that the exact errors show between two cell sizes.
export function measuredRate(key, alpha, u0 = 12, u1 = 16) {
  const rows = u => key === 'plane' ? 'plane' : key === 'segment' ? null : lineRows(u, SETS[key].p);
  return (Math.log2(bestError(u0, alpha, rows(u0)).error) - Math.log2(bestError(u1, alpha, rows(u1)).error)) / (u1 - u0);
}

// ---- Step 2: the cusp 0 ≤ y ≤ t^a ----------------------------------------------------------------------------------
// The grid cells of side 2^−u that the cusp meets in the window of radius 2^−v about its tip: the count N, and the
// estimate of the dimension from the distances of all these cells to the tip (Levina and Bickel).
export function cuspCount(u, v, a) {
  const H = 2 ** (u - v), r = 2 ** -u;
  let N = 0, logs = 0;
  for (let i = 0; i <= H; i++) { const c = Math.floor((i * r) ** a / r + 1e-9) + 1; N += c; if (i > 0) logs += c * Math.log(H / i); }
  return {N, estimate: (N - 2) / logs};
}
export const cuspGrowth = (u, v, a) => Math.log2(cuspCount(u, v - 1, a).N / cuspCount(u, v, a).N);

// ---- Step 3: level sets for a measure on sequences of two digits ------------------------------------------------------
// The digits have the weights p and 1 − p (p > 1/2). g = −log2 (weight). f is the classical spectrum.
export function bernoulli(p) {
  const gmin = -Math.log2(p), gmax = -Math.log2(1 - p);
  const H = q => q <= 0 || q >= 1 ? 0 : -(q * Math.log2(q) + (1 - q) * Math.log2(1 - q));
  return {p, gmin, gmax, mean: (gmin + gmax) / 2, f: a => H((a - gmin) / (gmax - gmin))};
}
// The Hausdorff dimension of the set of points where the spectrum of the measure at the parameter θ is a.
export const levelDim = (B, theta, a) => a <= B.mean ? B.f(a) : theta + (1 - theta) * B.f(a);

// ---- Step 4: the blocks above a segment --------------------------------------------------------------------------
export const TARGETS = {
  step: {name: '1 on the left, 2 on the right', psi: x => x < .5 ? 1 : 2},
  ramp: {name: 'from 1 to 2', psi: x => 1 + x},
  mid: {name: '3/2 at every point', psi: () => 1.5}
};
// The block for the value v on a level with the denominator n, in the plane: 2^k points with k/n ≤ v, as a square
// grid with `side` points on each axis and the spacing (scale) / 2^n.
export function block(v, n) {
  const k = Math.min(2 * n, Math.floor(v * n + 1e-9));
  return {k, n, value: k / n, side: 2 ** Math.ceil(k / 2)};
}
// The blocks of one level of the picture: the scale is 2^−(level+1), the base points are one scale apart.
export function blocks(psi, level, n = 4) {
  const rho = 2 ** -(level + 1), out = [];
  for (let x = rho / 2; x < 1; x += rho) out.push({x, rho, ...block(psi(x), n)});
  return out;
}

// ---- Step 5: a Bedford–McMullen carpet -----------------------------------------------------------------------------
// m columns, n rows, m < n. cells = [[column, row], …].
export function carpet(m, n, cells) {
  const C = Array.from({length: m}, (_, i) => cells.filter(c => c[0] === i).length), used = C.map((c, i) => c > 0 ? i : -1).filter(i => i >= 0);
  const N = cells.length, M = used.length, Cmax = Math.max(...C), ln = Math.log, gamma = ln(m) / ln(n);
  return {m, n, cells, C, used, N, M, Cmax, gamma, logmM: ln(M) / ln(m), lognN: ln(N) / ln(n), lognM: ln(M) / ln(n),
    top: ln(Cmax) / ln(n), box: ln(M) / ln(m) + ln(N / M) / ln(n), assouad: ln(M) / ln(m) + ln(Cmax) / ln(n)};
}
// The mean of log_n C(i) when the column i has the share weights[i] of the digits.
export const columnMean = (c, weights) => c.used.reduce((s, i) => s + weights[i] * Math.log(c.C[i]) / Math.log(c.n), 0);
// The spectrum at a point where the means of log_n C over the windows of column digits are `mean`.
export function carpetSpectrum(c, mean, theta) {
  if (theta >= c.gamma) return c.logmM + mean;
  return (theta * (1 / c.gamma - 1) * mean + (1 - theta / c.gamma) * c.lognN + (1 / c.gamma - 1) * c.lognM) / (1 - theta);
}
// The Assouad spectrum of the whole carpet in the form of Fraser and Yu.
export const carpetWhole = (c, theta) => theta >= c.gamma ? c.assouad
  : (c.box - theta * (Math.log(c.N / c.Cmax) / Math.log(c.m) + Math.log(c.Cmax) / Math.log(c.n))) / (1 - theta);
// The level of the column digits that belong to a piece of level l.
export const columnLevel = (c, l) => Math.ceil(l / c.gamma - 1e-12);
// The number of pieces of level l2 in the piece of level l with the column digits cols[0], cols[1], … (product formula).
export function pieceCount(c, cols, l, l2) {
  const L = columnLevel(c, l), L2 = columnLevel(c, l2);
  let v = l2 >= L ? c.N ** (l2 - L) * c.M ** (L2 - l2) : c.M ** (L2 - L);
  for (let p = l; p < Math.min(L, l2); p++) v *= c.C[cols[p]];
  return v;
}
// The same number by a search through all digit strings (for the tests).
export function pieceCountSearch(c, cols, l, l2) {
  const L = columnLevel(c, l), L2 = columnLevel(c, l2);
  const walk = p => {
    if (p === L2) return 1;
    const fixed = p < L ? cols[p] : null;
    if (p < l2) return c.cells.filter(cell => fixed === null || cell[0] === fixed).reduce(s => s + walk(p + 1), 0);
    return fixed === null ? c.M * walk(p + 1) : walk(p + 1);
  };
  return walk(l);
}
// The carpet of the first page (Carpet.lean): two cells in the left column, one in the right.
export const CARPET = carpet(2, 3, [[0, 0], [0, 2], [1, 0]]);
// The cells of the level `depth` of a carpet, as rectangles [x, y, width, height] in the unit square.
export function carpetCells(c, depth) {
  let list = [[0, 0, 1, 1]];
  for (let d = 0; d < depth; d++) list = list.flatMap(([x, y, w, h]) => c.cells.map(([i, j]) => [x + i * w / c.m, y + j * h / c.n, w / c.m, h / c.n]));
  return list;
}
