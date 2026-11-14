// Zooming in: the numerical methods behind each exhibit, free of any drawing code.

// ---------- Covering numbers on the line ----------
// The least number of intervals of length r that cover a finite set of points. Laying each interval
// with one end on the first point not yet covered is optimal on a line.
export function coverCount(points, r) {
  const sorted = [...points].sort((a, b) => a - b); let count = 0, reach = -Infinity;
  for (const x of sorted) if (x > reach) { count++; reach = x + r; }
  return count;
}

// ---------- The sequence set F_p = {0} ∪ {1/n^p : n = 1, 2, 3, …} ----------
// Index of the largest point of the sequence that is at most x (x > 0).
export function sequenceIndex(p, x) {
  let n = Math.max(1, Math.ceil(x ** (-1 / p)));
  if (n > 2 ** 50) return n;                     // too large to correct by single steps, and exact enough
  while (n > 1 && (n - 1) ** -p <= x) n--;
  while (n ** -p > x) n++;
  return n;
}
// The largest gap between neighbouring points of F_p inside [0, R]: it is the one at the right edge.
export function sequenceGap(p, R) { const n = sequenceIndex(p, R); return n ** -p - (n + 1) ** -p; }
// The least number of intervals of length r that cover the part of F_p inside [lo, hi].
export function sequenceCover(p, lo, hi, r) {
  if (hi < 0 || hi < lo) return 0;
  if (hi === 0) return 1;
  // Where neighbours are far closer together than r, the window is as good as solid:
  // every interval advances by r, to within one part in ten thousand.
  const solid = y => p * y ** (1 + 1 / p) < r * 1e-4;
  if (solid(hi)) return Math.max(1, Math.ceil((hi - Math.max(lo, 0)) / r));
  let n = sequenceIndex(p, hi), count = 0;
  for (;;) {
    const y = n ** -p;
    if (y < lo) return count + (lo <= 0 ? 1 : 0);
    count++;
    const reach = y - r;                         // this interval covers [reach, y]
    if (reach <= 0 || reach < lo) return count;  // it covers 0, or everything left in the window
    if (solid(y)) return count + Math.ceil((reach - Math.max(lo, 0)) / r);
    // the next point to cover is the largest one strictly below reach
    let next = Math.max(n + 1, Math.floor(reach ** (-1 / p)));
    while (next > n + 1 && (next - 1) ** -p < reach) next--;
    while (next ** -p >= reach) next++;
    n = next;
  }
}
export const sequenceDimensions = p => ({lower: 0, hausdorff: 0, box: 1 / (1 + p), assouad: 1});
// Fraser and Yu, New dimension spectra (Adv. Math. 329, 2018), Corollary 6.4: the Assouad spectrum of F_p.
export const sequenceSpectrum = (p, theta) => Math.min(1 / ((1 + p) * (1 - theta)), 1);
export const sequenceTransition = p => p / (1 + p);
// The spectrum measured on the set itself: the growth of N_r(B(0, r^θ) ∩ F_p) between two mesh sizes.
// The two mesh sizes are chosen so that the window holds up to a few hundred thousand meshes.
export function measuredSequenceSpectrum(p, theta) {
  const depth = Math.min(13, 6.5 / (1 - theta)), r1 = 10 ** (3 - depth), r2 = 10 ** -depth;
  const N = r => sequenceCover(p, 0, r ** theta, r);
  return Math.log(N(r2) / N(r1)) / ((1 - theta) * Math.log(r1 / r2));
}

// ---------- Carpets ----------
// The unit square is cut into m columns and n rows, and `cells` lists the [column, row] pairs that are kept.
// Every kept cell is replaced by a copy of the whole pattern, squeezed to fit, and so on for ever.
// With m = n the limit is self-similar. With m < n it is a Bedford–McMullen carpet.
export function carpet(m, n, cells) {
  if (m > n) throw new Error('Use at most as many columns as rows.');
  const seen = new Set(), list = [];
  for (const [i, j] of cells) { const key = i * n + j; if (i >= 0 && i < m && j >= 0 && j < n && !seen.has(key)) { seen.add(key); list.push([i, j]); } }
  list.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const rows = Array.from({length: m}, (_, i) => list.filter(c => c[0] === i).map(c => c[1]));
  const counts = rows.map(r => r.length), used = counts.flatMap((c, i) => c ? [i] : []);
  return {m, n, cells: list, rows, counts, used, N: list.length, M: used.length, max: Math.max(0, ...counts), min: Math.min(...counts.filter(Boolean))};
}
// Lower, Hausdorff, box and Assouad dimensions, for m columns and n rows with m < n: Fraser 2014, Bedford and
// McMullen 1984, Mackay 2011. The four formulas are collected as Theorem 3.1 of Fraser and Yu, Assouad type
// spectra for some fractal families (Indiana Univ. Math. J. 67, 2018).
export function carpetDimensions(c) {
  const {m, n, N, M, max, min, counts} = c, lm = Math.log(m), ln = Math.log(n);
  if (m === n) { const s = Math.log(N) / lm; return {lower: s, hausdorff: s, box: s, assouad: s, transition: null}; }
  const base = Math.log(M) / lm;
  return {
    lower: base + Math.log(min) / ln,
    hausdorff: Math.log(counts.reduce((sum, k) => sum + (k ? k ** (lm / ln) : 0), 0)) / lm,
    box: base + Math.log(N / M) / ln,
    assouad: base + Math.log(max) / ln,
    transition: lm / ln
  };
}
// The Assouad spectrum of a Bedford–McMullen carpet: Theorem 3.3 of the same paper.
export function carpetSpectrum(c, theta) {
  const d = carpetDimensions(c);
  if (c.m === c.n || theta >= d.transition) return d.assouad;
  return (d.box - theta * (Math.log(c.N / c.max) / Math.log(c.m) + Math.log(c.max) / Math.log(c.n))) / (1 - theta);
}
// A picture of the carpet inside the window [x0, x0 + size] × [y0, y0 + size], res × res pixels, row 0 on top.
// The recursion follows the cells only where they meet the window, so any magnification costs the same.
export function rasterCarpet(c, x0, y0, size, res) {
  const {m, n, cells, used} = c, grid = new Uint8Array(res * res), px = size / res, x1 = x0 + size, y1 = y0 + size, full = used.length === m;
  const col = x => Math.max(0, Math.min(res - 1, Math.floor((x - x0) / px)));
  const dot = (x, y) => { if (x >= x0 && x < x1 && y >= y0 && y < y1) grid[(res - 1 - Math.floor((y - y0) / px)) * res + Math.floor((x - x0) / px)] = 1; };
  // A piece that is thinner than a pixel is a line at height y: only its columns still matter.
  const strip = (x, w, y) => {
    if (x >= x1 || x + w <= x0) return;
    if (w <= px) return dot(Math.max(x, x0), y);
    if (full) { const row = (res - 1 - Math.floor((y - y0) / px)) * res; for (let k = col(x), end = col(x + w - px / 2); k <= end; k++) grid[row + k] = 1; return; }
    for (const i of used) strip(x + i * w / m, w / m, y);
  };
  const cell = (x, y, w, h) => {
    if (x >= x1 || x + w <= x0 || y >= y1 || y + h <= y0) return;
    if (h <= px) { if (y >= y0 && y < y1) strip(x, w, y); else if (y < y0) strip(x, w, y0); return; }
    for (const [i, j] of cells) cell(x + i * w / m, y + j * h / n, w / m, h / n);
  };
  if (cells.length) cell(0, 0, 1, 1);
  return grid;
}
// The numbers with digits from `digits` in the given base, as a row of res pixels on [0, 1].
export function rasterCantor(base, digits, res) {
  const row = new Uint8Array(res), px = 1 / res;
  if (digits.length === base) return row.fill(1);
  const piece = (x, w) => { if (w <= px) row[Math.min(res - 1, Math.floor(x / px))] = 1; else for (const d of digits) piece(x + d * w / base, w / base); };
  if (digits.length) piece(0, 1);
  return row;
}
// The product of a set on the x axis and a set on the y axis, as a picture (row 0 on top).
export function rasterProduct(across, up) {
  const res = across.length, grid = new Uint8Array(res * res);
  for (let y = 0; y < res; y++) if (up[y]) grid.set(across, (res - 1 - y) * res);
  return grid;
}
// An approximate square of level K is a cell of level K (width m^−K, height n^−K) cut down to width about n^−K
// by fixing the columns of the next levels, up to level L(K).
export const squareLevel = (c, K) => Math.ceil(K * Math.log(c.n) / Math.log(c.m) - 1e-12);
// The largest number of approximate squares of level k inside one approximate square of level K < k, by enumeration.
export function countApproximateSquares(c, K, k) {
  const L = squareLevel(c, K), l = squareLevel(c, k), tally = new Map(); let best = 0;
  // a small square is a word of k cells followed by l − k columns
  const walk = (depth, key) => {
    if (depth === l) { const count = (tally.get(key) || 0) + 1; tally.set(key, count); if (count > best) best = count; return; }
    // what the large square records at this position: the whole cell up to K, the column up to L, then nothing
    const note = (i, j) => depth < K ? `${i}.${j} ` : depth < L ? `${i} ` : '';
    if (depth < k) for (const [i, j] of c.cells) walk(depth + 1, key + note(i, j));
    else for (const i of c.used) walk(depth + 1, key + note(i, ''));
  };
  walk(0, '');
  return best;
}
export function approximateSquareFormula(c, K, k) {
  const L = squareLevel(c, K), l = squareLevel(c, k);
  return k >= L ? c.max ** (L - K) * c.N ** (k - L) * c.M ** (l - k) : c.max ** (k - K) * c.M ** (l - L);
}

// ---------- A self-similar set with overlaps ----------
// Fraser's example (Trans. Amer. Math. Soc. 366, 2014, Section 3.1): the attractor F of x ↦ αx, x ↦ βx and
// x ↦ γx + 1 − γ on [0, 1]. If log α / log β is irrational, its Assouad dimension is 1.
// Away from 0 the set is a union of copies of its head H = γF + 1 − γ, one for each product α^a β^b.
// The window [0, t] enlarged to [0, 1], as a row of res pixels; logT = log(1/t), so any depth of zoom is exact.
export function rasterOverlap(alpha, beta, gamma, logT, res) {
  const row = new Uint8Array(res), px = 1 / res, A = -Math.log(alpha), B = -Math.log(beta);
  const fill = (lo, hi) => { if (hi < 0 || lo >= 1) return; for (let k = Math.max(0, Math.floor(lo / px)), end = Math.min(res - 1, Math.floor(hi / px)); k <= end; k++) row[k] = 1; };
  // F scaled by c, with its left end at o
  const draw = (c, o) => {
    if (o >= 1) return;
    if (c <= px) return fill(o, o + c);
    fill(o, o);
    for (let ca = c; ca > px; ca *= alpha) for (let cab = ca; cab > px; cab *= beta) draw(gamma * cab, o + (1 - gamma) * cab);
  };
  row[0] = 1;
  // heads whose scale s = α^a β^b / t lies between one pixel and the size that still reaches into the window
  const top = -Math.log(1 - gamma), bottom = Math.log(res);
  for (let a = 0; a * A <= logT + bottom; a++) {
    const rest = logT - a * A;
    for (let b = Math.max(0, Math.ceil((rest - top) / B)); rest - b * B >= -bottom; b++) {
      const s = Math.exp(rest - b * B);
      draw(gamma * s, (1 - gamma) * s);
    }
  }
  return row;
}
// The share of the outer half of that window, [t/2, t], that the set meets at this resolution.
export function overlapShare(alpha, beta, gamma, logT, res = 512) {
  const row = rasterOverlap(alpha, beta, gamma, logT, res); let hit = 0;
  for (let k = res / 2; k < res; k++) hit += row[k];
  return hit / (res / 2);
}
// Pairs (a, b) for which the maps x ↦ α^a x and x ↦ β^b x are closer to each other than for any smaller pair.
// Each record is {a, b, ratio} with ratio = α^a / β^b ≠ 1. If log α / log β is irrational the list never ends.
export function nearCoincidences(alpha, beta, limit = 400) {
  const A = -Math.log(alpha), B = -Math.log(beta), out = []; let best = Infinity;
  for (let a = 1; a <= limit; a++) {
    const b = Math.max(1, Math.round(a * A / B)), gap = b * B - a * A;
    if (Math.abs(gap) < 1e-12) { if (!out.exact) out.exact = {a, b}; continue; }
    if (Math.abs(gap) < best - 1e-12) { best = Math.abs(gap); out.push({a, b, ratio: Math.exp(gap)}); }
  }
  return out;
}
// The similarity dimension of the three maps: the s with α^s + β^s + γ^s = 1. It is an upper bound for the box dimension.
export function similarityDimension(ratios) {
  let lo = 0, hi = 8;
  for (let k = 0; k < 80; k++) { const s = (lo + hi) / 2; if (ratios.reduce((sum, r) => sum + r ** s, 0) > 1) lo = s; else hi = s; }
  return (lo + hi) / 2;
}

// ---------- The snowflake ----------
// The Koch curve as a map from [0, 1] into the plane: the digits of t in base 4 choose the four pieces.
export const KOCH_EXPONENT = Math.log(3) / Math.log(4);
const C60 = .5, S60 = Math.sqrt(3) / 2;
const KOCH = [[1 / 3, 0, 0, 0], [C60 / 3, S60 / 3, 1 / 3, 0], [C60 / 3, -S60 / 3, .5, S60 / 3], [1 / 3, 0, 2 / 3, 0]];   // [Re a, Im a, Re b, Im b] of z ↦ az + b
export function kochPoint(t, depth = 26) {
  if (t >= 1) return [1, 0];
  let x = 0, y = 0, ar = 1, ai = 0; t = Math.max(0, t);
  for (let k = 0; k < depth; k++) {
    t *= 4; const d = Math.min(3, Math.floor(t)); t -= d;
    const [pr, pi, br, bi] = KOCH[d];
    x += ar * br - ai * bi; y += ar * bi + ai * br;
    [ar, ai] = [ar * pr - ai * pi, ar * pi + ai * pr];
  }
  return [x, y];
}
// Distance in the plane between two points of the curve, divided by the snowflaked distance |s − t|^(log 3 / log 4).
export function snowflakeRatio(s, t) {
  const [ax, ay] = kochPoint(s), [bx, by] = kochPoint(t);
  return Math.hypot(ax - bx, ay - by) / Math.abs(s - t) ** KOCH_EXPONENT;
}

// ---------- The Heisenberg group ----------
// Points (x, y, z) with the product (x, y, z)·(x′, y′, z′) = (x + x′, y + y′, z + z′ + ½(xy′ − yx′)).
export const heisenbergProduct = ([x, y, z], [u, v, w]) => [x + u, y + v, z + w + (x * v - y * u) / 2];
// A path in the plane from its first point, lifted so that it stays horizontal: the height gained along
// the path is the signed area swept by the line from the start point. Returns the heights.
export function lift(path) {
  const [x0, y0] = path[0], heights = [0];
  for (let k = 1; k < path.length; k++) {
    const [ax, ay] = path[k - 1], [bx, by] = path[k];
    heights.push(heights[k - 1] + ((ax - x0) * (by - y0) - (ay - y0) * (bx - x0)) / 2);
  }
  return heights;
}
export const pathLength = path => path.slice(1).reduce((sum, p, k) => sum + Math.hypot(p[0] - path[k][0], p[1] - path[k][1]), 0);
// The shortest horizontal path from (0, 0, 0) to (0, 0, h) lifts a circle of area |h|: its length is 2√(π|h|).
export const verticalDistance = h => 2 * Math.sqrt(Math.PI * Math.abs(h));
// Sizes of the balls of radius 0, 1, …, radius in the integer Heisenberg group, where one step is ±1 in x or in y.
export function heisenbergBalls(radius) {
  const key = (x, y, z2) => ((x + 64) * 129 + (y + 64)) * 16384 + z2 + 8192;   // z2 = 2z is an integer
  let frontier = [[0, 0, 0]]; const seen = new Set([key(0, 0, 0)]), sizes = [1];
  for (let r = 1; r <= radius; r++) {
    const next = [];
    for (const [x, y, z2] of frontier) for (const [u, v] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const q = [x + u, y + v, z2 + x * v - y * u], id = key(...q);
      if (!seen.has(id)) { seen.add(id); next.push(q); }
    }
    frontier = next; sizes.push(seen.size);
  }
  return sizes;
}
