// Shadows, slices and needles: the computations behind each exhibit, free of any drawing code.

// Least-squares slope of y against x.
export function slope(xs, ys) {
  const n = xs.length, mx = xs.reduce((a, b) => a + b, 0) / n, my = ys.reduce((a, b) => a + b, 0) / n;
  let num = 0, den = 0;
  for (let i = 0; i < n; i++) { num += (xs[i] - mx) * (ys[i] - my); den += (xs[i] - mx) ** 2; }
  return den ? num / den : NaN;
}
// A small deterministic random number generator (mulberry32), so that every figure can be repeated.
export function seededRandom(seed) {
  let a = seed >>> 0;
  return () => { a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
}

// ---------- Self-similar sets on the line ----------
// The attractor of the maps x ↦ r·x + t, one for each translation t. The smallest translation is 0, so the
// set starts at 0; its length is max(t) / (1 − r). `dim` solves Moran's equation. It is the dimension of the
// set when the first-level pieces do not overlap (see `separated`).
export function selfSimilar(r, translations) {
  const t = [...translations].sort((a, b) => a - b);
  return {r, t, length: t.at(-1) / (1 - r), dim: Math.log(t.length) / Math.log(1 / r)};
}
// The central Cantor set: keep the two end pieces of [0, 1], each of length r.
export const central = r => selfSimilar(r, [0, 1 - r]);
// The numbers in [0, 1] whose digits in the given base all lie in `digits`.
export const digitSet = (base, digits) => selfSimilar(1 / base, digits.map(d => d / base));
export const separated = set => set.t.every((t, i) => i === 0 || t - set.t[i - 1] >= set.r * set.length - 1e-12);

// Left ends of the level-n pieces, in increasing order when the set is separated. Each piece has length r^n · length.
export function pieces(set, n) {
  let points = new Float64Array([0]);
  for (let k = 0; k < n; k++) {
    const next = new Float64Array(points.length * set.t.length); let i = 0;
    for (const t of set.t) for (let j = 0; j < points.length; j++) next[i++] = t + set.r * points[j];
    points = next;
  }
  return points;
}
// The first level at which pieces, scaled by |weight|, are no longer than rho.
export function depthFor(set, weight, rho) {
  if (weight === 0) return 0;
  return Math.max(0, Math.ceil(Math.log(Math.abs(weight) * set.length / rho) / Math.log(1 / set.r) - 1e-9));
}

// ---------- Shadows of a product A × B ----------
// The shadow of A × B on a line with direction (u, v) is the set of numbers u·a + v·b.
// Total length of the union of intervals [start, start + width] with sorted starts.
export function unionLength(sortedStarts, width) {
  let total = 0;
  for (let i = 0; i < sortedStarts.length; i++) total += i + 1 < sortedStarts.length ? Math.min(width, sortedStarts[i + 1] - sortedStarts[i]) : width;
  return total;
}
// The shadow of stage (n, m) of A × B in the direction theta: sorted left ends of the shadows of the pieces, and
// their common width. A piece [x, x + wa] × [y, y + wb] has the shadow
// [c·x + s·y + min(0, c·wa) + min(0, s·wb), the same + |c|·wa + |s|·wb].
export function shadow(A, B, theta, n, m = n) {
  const c = Math.cos(theta), s = Math.sin(theta), a = pieces(A, n), b = pieces(B, m), wa = A.r ** n * A.length, wb = B.r ** m * B.length;
  const shift = Math.min(0, c * wa) + Math.min(0, s * wb), starts = new Float64Array(a.length * b.length); let i = 0;
  for (let j = 0; j < a.length; j++) for (let k = 0; k < b.length; k++) starts[i++] = c * a[j] + s * b[k] + shift;
  return {starts: starts.sort(), width: Math.abs(c) * wa + Math.abs(s) * wb};
}
// Covering counts of the shadow: how many intervals of a grid of mesh ratio^k meet it, for k = from … to.
// The shadow is sampled at the left ends of pieces `extra` scales finer than the finest grid, which are points
// of the shadow and come within 2·ratio^(to + extra) of every other point of it.
export function shadowCounts(A, B, u, v, {ratio, from = 2, to, extra = 2}) {
  const fine = ratio ** (to + extra), a = pieces(A, depthFor(A, u, fine)), b = pieces(B, depthFor(B, v, fine));
  const values = new Float64Array(a.length * b.length); let i = 0, low = Infinity, high = -Infinity;
  for (let j = 0; j < a.length; j++) for (let k = 0; k < b.length; k++) { const x = u * a[j] + v * b[k]; values[i++] = x; if (x < low) low = x; if (x > high) high = x; }
  const out = [];
  for (let k = from; k <= to; k++) {
    const rho = ratio ** k, seen = new Uint8Array(Math.floor((high - low) / rho + 1e-7) + 1); let count = 0;
    for (let q = 0; q < values.length; q++) { const cell = Math.floor((values[q] - low) / rho + 1e-7); if (!seen[cell]) { seen[cell] = 1; count++; } }
    out.push({k, rho, count});
  }
  return out;
}
// The exponent D in count ≈ rho^(−D), fitted over the given scales.
export const exponent = counts => slope(counts.map(c => -Math.log(c.rho)), counts.map(c => Math.log(c.count)));
// Slopes of directions in which two pieces of the first two levels of the four-corner set of ratio r have the
// same shadow: tan θ = (a − a′) / (b′ − b) for left ends a, a′, b, b′ of such pieces.
export function resonantSlopes(r) {
  const gaps = [1, r, 1 + r, 1 - r], out = new Set();
  for (const x of gaps) for (const y of gaps) out.add(Number((x / y).toFixed(12)));
  return [...out].sort((a, b) => a - b);
}

// ---------- The four-corner Cantor set and Buffon's needle ----------
// Stage n keeps 4^n squares of side r^n in the corners. Its shadow in a direction is a union of intervals.
// By the symmetries of the square it is enough to take cos θ ≥ sin θ ≥ 0. Stage k + 1 is four copies of
// stage k, shrunk by r and shifted by 0, (1−r)s, (1−r)c and (1−r)(c+s): merge the four sorted lists.
// Returns the lengths of the shadows of stages 0 … n.
let scratch = [];
export function shadowLengths(r, n, theta) {
  let t = ((theta % (Math.PI / 2)) + Math.PI / 2) % (Math.PI / 2); if (t > Math.PI / 4) t = Math.PI / 2 - t;
  const c = Math.cos(t), s = Math.sin(t), shifts = [0, (1 - r) * s, (1 - r) * c, (1 - r) * (c + s)], size = 4 ** n;
  if (!scratch.length || scratch[0].length < size) scratch = [0, 1, 2, 3].map(() => new Float64Array(size));
  let [S, E, S2, E2] = scratch, len = 1;
  S[0] = 0; E[0] = c + s; const lengths = [c + s], at = [0, 0, 0, 0];
  for (let k = 0; k < n; k++) {
    at.fill(0); let count = 0, total = 0;
    for (;;) {
      let best = -1, start = Infinity;
      for (let j = 0; j < 4; j++) if (at[j] < len) { const v = r * S[at[j]] + shifts[j]; if (v < start) { start = v; best = j; } }
      if (best < 0) break;
      const end = r * E[at[best]++] + shifts[best];
      if (count && start <= E2[count - 1] + 1e-13) { if (end > E2[count - 1]) { total += end - E2[count - 1]; E2[count - 1] = end; } }
      else { S2[count] = start; E2[count++] = end; total += end - start; }
    }
    [S, S2, E, E2, len] = [S2, S, E2, E, count]; lengths.push(total);
  }
  return lengths;
}
// The Favard length is the average length of the shadow over all directions. Returns it for stages 0 … n,
// by the midpoint rule on `directions` equal steps of the eighth of a turn that the symmetries leave.
export function favardLengths(r, n, directions = 2000) {
  const sums = new Float64Array(n + 1);
  for (let i = 0; i < directions; i++) { const lengths = shadowLengths(r, n, (i + .5) * Math.PI / 4 / directions); for (let k = 0; k <= n; k++) sums[k] += lengths[k]; }
  return Array.from(sums, v => v / directions);
}
// Does the line x·nx + y·ny = p meet stage n of the four-corner set of ratio r? (nx, ny) is a unit normal.
export function lineHits(r, n, nx, ny, p, x0 = 0, y0 = 0, side = 1) {
  const base = nx * x0 + ny * y0, low = base + (Math.min(0, nx) + Math.min(0, ny)) * side, high = base + (Math.max(0, nx) + Math.max(0, ny)) * side;
  if (p < low || p > high) return false;
  if (n === 0) return true;
  const child = r * side, far = side - child;
  return lineHits(r, n - 1, nx, ny, p, x0, y0, child) || lineHits(r, n - 1, nx, ny, p, x0 + far, y0, child)
    || lineHits(r, n - 1, nx, ny, p, x0, y0 + far, child) || lineHits(r, n - 1, nx, ny, p, x0 + far, y0 + far, child);
}
// A random line that crosses the unit square, drawn from the measure on lines that does not change when the
// plane is moved: a uniform direction of the normal and a uniform distance from the centre, kept if it crosses.
export function randomLine(random) {
  for (;;) {
    const phi = Math.PI * random(), d = (random() - .5) * Math.SQRT2, nx = Math.cos(phi), ny = Math.sin(phi);
    if (Math.abs(d) <= (Math.abs(nx) + Math.abs(ny)) / 2) return {phi, nx, ny, p: d + (nx + ny) / 2};
  }
}

// ---------- Slices ----------
// The line through the centre of the unit square at the given angle, moved sideways by `offset`.
export function lineAt(angle, offset) {
  const nx = -Math.sin(angle), ny = Math.cos(angle);
  return {nx, ny, p: (nx + ny) / 2 + offset};
}
// How many pieces of A × B, no longer than rho on either side, the line x·nx + y·ny = p meets.
// The longer side is refined first, so the pieces stay close to squares. With `collect`, the pieces are stored.
export function piecesOnLine(A, B, nx, ny, p, rho, collect = null) {
  const n = depthFor(A, 1, rho), m = depthFor(B, 1, rho); let count = 0;
  (function visit(x0, wa, i, y0, wb, j) {
    const base = nx * x0 + ny * y0, low = base + Math.min(0, nx * wa) + Math.min(0, ny * wb), high = base + Math.max(0, nx * wa) + Math.max(0, ny * wb);
    if (p < low - 1e-12 || p > high + 1e-12) return;
    if (i === n && j === m) { count++; if (collect) collect.push([x0, y0, wa, wb]); return; }
    if (i < n && (j === m || wa >= wb)) for (const t of A.t) visit(x0 + wa * t / A.length, wa * A.r, i + 1, y0, wb, j);
    else for (const t of B.t) visit(x0, wa, i, y0 + wb * t / B.length, wb * B.r, j + 1);
  })(0, A.length, 0, 0, B.length, 0);
  return count;
}
// Covering counts of the slice of A × B by a line. The slice is approximated by the pieces `extra` scales
// finer than the finest grid that the line meets; a piece that the line crosses may still miss the set inside
// it, so the counts can overestimate the slice and never underestimate it.
// `marks` are positions along the line of those pieces, measured from the foot of the perpendicular from the origin.
export function sliceCounts(A, B, angle, offset, {ratio, from = 2, to, extra = 2}) {
  const {nx, ny, p} = lineAt(angle, offset), deep = []; piecesOnLine(A, B, nx, ny, p, ratio ** (to + extra), deep);
  const dx = Math.cos(angle), dy = Math.sin(angle), marks = Float64Array.from(deep, ([x, y, wa, wb]) => (x + wa / 2) * dx + (y + wb / 2) * dy).sort(), counts = [];
  for (let k = from; k <= to; k++) {
    const rho = ratio ** k; let count = 0, last = NaN;
    for (let i = 0; i < marks.length; i++) { const cell = Math.floor(marks[i] / rho); if (cell !== last) { count++; last = cell; } }
    counts.push({k, rho, count});
  }
  return {counts, marks, pieces: deep.length};
}
// Among lines on a grid, the one that meets the most pieces at scale rho: every whole degree that is at
// least `margin` degrees away from both coordinate directions, and `offsets` positions across the square.
export function crowdedLine(A, B, rho, {offsets = 301, margin = 10} = {}) {
  let best = {count: -1}, tried = 0;
  for (let degrees = margin; degrees <= 180 - margin; degrees++) {
    if (Math.abs(degrees - 90) < margin) continue;
    for (let j = 0; j < offsets; j++) {
      const offset = (j / (offsets - 1) - .5) * 1.2, {nx, ny, p} = lineAt(degrees * Math.PI / 180, offset), count = piecesOnLine(A, B, nx, ny, p, rho);
      tried++; if (count > best.count) best = {count, degrees, offset};
    }
  }
  return {...best, tried};
}

// ---------- The Perron tree ----------
// A triangle with base [0, W] and apex (W/2, h) is cut through its apex into N = 2^k thin triangles.
// Each is slid along the base line; sliding keeps every direction it contains. In round 1 neighbours are
// overlapped in pairs so that their union has a core similar to the pair, with ratio alpha; in round 2 the
// pairs are overlapped in pairs in the same way; and so on for k rounds.
// Triangle i ends with base [left[i], left[i] + W/N] and apex (apex[i], h).
export function perronTree(k, alpha, W = 2, h = 1) {
  const N = 2 ** k, left = new Float64Array(N), apex = new Float64Array(N);
  for (let i = 0; i < N; i++) {
    let x = 0;
    for (let j = 1; j <= k; j++) if (i >> (j - 1) & 1) x += W / N * (2 * alpha) ** (j - 1) * (2 * alpha - 1);
    left[i] = x; apex[i] = W / 2 + x - i * W / N;
  }
  return {k, alpha, N, W, h, left, apex};
}
// The area of the union of the triangles: at each of `rows` heights the cross-section is a union of intervals.
export function treeArea(tree, rows = 400) {
  const {N, W, h, left, apex} = tree, starts = new Float64Array(N); let area = 0;
  for (let j = 0; j < rows; j++) {
    const y = (j + .5) / rows;
    for (let i = 0; i < N; i++) starts[i] = left[i] + y * (apex[i] - left[i]);
    starts.sort(); area += unionLength(starts, W / N * (1 - y));
  }
  return area * h / rows;
}
// The area is at most this share of the first triangle: the last core, plus two thin ears for each round.
export const treeBound = (k, alpha) => alpha ** (2 * k) + 2 * (1 - alpha);
// The overlap that gives the smallest area for a given number of cuts, found by a golden-section search.
export function bestOverlap(k, rows = 400) {
  const area = alpha => treeArea(perronTree(k, alpha), rows), g = (Math.sqrt(5) - 1) / 2;
  let a = .5, b = 1, c = b - g * (b - a), d = a + g * (b - a), fc = area(c), fd = area(d);
  for (let i = 0; i < 22; i++) {
    if (fc < fd) { b = d; d = c; fd = fc; c = b - g * (b - a); fc = area(c); }
    else { a = c; c = d; fc = fd; d = a + g * (b - a); fd = area(d); }
  }
  const alpha = (a + b) / 2;
  return {alpha, area: area(alpha)};
}
// The needle of the tree that points at the given angle, measured from the base line and between the angles of
// the two sides of the first triangle: the segment from the base to the apex of one thin triangle.
export function needle(tree, angle) {
  const {N, W, h, left, apex} = tree, foot = Math.min(W, Math.max(0, W / 2 - h / Math.tan(angle))), i = Math.min(N - 1, Math.floor(foot * N / W)), shift = left[i] - i * W / N;
  return {index: i, from: [foot + shift, 0], to: [apex[i], h], length: Math.hypot(W / 2 - foot, h)};
}

// ---------- Bounds for exceptional directions and for Furstenberg sets ----------
// A set of dimension s in the plane, and the directions whose shadow has dimension less than u, where
// 0 ≤ u ≤ min(s, 1). Each entry is an upper bound for the dimension of that set of directions.
export const exceptionalBounds = (s, u) => ({
  kaufman: u,                                          // Kaufman 1968
  falconer: s > 1 ? Math.max(0, 1 + u - s) : null,     // Falconer 1982 for u = 1, Peres and Schlag 2000
  sharp: Math.max(0, 2 * u - s)                        // Ren and Wang 2023
});
// An (s, t)-Furstenberg set: some family of lines of dimension t, each of which meets the set in dimension s.
// Lower bounds for the dimension of the set.
export const furstenbergBound = (s, t) => Math.min(s + t, (3 * s + t) / 2, s + 1);          // Ren and Wang 2023
export const elementaryFurstenbergBound = (s, t) => Math.max(s + t / 2, s + Math.min(s, t));
