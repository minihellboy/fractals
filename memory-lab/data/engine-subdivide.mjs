// Subdivision curves as attractors of two maps. Pure functions, no DOM.
// A point is [x, y]. A polygon is an array of points and is closed: the last point is joined to
// the first. A scheme is {kind: 'corner'} for corner cutting at one quarter (Chaikin), or
// {kind: 'four', w} for the four-point scheme with the parameter w.
import {seededRandom} from '../engine.mjs';

// The end of the range of w in which the four-point scheme has a continuous derivative:
// the one real root of 32w³ + 4w − 1 = 0 (Hechler, Mößner and Reif, 2009), about 0.19273.
export const W_STAR = (() => { let w = .2; for (let k = 0; k < 50; k++) w -= (32 * w ** 3 + 4 * w - 1) / (96 * w * w + 4); return w; })();

const mix = (terms) => terms.reduce((s, [k, p]) => [s[0] + k * p[0], s[1] + k * p[1]], [0, 0]);

// ---------- The two schemes ----------
// Returns the polygon after one step of corner cutting: on each side the two points at the
// fractions c and 1 − c of the side. The old points are dropped. Chaikin's scheme has c = 1/4.
export function cutCorners(P, c = .25) {
  const n = P.length, out = new Array(2 * n);
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n];
    out[2 * i] = [(1 - c) * a[0] + c * b[0], (1 - c) * a[1] + c * b[1]];
    out[2 * i + 1] = [c * a[0] + (1 - c) * b[0], c * a[1] + (1 - c) * b[1]];
  }
  return out;
}
// Returns the polygon after one step of the four-point scheme: point 2i is the old point i, and
// point 2i + 1 is (1/2 + w)(P_i + P_{i+1}) − w(P_{i−1} + P_{i+2}).
export function fourPoint(P, w = 1 / 16) {
  const n = P.length, out = new Array(2 * n), h = .5 + w;
  for (let i = 0; i < n; i++) {
    const a = P[(i - 1 + n) % n], b = P[i], c = P[(i + 1) % n], d = P[(i + 2) % n];
    out[2 * i] = b;
    out[2 * i + 1] = [h * (b[0] + c[0]) - w * (a[0] + d[0]), h * (b[1] + c[1]) - w * (a[1] + d[1])];
  }
  return out;
}
// Returns the polygon after one step of the scheme.
export const refine = (P, scheme) => scheme.kind === 'four' ? fourPoint(P, scheme.w) : cutCorners(P);
// Returns the polygon after the given number of steps of the scheme. It has n · 2^steps points.
export function subdivide(P, scheme, steps) {
  for (let k = 0; k < steps; k++) P = refine(P, scheme);
  return P;
}

// ---------- Readings of a polygon ----------
// Returns the length of the closed polygon.
export function perimeter(P) {
  let sum = 0;
  for (let i = 0; i < P.length; i++) { const a = P[i], b = P[(i + 1) % P.length]; sum += Math.hypot(b[0] - a[0], b[1] - a[1]); }
  return sum;
}
// Returns the largest angle, in degrees between 0 and 180, by which the polygon turns at a point.
// A point where a side has the length zero has no direction and is left out.
export function largestTurn(P) {
  const n = P.length; let most = 0;
  for (let i = 0; i < n; i++) {
    const a = P[i], b = P[(i + 1) % n], c = P[(i + 2) % n];
    const ux = b[0] - a[0], uy = b[1] - a[1], vx = c[0] - b[0], vy = c[1] - b[1];
    if ((ux === 0 && uy === 0) || (vx === 0 && vy === 0)) continue;
    const turn = Math.abs(Math.atan2(ux * vy - uy * vx, ux * vx + uy * vy));
    if (turn > most) most = turn;
  }
  return most * 180 / Math.PI;
}
// Returns one entry {step, points, length, ratio, turn} for each step from 0 to `steps`.
// `ratio` is the length divided by the length one step before (NaN at step 0).
export function record(P, scheme, steps) {
  const out = []; let before = NaN;
  for (let step = 0; step <= steps; step++) {
    const length = perimeter(P);
    out.push({step, points: P.length, length, ratio: length / before, turn: largestTurn(P)});
    before = length; if (step < steps) P = refine(P, scheme);
  }
  return out;
}
// Returns the lengths of the polygons of the four-point scheme at the steps 0 … steps. It keeps the
// coordinates in two flat arrays, so that 20 steps and more of a small polygon fit into memory.
export function fourPointLengths(P, w, steps) {
  let x = Float64Array.from(P, p => p[0]), y = Float64Array.from(P, p => p[1]); const out = [];
  for (let step = 0; step <= steps; step++) {
    const n = x.length; let length = 0;
    for (let i = 0; i < n; i++) { const j = i + 1 === n ? 0 : i + 1; length += Math.hypot(x[j] - x[i], y[j] - y[i]); }
    out.push(length); if (step === steps) break;
    const X = new Float64Array(2 * n), Y = new Float64Array(2 * n), h = .5 + w;
    for (let i = 0; i < n; i++) {
      const a = i === 0 ? n - 1 : i - 1, c = i + 1 === n ? 0 : i + 1, d = c + 1 === n ? 0 : c + 1;
      X[2 * i] = x[i]; Y[2 * i] = y[i];
      X[2 * i + 1] = h * (x[i] + x[c]) - w * (x[a] + x[d]); Y[2 * i + 1] = h * (y[i] + y[c]) - w * (y[a] + y[d]);
    }
    x = X; y = Y;
  }
  return out;
}
// Returns the largest factor by which `steps` steps of the four-point scheme can lengthen the
// longest side of a polygon. A value below 1 proves that the polygons converge to a continuous curve.
// The new sides are fixed sums of old sides; the factor is the largest sum of the absolute weights.
export function sideFactor(w, steps = 2) {
  const q = [-w, w, .5, .5, w, -w]; let mask = q;
  for (let s = 1; s < steps; s++) {
    const wide = new Array((mask.length - 1) * 2 + 1).fill(0); mask.forEach((v, i) => { wide[2 * i] = v; });
    const next = new Array(wide.length + q.length - 1).fill(0);
    wide.forEach((v, i) => q.forEach((u, j) => { next[i + j] += v * u; })); mask = next;
  }
  const period = 2 ** steps, sums = new Array(period).fill(0);
  mask.forEach((v, j) => { sums[j % period] += Math.abs(v); });
  return Math.max(...sums);
}

// ---------- The limit of corner cutting, evaluated directly ----------
// Returns the point at the parameter t (0 to 1) of arc i of the quadratic B-spline of the closed
// polygon. Arc i is the parabola from the midpoint of the side before P_i to the midpoint of the
// side after it, with the control point P_i.
export function splinePoint(P, i, t) {
  const n = P.length, a = P[(i - 1 + n) % n], b = P[i], c = P[(i + 1) % n], s = 1 - t;
  return mix([[s * s / 2, a], [s * s / 2 + 2 * s * t + t * t / 2, b], [t * t / 2, c]]);
}
// Returns the distance from the point p to the nearest of the given points.
export function distanceTo(p, points) {
  let best = Infinity;
  for (const q of points) { const d = (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2; if (d < best) best = d; }
  return Math.sqrt(best);
}
// Returns the Hausdorff distance between two finite sets of points.
export function hausdorff(A, B) {
  let most = 0;
  for (const p of A) most = Math.max(most, distanceTo(p, B));
  for (const q of B) most = Math.max(most, distanceTo(q, A));
  return most;
}

// ---------- One piece of the curve and its two maps ----------
// A window is the list of control points that fix one piece of the limit curve.
// Corner cutting: 3 points A, B, C. The piece is the arc at B between the midpoints of AB and BC.
// Four points: 6 points P_−2 … P_3. The piece is the part of the curve between P_0 and P_1.

// Returns the two matrices of the scheme. The first sends a window to the window of the left half
// of its piece, the second to the window of the right half. Each row adds up to 1.
export function windowMatrices(scheme) {
  if (scheme.kind !== 'four') return [
    [[.75, .25, 0], [.25, .75, 0], [0, .75, .25]],
    [[.25, .75, 0], [0, .75, .25], [0, .25, .75]]
  ];
  const w = scheme.w, h = .5 + w, old = k => [0, 0, 0, 0, 0, 0].map((_, j) => j === k ? 1 : 0), fresh = k => [0, 0, 0, 0, 0, 0].map((_, j) => j === k || j === k + 3 ? -w : j === k + 1 || j === k + 2 ? h : 0);
  return [
    [old(1), fresh(0), old(2), fresh(1), old(3), fresh(2)],
    [fresh(0), old(2), fresh(1), old(3), fresh(2), old(4)]
  ];
}
// Returns the window of the closed polygon P for the piece at the point i.
export function windowAt(P, scheme, i) {
  const n = P.length, at = k => P[((i + k) % n + n) % n];
  return scheme.kind === 'four' ? [-2, -1, 0, 1, 2, 3].map(at) : [-1, 0, 1].map(at);
}
// Returns the window S·W: each new point is the sum of the old points with the weights of one row.
export const applyMatrix = (S, W) => S.map(row => mix(row.map((k, j) => [k, W[j]])));
// Returns the 2^depth windows of the parts of a piece, in their order along the curve.
export function windows(scheme, W, depth) {
  const [S0, S1] = windowMatrices(scheme); let list = [W];
  for (let d = 0; d < depth; d++) list = list.flatMap(win => [applyMatrix(S0, win), applyMatrix(S1, win)]);
  return list;
}
// Returns the polygon (not closed) that a list of consecutive windows holds for their piece.
export function pieceOf(scheme, list) {
  const mid = (p, q) => [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], last = list.at(-1);
  return scheme.kind === 'four' ? [...list.map(w => w[2]), last[3]] : [mid(list[0][0], list[0][1]), ...list.map(w => w[1]), mid(last[1], last[2])];
}
// Returns the triangle that holds the arc of a corner-cutting window A, B, C: the midpoint of AB, B, the midpoint of BC.
export const hullTriangle = ([a, b, c]) => [[(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], b, [(b[0] + c[0]) / 2, (b[1] + c[1]) / 2]];

// An affine map of the plane is {m: [a, b, c, d], t: [e, f]}: (x, y) → (ax + by + e, cx + dy + f).
// Returns the affine map that sends the three points `from` to the three points `to`, or null
// when the three points `from` lie on one line.
export function affineThrough(from, to) {
  const [p, p1, p2] = from, [q, q1, q2] = to;
  const e = [p1[0] - p[0], p1[1] - p[1], p2[0] - p[0], p2[1] - p[1]], f = [q1[0] - q[0], q1[1] - q[1], q2[0] - q[0], q2[1] - q[1]];
  const det = e[0] * e[3] - e[1] * e[2], size = Math.hypot(e[0], e[1]) * Math.hypot(e[2], e[3]);
  if (!(Math.abs(det) > 1e-9 * size) || size === 0) return null;
  // columns of the linear part: where the two side vectors of `from` go
  const a = (f[0] * e[3] - f[2] * e[1]) / det, b = (f[2] * e[0] - f[0] * e[2]) / det, c = (f[1] * e[3] - f[3] * e[1]) / det, d = (f[3] * e[0] - f[1] * e[2]) / det;
  return {m: [a, b, c, d], t: [q[0] - a * p[0] - b * p[1], q[1] - c * p[0] - d * p[1]]};
}
// Returns the image of the point p under the affine map T.
export const applyMap = (T, p) => [T.m[0] * p[0] + T.m[1] * p[1] + T.t[0], T.m[2] * p[0] + T.m[3] * p[1] + T.t[1]];
// Returns the affine map "first U, then T".
export const compose = (T, U) => ({
  m: [T.m[0] * U.m[0] + T.m[1] * U.m[2], T.m[0] * U.m[1] + T.m[1] * U.m[3], T.m[2] * U.m[0] + T.m[3] * U.m[2], T.m[2] * U.m[1] + T.m[3] * U.m[3]],
  t: applyMap(T, U.t)
});
// Returns the two affine maps of the plane that send the control points A, B, C of a corner-cutting
// arc to the control points of its left half and of its right half. The arc is the attractor of
// these two maps. Returns null when A, B, C lie on one line.
export function planeMaps(W) {
  const [S0, S1] = windowMatrices({kind: 'corner'}), left = affineThrough(W, applyMatrix(S0, W)), right = affineThrough(W, applyMatrix(S1, W));
  return left && right ? [left, right] : null;
}
// Returns the images of a list of points under every composition of `depth` of the two maps,
// as 2^depth lists in their order along the curve. This is `depth` steps of the Hutchinson operator.
export function images(maps, shape, depth) {
  let list = [{m: [1, 0, 0, 1], t: [0, 0]}];
  for (let d = 0; d < depth; d++) list = list.flatMap(T => [compose(T, maps[0]), compose(T, maps[1])]);
  return list.map(T => shape.map(p => applyMap(T, p)));
}
// Returns n points of the chaos game: start at `start`, apply one of the maps chosen at random,
// and repeat. The first 30 points are left out.
export function chaosGame(maps, n, seed = 1, start = [0, 0]) {
  const random = seededRandom(seed), out = []; let p = start;
  for (let k = -30; k < n; k++) { p = applyMap(maps[Math.floor(random() * maps.length)], p); if (k >= 0) out.push(p); }
  return out;
}
// Returns the largest factor by which the map T changes a distance that is measured along the
// sides AB and BC of the triangle: the distance of the vector a·AB + b·BC from 0 is |a| + |b|.
export function sideNorm(T, [A, B, C]) {
  const u = [B[0] - A[0], B[1] - A[1]], v = [C[0] - B[0], C[1] - B[1]], det = u[0] * v[1] - u[1] * v[0];
  const coords = ([x, y]) => [(x * v[1] - y * v[0]) / det, (u[0] * y - u[1] * x) / det];
  const image = ([x, y]) => coords([T.m[0] * x + T.m[1] * y, T.m[2] * x + T.m[3] * y]);
  return Math.max(...[u, v].map(side => { const [a, b] = image(side); return Math.abs(a) + Math.abs(b); }));
}
// Returns n points of the chaos game for any window, also one of six points. The game runs on lists
// of weights that add up to 1: a list y becomes y·S for one of the two matrices S, chosen at random.
// The point of the plane is the sum of the control points with the weights y. The first 30 are left out.
export function chaosWindow(scheme, W, n, seed = 1) {
  const S = windowMatrices(scheme), random = seededRandom(seed), size = W.length, out = [];
  let y = new Array(size).fill(1 / size);
  for (let k = -30; k < n; k++) {
    const M = S[Math.floor(random() * 2)], next = new Array(size).fill(0);
    for (let i = 0; i < size; i++) for (let j = 0; j < size; j++) next[j] += y[i] * M[i][j];
    y = next; if (k >= 0) out.push(mix(y.map((weight, j) => [weight, W[j]])));
  }
  return out;
}

// ---------- The Takagi curve and the parabola ----------
// Returns the two affine maps whose attractor is the graph over [0, 1] of the sum of a^j φ(2^j x),
// where φ(x) is the distance from x to the nearest whole number. With a = 1/2 this is the Takagi
// function, and with a = 1/4 it is the parabola y = 2x(1 − x).
export const takagiMaps = a => [{m: [.5, 0, .5, a], t: [0, 0]}, {m: [.5, 0, -.5, a], t: [.5, .5]}];
// Returns the sum of a^j φ(2^j x) over j from 0 to terms − 1.
export function takagi(x, a = .5, terms = 50) {
  let sum = 0, scale = 1, t = x;
  for (let j = 0; j < terms; j++) { const frac = t - Math.floor(t); sum += scale * Math.min(frac, 1 - frac); scale *= a; t *= 2; }
  return sum;
}

// ---------- Box counting ----------
// Returns, for each grid of side × side boxes on the bounding square of the closed polygon,
// {side, count}: the number of boxes that the polygon meets. The sides are 2^from … 2^to.
export function boxCounts(P, from = 4, to = 9) {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const [x, y] of P) { if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; }
  const fine = 2 ** to, scale = fine * (1 - 1e-9) / Math.max(x1 - x0, y1 - y0, 1e-12);
  let cells = new Uint8Array(fine * fine);
  for (let i = 0; i < P.length; i++) {
    const a = P[i], b = P[(i + 1) % P.length], ax = (a[0] - x0) * scale, ay = (a[1] - y0) * scale, bx = (b[0] - x0) * scale, by = (b[1] - y0) * scale;
    const steps = Math.max(1, Math.ceil(2 * Math.max(Math.abs(bx - ax), Math.abs(by - ay))));
    for (let k = 0; k <= steps; k++) cells[Math.floor(ay + (by - ay) * k / steps) * fine + Math.floor(ax + (bx - ax) * k / steps)] = 1;
  }
  const out = [];
  for (let n = fine; n >= 2 ** from; n /= 2) {
    let count = 0; for (let i = 0; i < cells.length; i++) count += cells[i];
    out.unshift({side: n, count});
    const half = n / 2, next = new Uint8Array(half * half);
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) if (cells[y * n + x]) next[(y >> 1) * half + (x >> 1)] = 1;
    cells = next;
  }
  return out;
}
// Returns the slope of log(count) against log(side) by least squares: the box-counting dimension
// that the counts show over their range of box sizes.
export function boxSlope(counts) {
  const xs = counts.map(c => Math.log(c.side)), ys = counts.map(c => Math.log(c.count)), n = xs.length;
  const mx = xs.reduce((a, b) => a + b, 0) / n, my = ys.reduce((a, b) => a + b, 0) / n;
  let num = 0, den = 0;
  for (let i = 0; i < n; i++) { num += (xs[i] - mx) * (ys[i] - my); den += (xs[i] - mx) ** 2; }
  return num / den;
}
