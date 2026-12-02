// Fractals with data, exhibit 5: fractal interpolation functions (Barnsley, 1986). Pure functions, no drawing code.
// Data points are pairs [x, y] with x increasing. The vertical scaling factors d_1, …, d_N belong to the N
// intervals between the data points, and each has a modulus below 1.
import {seededRandom} from '../engine.mjs';
import {boxDimension} from '../work/engine.mjs';

// ---------- The maps and the function ----------
// Returns the N affine maps w_i(x, y) = (a x + e, c x + d y + f) as objects {a, e, c, d, f}. Map i sends the
// first data point to data point i − 1 and the last data point to data point i. The factor d is free.
export function affineMaps(points, d) {
  const N = points.length - 1, [x0, y0] = points[0], [xN, yN] = points[N], span = xN - x0;
  return Array.from({length: N}, (_, k) => {
    const [xa, ya] = points[k], [xb, yb] = points[k + 1], dk = d[k];
    return {a: (xb - xa) / span, e: (xN * xa - x0 * xb) / span, c: (yb - ya - dk * (yN - y0)) / span, d: dk, f: (xN * ya - x0 * yb - dk * (xN * y0 - x0 * yN)) / span};
  });
}

// Returns the stages 0, 1, …, last of the deterministic algorithm, each as {x, y} with N^(k+1) + 1 vertices.
// Stage 0 is the polygon through the data points. Each further stage applies every map once to the stage
// before it. Every vertex of every stage lies on the graph of the limit function, and stage k + 1 keeps the
// vertices of stage k: vertex j of stage k is vertex jN of stage k + 1.
export function stages(points, d, last) {
  const maps = affineMaps(points, d), N = maps.length;
  const out = [{x: Float64Array.from(points, p => p[0]), y: Float64Array.from(points, p => p[1])}];
  for (let k = 1; k <= last; k++) {
    const {x, y} = out[k - 1], n = x.length - 1, nx = new Float64Array(N * n + 1), ny = new Float64Array(N * n + 1);
    for (let i = 0; i < N; i++) {
      const m = maps[i], base = i * n;
      for (let j = 0; j <= n; j++) { nx[base + j] = m.a * x[j] + m.e; ny[base + j] = m.c * x[j] + m.d * y[j] + m.f; }
    }
    // the joints are the data points themselves; write them without rounding error
    for (let i = 0; i <= N; i++) { nx[i * n] = points[i][0]; ny[i * n] = points[i][1]; }
    out.push({x: nx, y: ny});
  }
  return out;
}

// Returns the largest stage that a figure should draw for N intervals: the last one with at most `limit`
// segments, and at most 12.
export function lastStage(N, limit = 70000) {
  let k = 0; while (k < 12 && N ** (k + 2) <= limit) k++;
  return k;
}

// Returns the largest vertical distance between a stage and the next one. The next stage has the same
// vertices and N − 1 new ones inside each segment, so the distance is taken at the new vertices.
export function stageGap(coarse, fine) {
  const n = coarse.x.length - 1, N = (fine.x.length - 1) / n; let gap = 0;
  for (let j = 0; j < n; j++) for (let k = 1; k < N; k++) {
    const m = j * N + k, t = (fine.x[m] - coarse.x[j]) / (coarse.x[j + 1] - coarse.x[j]);
    gap = Math.max(gap, Math.abs(fine.y[m] - (coarse.y[j] + t * (coarse.y[j + 1] - coarse.y[j]))));
  }
  return gap;
}

// Returns the value at x of the polygon through the vertices {x, y}: linear between neighbours.
export function polygonAt({x, y}, at) {
  let lo = 0, hi = x.length - 1;
  if (at <= x[0]) return y[0]; if (at >= x[hi]) return y[hi];
  while (hi - lo > 1) { const mid = (lo + hi) >> 1; if (x[mid] <= at) lo = mid; else hi = mid; }
  return y[lo] + (at - x[lo]) / (x[hi] - x[lo]) * (y[hi] - y[lo]);
}

// Returns the value of the fractal interpolation function at x. On interval i the function satisfies
// f(a u + e) = c u + d f(u) + f, so the value is a sum along the address of x: each step finds the interval
// of the current point, adds the affine part, and goes on with the point u that the map came from.
// A rough function magnifies the rounding error of x, so the last digits are exact only for data points at
// binary fractions, where every step is exact.
export function valueAt(points, d, x, maps = affineMaps(points, d)) {
  const N = maps.length, x0 = points[0][0], xN = points[N][0];
  let sum = 0, weight = 1, u = Math.min(xN, Math.max(x0, x));
  for (let step = 0; step < 600 && Math.abs(weight) > 1e-18; step++) {
    let i = 0; while (i < N - 1 && u >= points[i + 1][0]) i++;
    const m = maps[i], v = Math.min(xN, Math.max(x0, (u - m.e) / m.a));
    sum += weight * (m.c * v + m.f); weight *= m.d; u = v;
  }
  return sum + weight * polygonAt({x: points.map(p => p[0]), y: points.map(p => p[1])}, u);
}

// ---------- Dimension ----------
// Returns true if all data points lie on one straight line.
export function collinear(points, tolerance = 1e-12) {
  const [x0, y0] = points[0], [xN, yN] = points.at(-1);
  return points.every(([x, y]) => Math.abs((x - x0) * (yN - y0) - (y - y0) * (xN - x0)) <= tolerance);
}

// Returns the box-counting dimension of the graph by the formula of Hardin and Massopust (1986) and of
// Barnsley, Elton, Hardin and Massopust (1989): if Σ|d_i| > 1 and the data points are not on one line, it is
// the solution D of Σ |d_i| a_i^(D − 1) = 1, where a_i is the share of interval i in the whole width.
// Otherwise it is 1. For N equal intervals the solution is 1 + log(Σ|d_i|) / log N.
export function formulaDimension(points, d) {
  const total = d.reduce((s, v) => s + Math.abs(v), 0);
  if (total <= 1 || collinear(points)) return 1;
  const span = points.at(-1)[0] - points[0][0], a = d.map((_, i) => (points[i + 1][0] - points[i][0]) / span);
  let lo = 1, hi = 2;
  for (let k = 0; k < 100; k++) { const D = (lo + hi) / 2; if (d.reduce((s, v, i) => s + Math.abs(v) * a[i] ** (D - 1), 0) > 1) lo = D; else hi = D; }
  return (lo + hi) / 2;
}

// Returns the box counts of the polygon {x, y} as [{size, count}] for the box sizes 1, 2, 4, …, side, on a
// grid of side × side cells over the rectangle [x0, x1] × [y0, y1] (by default the bounding box of the
// polygon). A continuous graph meets, in one column of boxes, every box between its lowest and its highest
// point in that column. So no image is needed: the lowest and highest point of each column are enough.
export function graphBoxCounts({x, y}, side = 1024, frame = null) {
  let ylo = Infinity, yhi = -Infinity; for (const v of y) { if (v < ylo) ylo = v; if (v > yhi) yhi = v; }
  const [x0, x1, y0, y1] = frame || [x[0], x[x.length - 1], ylo, yhi], sx = side / (x1 - x0), sy = y1 > y0 ? side / (y1 - y0) : 0;
  let low = new Float64Array(side).fill(Infinity), high = new Float64Array(side).fill(-Infinity);
  const mark = (c, v) => { if (c < 0 || c >= side) return; if (v < low[c]) low[c] = v; if (v > high[c]) high[c] = v; };
  for (let k = 1; k < x.length; k++) {
    const X0 = (x[k - 1] - x0) * sx, X1 = (x[k] - x0) * sx, Y0 = (y[k - 1] - y0) * sy, Y1 = (y[k] - y0) * sy;
    const first = Math.floor(X0), end = Math.min(side - 1, Math.ceil(X1) - 1);
    if (end <= first) { const c = Math.min(side - 1, first); mark(c, Y0); mark(c, Y1); continue; }
    // a segment that crosses several columns: its height where it enters and leaves each of them
    for (let c = first; c <= end; c++) {
      const ta = (Math.max(X0, c) - X0) / (X1 - X0), tb = (Math.min(X1, c + 1) - X0) / (X1 - X0);
      mark(c, Y0 + ta * (Y1 - Y0)); mark(c, Y0 + tb * (Y1 - Y0));
    }
  }
  const out = []; let columns = side;
  for (let size = 1; ; size *= 2) {
    const top = side / size - 1; let count = 0;
    for (let c = 0; c < columns; c++) if (high[c] >= low[c]) count += Math.min(top, Math.max(0, Math.floor(high[c] / size))) - Math.min(top, Math.max(0, Math.floor(low[c] / size))) + 1;
    out.push({size, count});
    if (columns === 1) break;
    const half = columns / 2, nextLow = new Float64Array(half), nextHigh = new Float64Array(half);
    for (let c = 0; c < half; c++) { nextLow[c] = Math.min(low[2 * c], low[2 * c + 1]); nextHigh[c] = Math.max(high[2 * c], high[2 * c + 1]); }
    low = nextLow; high = nextHigh; columns = half;
  }
  return out;
}

// The range of box sizes, in cells of a grid of 1024, over which the figure fits the slope.
export const FIT_BOXES = {from: 4, to: 64};
// Returns the box-counting dimension measured on the polygon {x, y}: the slope of log N(ε) against
// log(1/ε) over the box sizes of FIT_BOXES, on a grid of 1024 × 1024 cells over the bounding box.
// It is a measurement on a finite polygon, not the dimension of the limit function.
export const measuredDimension = (polygon, side = 1024) => boxDimension(graphBoxCounts(polygon, side), FIT_BOXES);

// ---------- A smooth interpolant for comparison ----------
// Returns the natural cubic spline through the data points as a function of x: a cubic on each interval,
// with continuous first and second derivatives, and with second derivative 0 at both ends.
export function naturalSpline(points) {
  const n = points.length - 1, xs = points.map(p => p[0]), ys = points.map(p => p[1]), h = xs.slice(1).map((v, i) => v - xs[i]);
  // second derivatives M_0 … M_n from a tridiagonal system, solved by elimination
  const M = new Float64Array(n + 1), diag = new Float64Array(n + 1), rhs = new Float64Array(n + 1);
  for (let i = 1; i < n; i++) { diag[i] = 2 * (h[i - 1] + h[i]); rhs[i] = 6 * ((ys[i + 1] - ys[i]) / h[i] - (ys[i] - ys[i - 1]) / h[i - 1]); }
  for (let i = 2; i < n; i++) { const w = h[i - 1] / diag[i - 1]; diag[i] -= w * h[i - 1]; rhs[i] -= w * rhs[i - 1]; }
  for (let i = n - 1; i >= 1; i--) M[i] = (rhs[i] - h[i] * M[i + 1]) / diag[i];
  return at => {
    let i = 0; while (i < n - 1 && at > xs[i + 1]) i++;
    const A = (xs[i + 1] - at) / h[i], B = (at - xs[i]) / h[i];
    return A * ys[i] + B * ys[i + 1] + ((A ** 3 - A) * M[i] + (B ** 3 - B) * M[i + 1]) * h[i] * h[i] / 6;
  };
}

// ---------- The Takagi function ----------
// Returns the Takagi function Σ a^n φ(2^n x) with the tent φ(x) = distance from x to the nearest whole
// number, summed until the terms are below 1e-17. This is the definition of the topic Open problems, b = 2.
export function takagi(a, x) {
  let sum = 0, weight = 1, t = x;
  for (let n = 0; n < 2000 && Math.abs(weight) > 1e-17; n++) { sum += weight * Math.abs(t - Math.round(t)); weight *= a; t = 2 * t % 1; }
  return sum;
}
// The data points whose fractal interpolation function with both factors equal to a is the Takagi function.
export const TAKAGI_POINTS = [[0, 0], [.5, .5], [1, 0]];

// ---------- The data sets of the figure ----------
// `five` has unequal intervals, so its dimension needs the general equation. `zero` is an example of Małysz
// (Preprint, 2026): the box-counting dimension is 1 + log 1.5 / log 4 and the Hausdorff dimension is 1.
export const PRESETS = {
  five: {points: [[0, .2], [.3, .62], [.5, .3], [.8, .8], [1, .45]], d: [.5, .5, .5, .5]},
  takagi: {points: TAKAGI_POINTS, d: [.7, .7]},
  zero: {points: [[0, 0], [.25, 0], [.5, 0], [.75, 1], [1, 0]], d: [.8, .7, 0, 0]}
};
// The seeds of the rough records of the figure, in the order in which it shows them. The fit does not help the second one.
export const RECORD_SEEDS = [7, 4, 1, 2, 10, 8, 12, 5, 3, 9, 6, 11];

// ---------- Fitting a record ----------
// Returns a rough record of 2^depth + 1 samples as {x, y}, with x from 0 to 1: the sum of two sine waves and a
// random profile made by midpoint displacement with Hurst exponent H. It stands for a measured profile.
export function roughRecord(depth = 8, H = .6, seed = 7) {
  const random = seededRandom(seed), n = 2 ** depth, y = new Float64Array(n + 1), x = Float64Array.from({length: n + 1}, (_, i) => i / n);
  const gaussian = () => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
  for (let step = n, scale = .2; step > 1; step /= 2, scale *= 2 ** -H)
    for (let i = step / 2; i < n; i += step) y[i] = (y[i - step / 2] + y[i + step / 2]) / 2 + scale * gaussian();
  for (let i = 0; i <= n; i++) y[i] += .5 + .22 * Math.sin(Math.PI * x[i]) + .1 * Math.sin(5 * Math.PI * x[i] + 1);
  return {x, y};
}

// Returns the data points [x, y] that the knots pick from a record. The knots are indices of samples,
// increasing, from 0 to the last sample.
export const knotPoints = (record, knots) => knots.map(k => [record.x[k], record.y[k]]);
// Returns N + 1 equally spaced knots for a record of M + 1 samples. N must divide M.
export const evenKnots = (M, N) => Array.from({length: N + 1}, (_, i) => i * M / N);

// Returns the vertical scaling factors that fit a record best in the least-squares sense of the collage,
// as {d, raw, collage}. For interval i the map w_i lays a shrunken copy of the whole record over the
// interval. Its height at a sample is d μ + (the chord of the interval), where μ is the height of the
// record above the straight line through its two ends, taken at the point that the map came from. Let ν be
// the height of the record above the chord of the interval. The sum of (ν − d μ)² over the samples of the
// interval is least for d = Σ μν / Σ μ². `raw` holds these numbers, `d` holds them cut off at ±limit, and
// `collage` is the root mean square of ν − d μ over all samples: the distance between the record and its
// collage. `worst` is the largest |ν − d μ|. Mazel and Hayes (1992) choose the factors by least squares
// too, as later papers describe their method; their paper was not read, so this rule may differ from theirs.
export function fitFactors(record, knots, limit = .9) {
  const {x, y} = record, M = x.length - 1, N = knots.length - 1, x0 = x[0], xM = x[M], raw = [], d = [];
  const line = at => y[0] + (at - x0) / (xM - x0) * (y[M] - y[0]);
  let square = 0, count = 0, worst = 0;
  for (let i = 0; i < N; i++) {
    const p = knots[i], q = knots[i + 1], mu = [], nu = []; let top = 0, bottom = 0;
    for (let m = p; m <= q; m++) {
      const t = (x[m] - x[p]) / (x[q] - x[p]), source = x0 + t * (xM - x0);
      mu.push(polygonAt(record, source) - line(source)); nu.push(y[m] - (y[p] + t * (y[q] - y[p])));
      top += mu.at(-1) * nu.at(-1); bottom += mu.at(-1) ** 2;
    }
    raw.push(bottom > 0 ? top / bottom : 0); d.push(Math.max(-limit, Math.min(limit, raw[i])));
    for (let k = 0; k < mu.length; k++) { const gap = nu[k] - d[i] * mu[k]; square += gap * gap; count++; worst = Math.max(worst, Math.abs(gap)); }
  }
  return {d, raw, collage: Math.sqrt(square / count), worst};
}

// Returns the root mean square of the differences between the record and a function at the samples.
export function rmsError(record, f) {
  let square = 0; for (let m = 0; m < record.x.length; m++) square += (record.y[m] - f(record.x[m])) ** 2;
  return Math.sqrt(square / record.x.length);
}
// Returns the largest difference between the record and a function at the samples. The collage theorem
// bounds it for the fitted function: it is at most `worst` / (1 − max|d_i|), if the knots are equally spaced.
export function maxError(record, f) {
  let worst = 0; for (let m = 0; m < record.x.length; m++) worst = Math.max(worst, Math.abs(record.y[m] - f(record.x[m])));
  return worst;
}
