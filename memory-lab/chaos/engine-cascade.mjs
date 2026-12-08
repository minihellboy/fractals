// Mathematics of the exhibit "cascade": the period-doubling cascade, the Feigenbaum constant and the real axis of
// the Mandelbrot set. Pure functions, no DOM, deterministic.

// Constants from the OEIS: δ (A006890), |α| (A006891), the end of the cascade of the logistic map (A098587)
// and the Myrberg point (A218453), where the same cascade ends on the real axis of the Mandelbrot set.
export const DELTA = 4.669201609102990, ALPHA = 2.502907875095892, R_INFINITY = 3.569945671870945, MYRBERG = 1.4011551890920506;

// Two maps of [0, 1] into itself with one quadratic maximum at x = ½. The parameter is p.
//   f       the map        dfdx, dfdp   its derivatives in x and in p
//   seeds   two parameters near the first superstable parameters, for Newton's method
//   view    the parameter range of the whole diagram
//   three   a view of the middle band of the window of period 3, and a bracket [chaotic, period 3] for its start
export const MAPS = {
  logistic: {
    f: (p, x) => p * x * (1 - x), dfdx: (p, x) => p * (1 - 2 * x), dfdp: (p, x) => x * (1 - x),
    seeds: [2.1, 3.2], view: [2.8, 4], three: {p0: 3.827, p1: 3.858, x0: .435, x1: .565, bracket: [3.82, 3.835]}
  },
  sine: {
    f: (p, x) => p * Math.sin(Math.PI * x), dfdx: (p, x) => p * Math.PI * Math.cos(Math.PI * x), dfdp: (p, x) => Math.sin(Math.PI * x),
    seeds: [.55, .78], view: [.7, 1], three: {p0: .9365, p1: .9485, x0: .435, x1: .565, bracket: [.93, .9385]}
  }
};

// F(p) = f_p applied `period` times to ½, minus ½, and its derivative in p (by the chain rule along the orbit).
export function returnOfHalf(map, p, period) {
  let x = .5, dx = 0;
  for (let k = 0; k < period; k++) { dx = map.dfdp(p, x) + map.dfdx(p, x) * dx; x = map.f(p, x); }
  return {value: x - .5, slope: dx};
}

// Newton's method for F(p) = 0 from the guess p. It stops when the step is a few units of the last digit, or when a
// small step stops shrinking because rounding has taken over. Returns NaN if it does not settle.
export function newton(map, p, period, {tolerance = 2e-15, steps = 60} = {}) {
  let last = Infinity;
  for (let k = 0; k < steps; k++) {
    const {value, slope} = returnOfHalf(map, p, period), step = value / slope;
    if (!Number.isFinite(step)) return NaN;
    if (Math.abs(step) >= last && last < 1e-11 * Math.abs(p)) return p;
    p -= step; last = Math.abs(step);
    if (last <= tolerance * Math.abs(p)) return p;
  }
  return NaN;
}

// The superstable parameters R_0, R_1, …, R_count−1: x = ½ lies on a cycle of period 2ⁿ at R_n.
// Each guess extrapolates the gaps with the last measured ratio, so Newton's method starts close to the right root
// and not at R_n−1, where ½ is on a cycle of half the period (also a root of F).
export function superstable(map, count = 12) {
  const R = [newton(map, map.seeds[0], 1), newton(map, map.seeds[1], 2)];
  while (R.length < count) {
    const n = R.length, gap = R[n - 1] - R[n - 2], ratio = n >= 3 ? (R[n - 2] - R[n - 3]) / gap : DELTA;
    R.push(newton(map, R[n - 1] + gap / ratio, 2 ** n));
  }
  return R.slice(0, count);
}

// The table of the figure: for each n the parameter, the gap to the one before, and the ratio of successive gaps.
export function cascadeTable(R) {
  return R.map((value, n) => {
    const gap = n ? value - R[n - 1] : NaN, ratio = n >= 2 ? (R[n - 1] - R[n - 2]) / gap : NaN;
    return {n, period: 2 ** n, value, gap, ratio};
  });
}

// If the gaps shrink by the factor δ, the parameters approach R_n + (R_n − R_n−1)/(δ − 1).
export const accumulation = R => { const n = R.length - 1; return R[n] + (R[n] - R[n - 1]) / (DELTA - 1); };

// The change of variable z = r/2 − r·x turns x ↦ r·x(1 − x) into z ↦ z² + c with c = r/2 − r²/4.
export const cOfR = r => r / 2 - r * r / 4;
export const zOfX = (r, x) => r / 2 - r * x;
export const rOfC = c => 1 + Math.sqrt(1 - 4 * c);       // the branch with r ≥ 1

// Views. A view is {p0, p1, x0, x1}: the parameter across, x upward.
export const wholeView = map => ({p0: map.view[0], p1: map.view[1], x0: 0, x1: 1});

// The zoom toward the end of the cascade, at the point (p∞, ½). Step k divides the width in p by δ^k and the height
// in x by |α|^k. Each whole step shows the same picture again, turned upside down.
export function zoomView(map, pInfinity, k) {
  const v = wholeView(map), sp = DELTA ** -k, sx = ALPHA ** -k;
  return {p0: pInfinity - (pInfinity - v.p0) * sp, p1: pInfinity + (v.p1 - pInfinity) * sp, x0: .5 - .5 * sx, x1: .5 + .5 * sx};
}

// The window of period 3 of the logistic map opens at r = 1 + √8. The view shows its middle band, around x = ½.
export const PERIOD3 = 1 + Math.sqrt(8);
export const period3View = map => { const {p0, p1, x0, x1} = map.three; return {p0, p1, x0, x1}; };

// A view from a rectangle dragged on the picture, with fractions (0..1) of the width and of the height from the top.
export function viewFromRectangle(v, [a, b], [c, d]) {
  const [u0, u1] = [Math.min(a, b), Math.max(a, b)], [w0, w1] = [Math.min(c, d), Math.max(c, d)];
  return {p0: v.p0 + u0 * (v.p1 - v.p0), p1: v.p0 + u1 * (v.p1 - v.p0), x0: v.x1 - w1 * (v.x1 - v.x0), x1: v.x1 - w0 * (v.x1 - v.x0)};
}
// Zoom by the factor `factor` around the point at fractions (u, w) of the view.
export function viewAround(v, u, w, factor) {
  const p = v.p0 + u * (v.p1 - v.p0), x = v.x1 - w * (v.x1 - v.x0), hp = (v.p1 - v.p0) / (2 * factor), hx = (v.x1 - v.x0) / (2 * factor);
  return {p0: p - hp, p1: p + hp, x0: x - hx, x1: x + hx};
}

// The bifurcation diagram, made in passes. A diagram holds one orbit for each column of pixels and counts how often
// each orbit visits each pixel of its column. Each pass runs every orbit further.
export function diagram(map, view, columns, rows) {
  const counts = new Uint32Array(columns * rows), hits = new Uint32Array(columns), x = new Float64Array(columns), steps = new Uint32Array(columns);
  // the starting value avoids ½, whose orbit for the logistic map at r = 4 ends at 0
  for (let i = 0; i < columns; i++) x[i] = .3 + .2 * ((i * .618034) % 1);
  return {map, view, columns, rows, counts, hits, x, steps, passes: 0, iterations: 0};
}

// One pass: `skip` steps that are not counted, then `count` steps that are. The parameter of a column moves inside the
// column from pass to pass, so a column shows its whole width.
export function advance(d, {skip = 0, count = 200} = {}) {
  const {map, view: {p0, p1, x0, x1}, columns, rows, counts, hits, x} = d, f = map.f;
  const offset = ((d.passes * .618034) % 1), scale = rows / (x1 - x0);
  for (let i = 0; i < columns; i++) {
    const p = p0 + (i + offset) / columns * (p1 - p0);
    let v = x[i];
    for (let k = 0; k < skip; k++) v = f(p, v);
    let h = 0;
    for (let k = 0; k < count; k++) {
      v = f(p, v);
      const row = Math.floor((x1 - v) * scale);
      if (row >= 0 && row < rows) { counts[row * columns + i]++; h++; }
    }
    x[i] = v; hits[i] += h; d.steps[i] += skip + count;
  }
  d.passes++; d.iterations += skip + count;
  return d;
}

// Forget the counts but keep the orbits: the first passes are a preview, still close to their start.
export function clearCounts(d) { d.counts.fill(0); d.hits.fill(0); return d; }

// The darkness of each pixel, 0..1: the share of the visits of its column, times the number of rows.
// An orbit spread evenly over the height gives 1 − e^(−gain).
export function shades(d, gain = .55) {
  const {columns, rows, counts, hits} = d, out = new Float32Array(columns * rows);
  for (let i = 0; i < columns; i++) {
    if (!hits[i]) continue;
    const s = gain * rows / hits[i];
    for (let j = 0; j < rows; j++) { const c = counts[j * columns + i]; if (c) out[j * columns + i] = 1 - Math.exp(-s * c); }
  }
  return out;
}

// Points of the Mandelbrot set: does the orbit of 0 under z ↦ z² + c stay bounded for `limit` steps?
// Returns the number of steps before |z| > 2, or `limit` if it never left.
export function escapeTime(cr, ci, limit) {
  // the main cardioid and the disc of period 2 are inside
  const q = (cr - .25) ** 2 + ci * ci;
  if (q * (q + (cr - .25)) <= .25 * ci * ci || (cr + 1) ** 2 + ci * ci <= .0625) return limit;
  let zr = 0, zi = 0;
  for (let k = 0; k < limit; k++) {
    const r2 = zr * zr, i2 = zi * zi;
    if (r2 + i2 > 4) return k;
    zi = 2 * zr * zi + ci; zr = r2 - i2 + cr;
  }
  return limit;
}

// Where an attracting cycle of period q begins, by bisection between a parameter without it and one with it.
// Close to the start the cycle attracts slowly, so the answer is a little too large; 1e−5 is a safe bound here.
export function windowOnset(map, q, [without, withIt] = map.three.bracket, steps = 30) {
  for (let k = 0; k < steps; k++) { const mid = (without + withIt) / 2; if (period(map, mid) === q) withIt = mid; else without = mid; }
  return withIt;
}

// The long-run period of the orbit at parameter p: the smallest q ≤ maxPeriod with |f^q(x) − x| < tolerance after a
// long transient, or 0 if there is none.
export function period(map, p, {skip = 20000, maxPeriod = 64, tolerance = 1e-9, x = .3} = {}) {
  for (let k = 0; k < skip; k++) x = map.f(p, x);
  let y = x;
  for (let q = 1; q <= maxPeriod; q++) { y = map.f(p, y); if (Math.abs(y - x) < tolerance) return q; }
  return 0;
}
