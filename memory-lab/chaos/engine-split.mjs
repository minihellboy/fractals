// The logistic map f(x) = r x (1 − x): its fixed points, its cycle of 2, and their slopes. Pure functions.

export const R_MIN = 2.6, R_MAX = 3.6;
export const R_FLIP = 3;                     // the slope at x* is −1: the fixed point loses its attraction
export const R_FOUR = 1 + Math.sqrt(6);      // the multiplier of the cycle of 2 is −1: about 3.449490

export const f = (r, x) => r * x * (1 - x);
export const df = (r, x) => r * (1 - 2 * x);
// The map applied twice, and its slope by the chain rule.
export const f2 = (r, x) => f(r, f(r, x));
export const df2 = (r, x) => df(r, f(r, x)) * df(r, x);

// A fixed point attracts if the absolute value of its slope is below 1 and repels if it is above 1.
// Within `tol` of 1 the slope test does not decide.
export function stability(slope, tol = 1e-9) {
  const a = Math.abs(slope);
  return a < 1 - tol ? 'attracting' : a > 1 + tol ? 'repelling' : 'neutral';
}

// The nonzero fixed point x* = 1 − 1/r and its slope f′(x*) = 2 − r.
export const fixedPoint = r => 1 - 1 / r;
export const fixedSlope = r => 2 - r;

// The fixed points of f, with the slope of f at each: 0 (slope r) and x* (slope 2 − r).
export function fixedPoints(r) {
  return [{name: '0', x: 0, slope: r}, {name: 'x*', x: fixedPoint(r), slope: fixedSlope(r)}].map(p => ({...p, kind: stability(p.slope)}));
}

// The multiplier of the cycle of 2: f′(x₋) f′(x₊) = −r² + 2r + 4.
export const cycleMultiplier = r => -r * r + 2 * r + 4;

// The cycle of 2 {lo, hi, multiplier}: the roots of r²x² − r(r + 1)x + (r + 1) = 0,
// x± = (r + 1 ± √((r + 1)(r − 3))) / (2r). For r ≤ 3 there is no cycle of 2, and the result is null.
export function twoCycle(r) {
  if (r <= R_FLIP) return null;
  const root = Math.sqrt((r + 1) * (r - 3));
  const lo = (r + 1 - root) / (2 * r), hi = (r + 1 + root) / (2 * r), multiplier = cycleMultiplier(r);
  return {lo, hi, multiplier, kind: stability(multiplier)};
}

// The fixed points of f∘f, with the slope of f∘f at each: those of f, and the two points of the cycle of 2.
// At a fixed point p of f the slope of f∘f is f′(p)².
export function fixedPointsOfTwo(r) {
  const out = fixedPoints(r).map(p => ({name: p.name, x: p.x, slope: p.slope * p.slope}));
  const c = twoCycle(r);
  if (c) out.push({name: 'x₋', x: c.lo, slope: c.multiplier}, {name: 'x₊', x: c.hi, slope: c.multiplier});
  return out.map(p => ({...p, kind: stability(p.slope)}));
}

// The orbit x₀, f(x₀), …, f^n(x₀) as n + 1 numbers.
export function orbit(r, x0, n) {
  const out = new Float64Array(n + 1); let x = x0;
  for (let k = 0; k <= n; k++) { out[k] = x; x = f(r, x); }
  return out;
}

// The smallest p ≤ maxPeriod with |x_{k+p} − x_k| < tol for `window` consecutive k of the orbit from x,
// and the p values of that cycle in increasing order; or null.
function cycleFrom(r, x, maxPeriod, window, tol) {
  const tail = orbit(r, x, window + maxPeriod);
  for (let p = 1; p <= maxPeriod; p++) {
    let ok = true;
    for (let k = 0; k < window && ok; k++) ok = Math.abs(tail[k + p] - tail[k]) < tol;
    if (ok) return {period: p, values: Array.from(tail.subarray(0, p)).sort((a, b) => a - b)};
  }
  return null;
}

// What one orbit does in the long run. The orbit from x0 is followed for `transient` steps, and a cycle is looked
// for; then for `transient` steps more, and a cycle is looked for again. The result {period, values, slow} has
// a period only if both searches find the same cycle within tol. Where a slope is near ±1 an orbit approaches its
// cycle very slowly: then the two searches differ, no period is given, and slow is true. If neither search finds
// a cycle, period is null and slow is false.
export const LONG_RUN = {x0: .3, transient: 100000, maxPeriod: 64, window: 128, tol: 1e-7};
export function longRun(r, {x0 = LONG_RUN.x0, transient = LONG_RUN.transient, maxPeriod = LONG_RUN.maxPeriod, window = LONG_RUN.window, tol = LONG_RUN.tol} = {}) {
  let x = x0;
  for (let k = 0; k < transient; k++) x = f(r, x);
  const first = cycleFrom(r, x, maxPeriod, window, tol);
  for (let k = 0; k < transient; k++) x = f(r, x);
  const second = cycleFrom(r, x, maxPeriod, window, tol);
  const same = first && second && first.period === second.period && first.values.every((v, i) => Math.abs(v - second.values[i]) < tol);
  return same ? {period: second.period, values: second.values, slow: false} : {period: null, values: [], slow: Boolean(first || second)};
}
