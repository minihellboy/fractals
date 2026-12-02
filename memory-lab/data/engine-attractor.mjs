// The correlation dimension of a record, by delay embedding (Grassberger and Procaccia). Pure functions.
import {seededRandom} from '../engine.mjs';

export const M_MAX = 6;                       // the largest embedding dimension that is counted
export const PER_OCTAVE = 4, OCTAVES = 12;    // bins for the distances: 4 for each factor of 2, down to 2^-12 of the spread
const TOP = PER_OCTAVE * OCTAVES, BINS = TOP + 2;

// The radii r at which C(r) is known exactly: 2^(-12 + k/4), k = 0 … 48, in units of the spread of the record.
export const RADII = Float64Array.from({length: TOP + 1}, (_, k) => k % PER_OCTAVE === 0 ? 2 ** (k / PER_OCTAVE - OCTAVES) : Math.pow(2, k / PER_OCTAVE - OCTAVES));

// The x-coordinates of n points of one orbit of the Hénon map (x, y) → (1 − a x² + y, b x).
export function henonSeries(n, {a = 1.4, b = .3, skip = 1000, start = [.1, .1]} = {}) {
  const out = new Float64Array(n); let [x, y] = start;
  for (let k = -skip; k < n; k++) { const next = 1 - a * x * x + y; y = b * x; x = next; if (k >= 0) out[k] = x; }
  return out;
}

// The parameters of the Lorenz system x′ = σ(y − x), y′ = x(ρ − z) − y, z′ = xy − βz that Lorenz used.
export const LORENZ = {sigma: 10, rho: 28, beta: 8 / 3};
// The state [x, y, z] of the Lorenz system after one fourth-order Runge–Kutta step of length h.
export function lorenzStep([x, y, z], h, {sigma, rho, beta} = LORENZ) {
  const fx = (x, y) => sigma * (y - x), fy = (x, y, z) => x * (rho - z) - y, fz = (x, y, z) => x * y - beta * z;
  const a1 = fx(x, y), b1 = fy(x, y, z), c1 = fz(x, y, z);
  const x2 = x + h / 2 * a1, y2 = y + h / 2 * b1, z2 = z + h / 2 * c1, a2 = fx(x2, y2), b2 = fy(x2, y2, z2), c2 = fz(x2, y2, z2);
  const x3 = x + h / 2 * a2, y3 = y + h / 2 * b2, z3 = z + h / 2 * c2, a3 = fx(x3, y3), b3 = fy(x3, y3, z3), c3 = fz(x3, y3, z3);
  const x4 = x + h * a3, y4 = y + h * b3, z4 = z + h * c3, a4 = fx(x4, y4), b4 = fy(x4, y4, z4), c4 = fz(x4, y4, z4);
  return [x + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4), y + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4), z + h / 6 * (c1 + 2 * c2 + 2 * c3 + c4)];
}
// The two fixed points of the Lorenz system away from the origin: (±s, ±s, ρ − 1) with s² = β(ρ − 1).
export function lorenzFixedPoints({rho, beta} = LORENZ) {
  const s = Math.sqrt(beta * (rho - 1));
  return [[s, s, rho - 1], [-s, -s, rho - 1]];
}
// The x-coordinate of one orbit of the Lorenz system, read n times at intervals of dt (each interval is `substeps` Runge–Kutta steps).
export function lorenzSeries(n, {dt = .05, substeps = 5, skip = 40, start = [1, 1, 1], params = LORENZ} = {}) {
  const out = new Float64Array(n), h = dt / substeps; let p = start;
  for (let k = 0; k < Math.round(skip / h); k++) p = lorenzStep(p, h, params);   // the first `skip` time units are thrown away
  for (let k = 0; k < n; k++) { for (let s = 0; s < substeps; s++) p = lorenzStep(p, h, params); out[k] = p[0]; }
  return out;
}

// n independent numbers, each uniform between 0 and 1.
export function whiteNoise(n, seed = 1) {
  const random = seededRandom(seed);
  return Float64Array.from({length: n}, () => random());
}
// A random walk of n values: each value is the one before it plus an independent Gaussian step.
export function randomWalk(n, seed = 1) {
  const random = seededRandom(seed), out = new Float64Array(n); let x = 0;
  for (let k = 0; k < n; k++) { x += Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random()); out[k] = x; }
  return out;
}

// The four records of the figure. dt is the time between two values, tau(n) the delay and window(n) the number of
// neighbours in time that the Theiler correction leaves out, for n delay vectors; both are counted in values.
// make(length, k) returns a record of that length; k = 0, 1, 2, … gives another stretch of the orbit or another sample.
export const RECORDS = {
  henon: {tau: () => 1, window: () => 10, make: (length, k = 0) => henonSeries(length, {skip: 1000 + 5000 * k})},
  lorenz: {dt: .05, tau: () => 3, window: () => 40, make: (length, k = 0) => lorenzSeries(length, {start: [1, 1, 1 + k]})},
  noise: {tau: () => 1, window: () => 10, make: (length, k = 0) => whiteNoise(length, 7 + k)},
  walk: {tau: n => Math.max(1, Math.round(n / 40)), window: n => Math.max(1, Math.round(n / 40)), make: (length, k = 0) => randomWalk(length, 3 + k)}
};
// One record of the figure, long enough for n delay vectors in every dimension up to M_MAX: {series, tau, window}.
export function record(kind, n, k = 0) {
  const spec = RECORDS[kind], tau = spec.tau(n);
  return {series: spec.make(n + (M_MAX - 1) * tau, k), tau, window: spec.window(n)};
}

// The record scaled so that its smallest value is 0 and its largest value is 1.
export function normalise(series) {
  let lo = Infinity, hi = -Infinity;
  for (const v of series) { if (v < lo) lo = v; if (v > hi) hi = v; }
  const span = hi - lo || 1;
  return Float64Array.from(series, v => (v - lo) / span);
}

// A counter of the distances between delay vectors, for every embedding dimension m = 1 … mMax in one pass.
// The vectors are (y_i, y_{i+tau}, …, y_{i+(m−1)tau}) for i < n, the distance is the largest difference of two
// coordinates, and y is the record scaled to the range 0 … 1. Pairs with |i − j| ≤ window are left out.
// advance(ms) works for about that time and returns the fraction of the rows that is done; sums() returns, for
// each m, the number of counted pairs that are closer than each of the RADII, and the number of pairs counted.
export function pairCounter(series, {tau = 1, window = 0, mMax = M_MAX} = {}) {
  const y = normalise(series), n = series.length - (mMax - 1) * tau, hist = new Int32Array(mMax * BINS), own = new Float64Array(mMax), E = RADII, scale = 2 ** OCTAVES;
  // The rows are taken in an order that jumps through the record, so that an unfinished count is a fair sample.
  let stride = Math.max(1, Math.round(n * .6180339887)); const gcd = (a, b) => b ? gcd(b, a % b) : a; while (gcd(stride, n) > 1) stride++;
  let done = 0, at = 0, pairs = 0;
  function row(i) {
    for (let k = 0; k < mMax; k++) own[k] = y[i + k * tau];
    for (let j = i + window + 1; j < n; j++) {
      let d = 0, b = 0;
      for (let k = 0, at = j, slot = 0; k < mMax; k++, at += tau, slot += BINS) {
        const e = Math.abs(own[k] - y[at]);
        if (e > d) {
          d = e; const q = (d * scale) | 0;
          if (q === 0) b = 0;
          else { const o = 31 - Math.clz32(q), base = PER_OCTAVE * o; b = o >= OCTAVES ? TOP + 1 : base + 1 + (d < E[base + 2] ? (d < E[base + 1] ? 0 : 1) : (d < E[base + 3] ? 2 : 3)); }
        }
        hist[slot + b]++;
      }
    }
    pairs += Math.max(0, n - i - window - 1);
  }
  return {
    n, mMax, tau, window, y,
    get pairs() { return pairs; },
    get total() { const k = n - window - 1; return k > 0 ? k * (k + 1) / 2 : 0; },
    advance(ms = Infinity) {
      const until = ms === Infinity ? Infinity : performance.now() + ms;
      while (done < n) { row(at); at = (at + stride) % n; done++; if ((done & 7) === 0 && performance.now() > until) break; }
      return n > 0 ? done / n : 1;
    },
    sums() {
      const closer = [];
      for (let k = 0; k < mMax; k++) { const c = new Float64Array(TOP + 1); let run = 0; for (let b = 0; b <= TOP; b++) { run += hist[k * BINS + b]; c[b] = run; } closer.push(c); }
      return {closer, pairs};
    }
  };
}

// The finished count for a record: {closer, pairs} as from sums(), and the number n of delay vectors.
export function correlationSums(series, options = {}) {
  const counter = pairCounter(series, options); counter.advance();
  return {...counter.sums(), n: counter.n};
}

// The same count for one m and one radius r, made pair by pair with no bins. It is slow and is used to test the counter.
export function bruteCount(series, r, {tau = 1, window = 0, m = 1, mMax = M_MAX} = {}) {
  const y = normalise(series), n = series.length - (mMax - 1) * tau; let closer = 0, pairs = 0;
  for (let i = 0; i < n; i++) for (let j = i + window + 1; j < n; j++) {
    let d = 0; for (let k = 0; k < m; k++) d = Math.max(d, Math.abs(y[i + k * tau] - y[j + k * tau]));
    pairs++; if (d < r) closer++;
  }
  return {closer, pairs};
}

// The range of r over which the figure fits a line, in units of the spread of the record, and the fewest pairs that a point of the fit must have.
export const FIT = {from: 2 ** -6.5, to: 2 ** -3.5, minPairs: 10};

// The points (log10 r, log10 C) of one curve, and the least-squares line through those with from ≤ r ≤ to and
// at least minPairs pairs: {points: [{x, y, used}], slope, intercept, count}. The slope is NaN with fewer than 4 such points.
export function fitSlope(closer, pairs, {from = FIT.from, to = FIT.to, minPairs = FIT.minPairs} = {}) {
  const points = [];
  for (let k = 0; k <= TOP; k++) if (closer[k] > 0) points.push({x: Math.log10(RADII[k]), y: Math.log10(closer[k] / pairs), used: RADII[k] >= from * (1 - 1e-12) && RADII[k] <= to * (1 + 1e-12) && closer[k] >= minPairs});
  const used = points.filter(p => p.used), count = used.length;
  if (count < 4) return {points, slope: NaN, intercept: NaN, count};
  const mx = used.reduce((a, p) => a + p.x, 0) / count, my = used.reduce((a, p) => a + p.y, 0) / count;
  let num = 0, den = 0; for (const p of used) { num += (p.x - mx) * (p.y - my); den += (p.x - mx) ** 2; }
  return {points, slope: num / den, intercept: my - num / den * mx, count};
}

// The bound of Eckmann and Ruelle: the largest dimension that n points can show when the fit ends at the fraction rho of the diameter.
export const eckmannRuelleBound = (n, rho = .1) => 2 * Math.log(n) / Math.log(1 / rho);
