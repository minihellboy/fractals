// Fractals with data, exhibit 3: a record with a chosen Hurst exponent, and three ways to estimate
// that exponent from the record alone. Pure functions, no drawing code.
import {seededRandom} from '../engine.mjs';
import {fft, slope} from '../work/engine.mjs';

// ---------- The model ----------
// Returns the autocovariance γ(k) = ½(|k+1|^2H − 2|k|^2H + |k−1|^2H) of fractional Gaussian noise of
// variance 1 at the lag k.
export function fgnCovariance(H, k) {
  const a = Math.abs(k);
  return k === 0 ? 1 : .5 * ((a + 1) ** (2 * H) - 2 * a ** (2 * H) + (a - 1) ** (2 * H));
}

// Returns the 2n eigenvalues of the circulant matrix whose first row is γ(0), γ(1), …, γ(n), γ(n−1), …, γ(1).
// The matrix repeats the covariance of n values of the noise on a ring of 2n places. Its eigenvalues are the
// discrete Fourier transform of that row. For fractional Gaussian noise none of them is negative.
export function circulantEigenvalues(n, H) {
  const m = 2 * n, re = new Float64Array(m), im = new Float64Array(m);
  for (let k = 0; k <= n; k++) re[k] = fgnCovariance(H, k);
  for (let k = 1; k < n; k++) re[m - k] = re[k];
  fft(re, im);
  return re;
}

// Returns n values of fractional Gaussian noise with Hurst exponent H, mean 0 and variance 1, as a
// Float64Array. n is a power of 2. The method is circulant embedding (Davies and Harte, 1987): the
// covariance of the values is exactly γ, with no approximation other than rounding. Each Fourier
// coefficient of the ring gets an independent complex Gaussian number whose variance is the eigenvalue,
// and one transform gives 2n values, of which the first n are kept. The same seed draws the same random
// numbers for every H, so the record changes smoothly with H.
export function fgn(n, H, seed = 1) {
  const m = 2 * n, eigen = circulantEigenvalues(n, H), random = seededRandom(seed), re = new Float64Array(m), im = new Float64Array(m);
  for (let k = 0; k < m; k++) {
    // Box–Muller: two independent standard normal numbers from two uniform numbers
    const r = Math.sqrt(-2 * Math.log(1 - random())), a = 2 * Math.PI * random(), size = Math.sqrt(Math.max(0, eigen[k]) / m);
    re[k] = size * r * Math.cos(a); im[k] = size * r * Math.sin(a);
  }
  fft(re, im);
  return re.slice(0, n);
}

// Returns the running sum of a record: s[k] = x[0] + … + x[k]. The running sum of fractional Gaussian noise
// is fractional Brownian motion at the whole numbers.
export function runningSum(x) {
  const s = new Float64Array(x.length); let total = 0;
  for (let i = 0; i < x.length; i++) { total += x[i]; s[i] = total; }
  return s;
}

// Returns the mean of x[i]·x[i+k] over the record, for k = 0 … maxLag. For a record of mean 0 this is an
// unbiased estimate of the autocovariance.
export function sampleAutocovariance(x, maxLag) {
  const out = new Float64Array(maxLag + 1);
  for (let k = 0; k <= maxLag; k++) { let sum = 0; for (let i = 0; i + k < x.length; i++) sum += x[i] * x[i + k]; out[k] = sum / (x.length - k); }
  return out;
}

// ---------- What can go wrong with a record ----------
// Returns the same values in a random order (Fisher–Yates shuffle with a seeded generator).
export function shuffled(x, seed = 1) {
  const out = Float64Array.from(x), random = seededRandom(seed);
  for (let i = out.length - 1; i > 0; i--) { const j = Math.floor(random() * (i + 1)), t = out[i]; out[i] = out[j]; out[j] = t; }
  return out;
}

// The two trends of the figure. The noise has the standard deviation 1.
//   linear   a straight line that rises by 4 over the record
//   sine     a sine wave of amplitude ½ with 8 full periods in the record
export const TRENDS = {linear: {rise: 4}, sine: {amplitude: .5, periods: 8}};
// Returns the value of a trend at the place i of a record of n values. `kind` is 'linear' or 'sine';
// any other kind gives 0.
export function trendAt(kind, i, n) {
  if (kind === 'linear') return TRENDS.linear.rise * (i / (n - 1) - .5);
  if (kind === 'sine') return TRENDS.sine.amplitude * Math.sin(2 * Math.PI * TRENDS.sine.periods * i / n);
  return 0;
}
// Returns the record plus a trend of the kind given.
export function withTrend(x, kind) {
  const n = x.length, out = Float64Array.from(x);
  for (let i = 0; i < n; i++) out[i] += trendAt(kind, i, n);
  return out;
}

// ---------- The estimators ----------
// Returns the window lengths that the estimators use for a record of N values: from 8 to N/4, each about
// √2 times the one before.
export function windowLengths(N) {
  const out = [];
  for (let j = 0; ; j++) { const n = Math.round(8 * 2 ** (j / 2)); if (n > N / 4) break; out.push(n); }
  return out;
}

// Detrended fluctuation analysis (Peng and co-authors, 1994). Returns [{n, F}] for the window lengths given.
// The record is summed to a profile. The profile is cut into windows of n values that do not overlap. In
// each window a polynomial of degree `order` is fitted by least squares and subtracted. F(n) is the root of
// the mean square of what remains. For a record with Hurst exponent H, F(n) grows like n^H.
// A polynomial trend of degree order − 1 in the record has degree `order` in the profile, so it is removed.
export function dfa(x, order = 1, lengths = windowLengths(x.length)) {
  const N = x.length, y = runningSum(x);
  return lengths.map(n => {
    // Polynomials on 0 … n − 1 that are orthogonal to each other: 1, p1 = t − (n − 1)/2, p2 = p1² − (n² − 1)/12.
    // The sum of squares that is left after the fit is Σy² − Σ_j (Σ y·p_j)² / Σ p_j².
    const windows = Math.floor(N / n), mid = (n - 1) / 2, c2 = (n * n - 1) / 12, norm1 = n * (n * n - 1) / 12, norm2 = n * (n * n - 1) * (n * n - 4) / 180;
    let left = 0;
    for (let w = 0; w < windows; w++) {
      const start = w * n, base = y[start]; let s0 = 0, s1 = 0, s2 = 0, sq = 0;
      for (let t = 0; t < n; t++) { const v = y[start + t] - base, p1 = t - mid; s0 += v; s1 += v * p1; s2 += v * (p1 * p1 - c2); sq += v * v; }
      let rest = sq - s0 * s0 / n;
      if (order >= 1) rest -= s1 * s1 / norm1;
      if (order >= 2) rest -= s2 * s2 / norm2;
      left += Math.max(0, rest);
    }
    return {n, F: Math.sqrt(left / (windows * n))};
  });
}

// Returns the polynomials that detrended fluctuation analysis subtracts, as one value for each place of the
// running sum `y`: in each window of n values, the least-squares polynomial of degree `order` (1 or 2).
// The places after the last full window are not covered: the result has floor(N/n)·n values.
export function localTrend(y, n, order = 1) {
  const windows = Math.floor(y.length / n), out = new Float64Array(windows * n), mid = (n - 1) / 2, c2 = (n * n - 1) / 12, norm1 = n * (n * n - 1) / 12, norm2 = n * (n * n - 1) * (n * n - 4) / 180;
  for (let w = 0; w < windows; w++) {
    const start = w * n, base = y[start]; let s0 = 0, s1 = 0, s2 = 0;
    for (let t = 0; t < n; t++) { const v = y[start + t] - base, p1 = t - mid; s0 += v; s1 += v * p1; s2 += v * (p1 * p1 - c2); }
    const a0 = base + s0 / n, a1 = s1 / norm1, a2 = order >= 2 ? s2 / norm2 : 0;
    for (let t = 0; t < n; t++) { const p1 = t - mid; out[start + t] = a0 + a1 * p1 + a2 * (p1 * p1 - c2); }
  }
  return out;
}

// The rescaled range (Hurst, 1951). Returns [{n, RS}] for the window lengths given. In each window of n
// values the mean is subtracted and the values are summed one after the other. R is the largest of these
// sums minus the smallest. S is the standard deviation of the window. RS is the mean of R/S over the
// windows. For a record with Hurst exponent H, RS grows like n^H when n is large.
export function rescaledRange(x, lengths = windowLengths(x.length)) {
  const N = x.length;
  return lengths.map(n => {
    const windows = Math.floor(N / n); let total = 0, used = 0;
    for (let w = 0; w < windows; w++) {
      const start = w * n; let mean = 0, sq = 0;
      for (let t = 0; t < n; t++) mean += x[start + t];
      mean /= n;
      let sum = 0, hi = 0, lo = 0;
      for (let t = 0; t < n; t++) { const d = x[start + t] - mean; sum += d; sq += d * d; if (sum > hi) hi = sum; if (sum < lo) lo = sum; }
      if (sq > 0) { total += (hi - lo) / Math.sqrt(sq / n); used++; }
    }
    return {n, RS: used ? total / used : NaN};
  });
}

// Returns the expected value of R/S for n independent normal values, which is exact for every n
// (Anis and Lloyd, 1976): Γ((n − 1)/2) / (√π Γ(n/2)) · Σ_{i=1}^{n−1} √((n − i)/i).
export function anisLloyd(n) {
  // Γ((n − 1)/2) / Γ(n/2) from its values √π at n = 2 and 2/√π at n = 3, with the step (n − 1)/n from n to n + 2
  let ratio = n % 2 ? 2 / Math.sqrt(Math.PI) : Math.sqrt(Math.PI);
  for (let k = n % 2 ? 3 : 2; k < n; k += 2) ratio *= (k - 1) / k;
  let sum = 0; for (let i = 1; i < n; i++) sum += Math.sqrt((n - i) / i);
  return ratio / Math.sqrt(Math.PI) * sum;
}

// Returns the slope of log(value) against log(n) by least squares: the estimate of H from a list of
// {n, value} with positive values.
export function logSlope(points, value) {
  const used = points.filter(p => value(p) > 0 && Number.isFinite(value(p)));
  return used.length >= 2 ? slope(used.map(p => Math.log(p.n)), used.map(p => Math.log(value(p)))) : NaN;
}

// Returns the three estimates of H for a record, with the points that they are fitted to:
// {dfa1, dfa2, rs} are the slopes, {curve1, curve2, curveRS} the lists [{n, F}] or [{n, RS}].
export function estimates(x, lengths = windowLengths(x.length)) {
  const curve1 = dfa(x, 1, lengths), curve2 = dfa(x, 2, lengths), curveRS = rescaledRange(x, lengths);
  return {dfa1: logSlope(curve1, p => p.F), dfa2: logSlope(curve2, p => p.F), rs: logSlope(curveRS, p => p.RS), curve1, curve2, curveRS};
}

// Returns the record that the figure analyses: fractional Gaussian noise, then the trend, then the shuffle.
// The shuffle comes last, because a reader of a real record can shuffle only the record as it is.
export function makeRecord({n = 4096, H = .7, seed = 1, trend = 'none', shuffle = false} = {}) {
  let x = fgn(n, H, seed);
  if (trend !== 'none') x = withTrend(x, trend);
  return shuffle ? shuffled(x, seed + 7919) : x;
}

// Returns the mean and the standard deviation of each estimate over a list of results of `estimates`.
export function summary(list) {
  const out = {};
  for (const key of ['dfa1', 'dfa2', 'rs']) {
    const values = list.map(e => e[key]), mean = values.reduce((a, b) => a + b, 0) / values.length;
    out[key] = {mean, sd: Math.sqrt(values.reduce((a, b) => a + (b - mean) ** 2, 0) / Math.max(1, values.length - 1))};
  }
  return out;
}

// Returns the exact expected value of F(n)² of detrended fluctuation analysis for fractional Gaussian noise:
// the trace of (I − P)Σ divided by n, where Σ is the covariance of n successive values of fractional Brownian
// motion, Σ[i][j] = ½(i^2H + j^2H − |i − j|^2H), and P projects on the polynomials of degree ≤ order.
// It costs n² steps, so it is meant for tests and for small n.
export function expectedF2(n, H, order = 1) {
  const mid = (n - 1) / 2, c2 = (n * n - 1) / 12, basis = [t => 1, t => t - mid, t => (t - mid) ** 2 - c2].slice(0, order + 1);
  const cov = (i, j) => .5 * (i ** (2 * H) + j ** (2 * H) - Math.abs(i - j) ** (2 * H));
  let trace = 0; for (let i = 1; i <= n; i++) trace += cov(i, i);
  for (const p of basis) {
    let quad = 0, norm = 0;
    for (let i = 0; i < n; i++) { norm += p(i) ** 2; for (let j = 0; j < n; j++) quad += p(i) * cov(i + 1, j + 1) * p(j); }
    trace -= quad / norm;
  }
  return trace / n;
}
