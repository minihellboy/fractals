// Noise and chance, chapter 3, "Zoom into a random path": fractional Brownian motion, made exactly by circulant
// embedding (the method of Davies and Harte), the correlation of its steps, the zoom that maps a piece of the path to
// the whole, and an estimate of H from one sample. Pure functions: a figure and its test see the same numbers.
import {seededRandom, gaussian, fft, slope} from './engine.mjs';
import {spectralSurface} from '../work/engine.mjs';

// The covariance of fractional Gaussian noise, the steps X_k = B_H(k + 1) − B_H(k) of a path with unit time steps:
// γ(k) = (|k − 1|^2H − 2|k|^2H + |k + 1|^2H) / 2. γ(0) = 1, and γ(k) = 0 for k ≠ 0 when H = 1/2.
export const stepCovariance = (k, H) => (Math.abs(k - 1) ** (2 * H) - 2 * Math.abs(k) ** (2 * H) + Math.abs(k + 1) ** (2 * H)) / 2;

// The correlation of two adjacent steps: γ(1) = (2^2H − 2) / 2 = 2^(2H − 1) − 1.
export const adjacentCorrelation = H => 2 ** (2 * H - 1) - 1;

// The covariance of the path itself: E B_H(s) B_H(t) = (s^2H + t^2H − |t − s|^2H) / 2.
export const pathCovariance = (s, t, H) => (Math.abs(s) ** (2 * H) + Math.abs(t) ** (2 * H) - Math.abs(t - s) ** (2 * H)) / 2;

// The eigenvalues of the circulant matrix of size 2n whose first row is γ(0), γ(1), …, γ(n), γ(n − 1), …, γ(1).
// Its top-left n × n block is the covariance matrix of n steps. One FFT gives all eigenvalues; they are real
// because the row is symmetric.
export function circulantEigenvalues(n, H) {
  const m = 2 * n, re = new Float64Array(m), im = new Float64Array(m);
  for (let j = 0; j <= n; j++) re[j] = stepCovariance(j, H);
  for (let j = 1; j < n; j++) re[m - j] = re[j];
  fft(re, im);
  return re;
}

const cache = new Map();
const eigenvalues = (n, H) => {
  const key = `${n}:${H}`;
  if (!cache.has(key)) { if (cache.size > 24) cache.clear(); cache.set(key, circulantEigenvalues(n, H)); }
  return cache.get(key);
};

// n steps of fractional Gaussian noise (n a power of 2), exactly: weight 2n complex Gaussian numbers by √(λ_k / 2n),
// transform once, and keep the real part of the first n entries. Its covariance is γ (see the test). The same seed
// gives the same random numbers for every H, so only the correlation changes with H.
export function fractionalNoise(n, H, seed = 1) {
  const lambda = eigenvalues(n, H), m = 2 * n, random = seededRandom(seed), re = new Float64Array(m), im = new Float64Array(m);
  for (let k = 0; k < m; k++) {
    const w = Math.sqrt(Math.max(0, lambda[k]) / m);
    re[k] = w * gaussian(random); im[k] = w * gaussian(random);
  }
  fft(re, im);
  return re.slice(0, n);
}

// The path B_H(0), B_H(1), …, B_H(n): the running sum of the steps. B_H(0) = 0.
export function fractionalPath(n, H, seed = 1) {
  const x = fractionalNoise(n, H, seed), path = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) path[i + 1] = path[i] + x[i];
  return path;
}

// The sample autocovariance of a sequence at lag k (mean not removed: the noise has mean 0 by construction).
export function sampleCovariance(x, k) {
  let s = 0; for (let i = 0; i + k < x.length; i++) s += x[i] * x[i + k];
  return s / (x.length - k);
}

// The measured correlation of adjacent steps of a path.
export function measuredAdjacent(path) {
  let a = 0, b = 0;
  for (let i = 1; i < path.length; i++) { const d = path[i] - path[i - 1]; b += d * d; if (i > 1) a += d * (path[i - 1] - path[i - 2]); }
  return (a / (path.length - 2)) / (b / (path.length - 1));
}

// The mean square difference of a path at lag d: the average of (B(i + d) − B(i))² over all i.
export function meanSquare(path, d) {
  let s = 0; const n = path.length - d;
  for (let i = 0; i < n; i++) s += (path[i + d] - path[i]) ** 2;
  return s / n;
}

// Estimate H from one sample: the mean square difference at the lags 1, 2, 4, …, fitted by a line on log–log
// axes. Its slope is 2H, because E(B(t + d) − B(t))² = d^2H.
export const LAGS = [1, 2, 4, 8, 16, 32, 64, 128, 256];
export function estimateHurst(path, lags = LAGS) {
  const ms = lags.map(d => meanSquare(path, d)), s = slope(lags.map(Math.log), ms.map(Math.log));
  const mx = lags.reduce((a, d) => a + Math.log(d), 0) / lags.length, my = ms.reduce((a, v) => a + Math.log(v), 0) / lags.length;
  return {lags, ms, slope: s, H: s / 2, intercept: my - s * mx};
}

// The zoom. A window of the path that is 4^−depth of its length, starting at the step `start`, is moved to start at 0,
// stretched by 4^depth in time and by 4^(depth · exponent) in height. With exponent = H it has the same law as the
// whole path. The check: the size of a step at 1/64 of the panel width, in the stretched window and in the whole path.
// Its expected ratio is 4^(depth · (exponent − H)): exactly 1 when the exponent is H.
export const ZOOM = 4, PROBE = 64;
export function zoomWindow(path, start, depth, exponent) {
  const n = path.length - 1, len = n / ZOOM ** depth, s = Math.max(0, Math.min(n - len, Math.round(start)));
  const height = ZOOM ** (depth * exponent), out = new Float64Array(len + 1);
  for (let i = 0; i <= len; i++) out[i] = (path[s + i] - path[s]) * height;
  return {start: s, len, time: ZOOM ** depth, height, window: out};
}
export function stepRatio(path, windowed) {
  const n = path.length - 1, len = windowed.length - 1;
  return Math.sqrt(meanSquare(windowed, len / PROBE) / meanSquare(path, n / PROBE));
}
export const expectedRatio = (depth, exponent, H) => ZOOM ** (depth * (exponent - H));

// Dimensions of graphs of self-similar Gaussian surfaces, D = n + 1 − H (Gneiting and Schlather): a path, n = 1, and a
// surface over the plane, n = 2.
export const pathDimension = H => 2 - H, surfaceDimension = H => 3 - H;

// The Hurst exponent of one row of a field of side N, and of all its rows together, from the lags 1, 2, 4, 8, 16.
export const FIELD_LAGS = [1, 2, 4, 8, 16];
export function rowHurst(field, N, row, lags = FIELD_LAGS) {
  const p = field.subarray(row * N, row * N + N);
  return estimateHurst(p, lags).H;
}
export function fieldHurst(field, N, lags = FIELD_LAGS) {
  const ms = lags.map(d => { let s = 0; for (let y = 0; y < N; y++) for (let x = 0; x + d < N; x++) s += (field[y * N + x + d] - field[y * N + x]) ** 2; return s / (N * (N - d)); });
  return slope(lags.map(Math.log), ms.map(Math.log)) / 2;
}

// The surface of the last figure: 129 × 129 heights (scaled to [0, 1]) cut out of a spectral field twice as wide,
// every second point, as spectralSurface of /work/ does it.
export const SURFACE_LEVEL = 7, SURFACE_OPTIONS = {periods: 2, stride: 2};
export const surface = (H, seed) => spectralSurface(SURFACE_LEVEL, H, seed, SURFACE_OPTIONS);
