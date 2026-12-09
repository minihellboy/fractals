// Noise and chance: the shared tools of every chapter. A chapter's own mathematics is in engine-<key>.mjs.
// Everything here is deterministic for a given seed, so a figure and its test see the same numbers.
import {seededRandom} from '../engine.mjs';
import {fft, slope} from '../work/engine.mjs';

export {seededRandom, fft, slope};

// A standard Gaussian number from two uniform numbers (Box–Muller). 1 − u keeps the logarithm finite.
export const gaussian = random => Math.sqrt(-2 * Math.log(Math.max(1e-300, 1 - random()))) * Math.cos(2 * Math.PI * random());

// n independent standard Gaussian numbers from one seed.
export function whiteNoise(n, seed = 1) {
  const random = seededRandom(seed), x = new Float64Array(n);
  for (let i = 0; i < n; i++) x[i] = gaussian(random);
  return x;
}

// The power spectrum of a real sequence whose length n is a power of 2: P[k] = |X_k|² / n for k = 0 … n/2,
// where X is the discrete Fourier transform. The frequency of bin k is k/n cycles per sample.
export function powerSpectrum(x) {
  const n = x.length, re = Float64Array.from(x), im = new Float64Array(n);
  fft(re, im);
  const p = new Float64Array(n / 2 + 1);
  for (let k = 0; k <= n / 2; k++) p[k] = (re[k] ** 2 + im[k] ** 2) / n;
  return p;
}

// Noise with the power law S(f) ∝ f^−β, made by spectral shaping: transform white noise, multiply bin k by
// k^(−β/2), transform back. The same seed gives the same phases for every β, so only the colour changes.
// The mean (bin 0) is set to 0. The result is scaled to unit standard deviation.
export function colouredNoise(n, beta, seed = 1) {
  const re = whiteNoise(n, seed), im = new Float64Array(n);
  fft(re, im);
  re[0] = im[0] = 0;
  for (let k = 1; k < n; k++) { const f = Math.min(k, n - k), g = f ** (-beta / 2); re[k] *= g; im[k] *= g; }
  fft(re, im, true);
  let mean = 0; for (let i = 0; i < n; i++) mean += re[i]; mean /= n;
  let v = 0; for (let i = 0; i < n; i++) { re[i] -= mean; v += re[i] ** 2; }
  const s = Math.sqrt(v / n) || 1;
  for (let i = 0; i < n; i++) re[i] /= s;
  return re;
}

// Average a spectrum over bins of equal width on a log scale (from bin 1 to n/2): returns the centre
// frequencies (in bins) and the mean power in each bin. Empty bins are skipped. Use it to DRAW a spectrum.
// Do not fit a slope to it: the low bins hold few values, and the log of a mean of few values is low on
// average, so a fitted slope comes out too high: about 0.035 for one periodogram of 2^14 samples, about 0.055 for 1024 to 4096. Fit with spectrumSlope.
export function logBins(p, perOctave = 3) {
  const fs = [], ps = [], top = p.length - 1, step = 2 ** (1 / perOctave);
  for (let lo = 1; lo <= top; lo *= step) {
    const a = Math.ceil(lo), b = Math.min(top, Math.ceil(lo * step) - 1);
    if (b < a) continue;
    let s = 0; for (let k = a; k <= b; k++) s += p[k];
    fs.push(Math.sqrt(a * b)); ps.push(s / (b - a + 1));
  }
  return {fs, ps};
}

// The slope of log y against log x: the exponent of a power law y ∝ x^s fitted by least squares.
export function logSlope(xs, ys) {
  const lx = [], ly = [];
  for (let i = 0; i < xs.length; i++) if (xs[i] > 0 && ys[i] > 0) { lx.push(Math.log(xs[i])); ly.push(Math.log(ys[i])); }
  return slope(lx, ly);
}

// The exponent s of P(f) ∝ f^s, fitted to a periodogram without bias: a weighted least-squares line through
// (ln k, ln P[k]) for every bin k in [kmin, kmax], with weight 1/k so that each octave counts the same. For
// Gaussian noise each P[k] is its mean times an exponential number, so ln P[k] is low by the same constant
// (Euler's γ) in every bin; a constant shift does not change the slope.
export function spectrumSlope(p, {kmin = 1, kmax = p.length - 2} = {}) {
  let w = 0, mx = 0, my = 0;
  for (let k = kmin; k <= kmax; k++) if (p[k] > 0) { const a = 1 / k; w += a; mx += a * Math.log(k); my += a * Math.log(p[k]); }
  mx /= w; my /= w;
  let num = 0, den = 0;
  for (let k = kmin; k <= kmax; k++) if (p[k] > 0) { const a = 1 / k, dx = Math.log(k) - mx; num += a * dx * (Math.log(p[k]) - my); den += a * dx * dx; }
  return num / den;
}
