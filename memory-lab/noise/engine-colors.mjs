// The colours of noise: one list of seeded random numbers, shaped in the frequency domain into white, pink, brown
// and black noise. Pure functions, no DOM. The shared tools (generator, transform, spectrum, fits) are in engine.mjs.
import {whiteNoise, powerSpectrum, colouredNoise, logBins, fft, spectrumSlope} from './engine.mjs';

// The length of every signal of the chapter, and the four named colours: the exponent β of S(f) ∝ f^−β.
export const N = 4096;
export const COLOURS = [['white', 0], ['pink', 1], ['brown', 2], ['black', 3]];
export const colourOf = beta => COLOURS.find(([, b]) => Math.abs(b - beta) < 1e-9)?.[0] ?? null;

// The signal of the figures: coloured noise of length N from one seed (same phases for every β).
export const signal = (beta, seed = 1, n = N) => colouredNoise(n, beta, seed);

// The slope of a spectrum on log–log axes, for bins kMin ≤ k ≤ kMax: the shared unbiased fit of engine.mjs, a
// least-squares line through ln P[k] against ln k with the weight 1/k (see spectrumSlope there for why it has no bias).
export const spectralSlope = (p, kMin = 1, kMax = p.length - 2) => spectrumSlope(p, {kmin: kMin, kmax: kMax});

// The spectrum of a signal: the power of each bin, the averages over bins of equal width on a log scale (to draw),
// and the slope. Frequencies are in cycles per sample: bin k is k/n. Only bins up to fMax enter the slope.
export function spectrumOf(x, {perOctave = 4, fMax = .5} = {}) {
  const n = x.length, p = powerSpectrum(x), {fs, ps} = logBins(p, perOctave);
  const slope = spectralSlope(p, 1, Math.min(n / 2 - 1, Math.floor(fMax * n + 1e-9)));
  return {p, f: fs.map(k => k / n), ps, slope};
}
export const fittedSlope = (x, fMax = .5) => spectrumOf(x, {fMax}).slope;

// Power per octave: the sum of the power of the bins k with 2^j ≤ k < 2^(j+1), for j = 0, 1, … up to the last full
// octave below the bin n/2. Each octave holds twice as many bins as the one before.
export function octavePowers(p) {
  const top = p.length - 1, out = [];
  for (let lo = 1; 2 * lo <= top; lo *= 2) {
    let s = 0; for (let k = lo; k < 2 * lo; k++) s += p[k];
    out.push({lo, hi: 2 * lo, power: s});
  }
  return out;
}
// The ratio of the power of one octave to the power of the octave below it, measured as 2^s, where s is the slope of
// log₂(power) against the octave number j, fitted over the octaves j ≥ from (the lowest octaves hold 1, 2, 4 bins
// and are too noisy).
export function octaveRatio(octaves, from = 3) {
  const js = [], ls = [];
  octaves.forEach((o, j) => { if (j >= from) { js.push(j); ls.push(Math.log2(o.power)); } });
  const mj = js.reduce((a, b) => a + b) / js.length, ml = ls.reduce((a, b) => a + b) / ls.length;
  let sxy = 0, sxx = 0; js.forEach((j, i) => { sxy += (j - mj) * (ls[i] - ml); sxx += (j - mj) ** 2; });
  return 2 ** (sxy / sxx);
}
// The ratio for an exact power law S(f) = f^−β: ∫ from 2f to 4f divided by ∫ from f to 2f equals 2^(1 − β).
export const theoryRatio = beta => 2 ** (1 - beta);
// The expected power of octave j of the shaped noise: the gain of bin k is k^−β, so it is Σ k^−β over the octave.
export function expectedOctave(lo, beta) { let s = 0; for (let k = lo; k < 2 * lo; k++) s += k ** -beta; return s; }

// The running sum y_t = x_0 + … + x_t of a list whose mean has been removed. Then the sum ends at 0, where it
// started, and its power spectrum is exactly P_x(k) / (4 sin²(πk/n)) for k ≥ 1.
export function runningSum(x) {
  const n = x.length; let m = 0; for (const v of x) m += v; m /= n;
  const y = new Float64Array(n); let s = 0;
  for (let t = 0; t < n; t++) { s += x[t] - m; y[t] = s; }
  return y;
}
export const sumGain = (k, n) => 1 / (4 * Math.sin(Math.PI * k / n) ** 2);
// The fits of the running-sum figure use the frequencies up to 1/8 cycle per sample, where 2 sin(πf) is within
// 3 % of 2πf, so the gain is close to the power law 1/(2πf)²: it lowers the slope by 1.997 instead of 2.
export const SUM_FMAX = 1 / 8;

// The spread (standard deviation) of a list, and the spread of its first 1/part divided by the spread of the whole.
export function spread(x, a = 0, b = x.length) {
  let m = 0; for (let i = a; i < b; i++) m += x[i]; m /= b - a;
  let v = 0; for (let i = a; i < b; i++) v += (x[i] - m) ** 2;
  return Math.sqrt(v / (b - a));
}
export const windowRatio = (x, part = 4) => spread(x, 0, Math.floor(x.length / part)) / spread(x);
// For a random walk of n steps (a running sum of independent numbers of variance 1, started at 0), the expected
// sample variance about the mean is (n² − 1)/(6n) when the walk takes the values y_1 … y_n.
export const walkVariance = n => (n * n - 1) / (6 * n);

// The signals of the zoom trio: white and pink from colouredNoise, brown as the running sum of white noise (a walk
// that does not have to end where it started). Each comes with the vertical factor that the trio uses.
export function zoomSignal(kind, seed = 3, n = N) {
  if (kind === 'brown') { const x = whiteNoise(n, seed), y = new Float64Array(n); let s = 0; for (let t = 0; t < n; t++) { s += x[t]; y[t] = s; } return y; }
  return colouredNoise(n, kind === 'pink' ? 1 : 0, seed);
}
export const ZOOM_FACTOR = {white: 1, pink: 1, brown: 2};
// H = (β − 1)/2 for 1 < β < 3, and the factor 4^H that a window 1/4 as long needs.
export const hurst = beta => (beta - 1) / 2;

// The noise for the loudspeaker: the same shaping as colouredNoise, but the bins below lowBin are set to 0, so that a
// brown or black noise does not put most of its power below what a loudspeaker can play. Scaled to peak 1.
export function shapedNoise(n, beta, seed = 1, lowBin = 1) {
  const re = whiteNoise(n, seed), im = new Float64Array(n);
  fft(re, im);
  for (let k = 0; k < n; k++) {
    const f = Math.min(k, n - k), g = f < lowBin ? 0 : f ** (-beta / 2);
    re[k] *= g; im[k] *= g;
  }
  fft(re, im, true);
  let peak = 0; for (let i = 0; i < n; i++) peak = Math.max(peak, Math.abs(re[i]));
  for (let i = 0; i < n; i++) re[i] /= peak || 1;
  return re;
}
