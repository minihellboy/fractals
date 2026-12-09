// "Pink noise from many clocks": the mathematics of the chapter. No DOM.
// A clock is the first-order recursive filter (AR(1)) x ← a·x + √(1 − a²)·g with a = e^(−1/τ): a slow random
// process with the time constant τ steps and the variance 1. Its spectrum has a corner at f = 1/(2πτ). A sum of
// clocks whose time constants are spread evenly on a log scale has a spectrum close to 1/f between the corners.
// The dice program (Voss, as improved by McCartney) builds the same kind of signal with two random numbers per step.
// Frequencies are in cycles per step, from 0 to 1/2. Spectra are densities: ∫ S(f) df over [−1/2, 1/2] is the variance.
import {seededRandom, gaussian, powerSpectrum, logBins, logSlope, spectrumSlope} from './engine.mjs';

// ---- one clock ----
export const coefficient = tau => Math.exp(-1 / tau);                 // a = e^(−1/τ)
export const timeConstant = a => -1 / Math.log(a);                    // τ = −1 / ln a
export const cornerFrequency = tau => 1 / (2 * Math.PI * tau);        // f_c = 1/(2πτ)

// The exact spectrum of the discrete filter: S(f) = (1 − a²) / |1 − a·e^(−2πif)|².
export function clockSpectrum(tau, f) {
  const a = coefficient(tau);
  return (1 - a * a) / (1 - 2 * a * Math.cos(2 * Math.PI * f) + a * a);
}
// The Lorentzian of the continuous process with the same τ and variance: 2τ / (1 + (2πfτ)²).
export const lorentzian = (tau, f) => 2 * tau / (1 + (2 * Math.PI * f * tau) ** 2);

// n steps of one clock. The first state is drawn from the stationary law N(0, 1), so there is no transient.
// The same as clockSum(n, [τ], seed) below.
export const clockSignal = (n, tau, seed = 1) => clockSum(n, [tau], seed);

// The expected periodogram of n steps of a clock, |X_k|²/n, exactly: Σ_{|m|<n} (1 − |m|/n) a^|m| cos(2πkm/n).
// It differs from clockSpectrum(τ, k/n) only by the leakage of a finite record, about 2τ/n relative at high f.
export function expectedPeriodogram(tau, n, k) {
  const a = coefficient(tau);
  let s = 1, am = 1;
  for (let m = 1; m < n; m++) { am *= a; if (am < 1e-18) break; s += 2 * (1 - m / n) * am * Math.cos(2 * Math.PI * k * m / n); }
  return s;
}

// The sizes of the measurements on this page: steps = segment × count.
export const ONE = {segment: 1 << 13, count: 16};          // one clock: 131,072 steps
export const MANY = {segment: 1 << 15, count: 8};          // many clocks: 262,144 steps
export const DICE = {segment: 1 << 13, count: 16};         // the dice: 131,072 steps

// ---- many clocks ----
export const TAU_MIN = 2;
// K time constants from TAU_MIN to TAU_MIN·2^(K−1): spaced by a factor 2 ('log') or by equal steps ('linear').
export function spacing(K, mode = 'log', tauMin = TAU_MIN) {
  const top = tauMin * 2 ** (K - 1);
  return Array.from({length: K}, (_, j) => mode === 'log' || K === 1 ? tauMin * 2 ** j : tauMin + (top - tauMin) * j / (K - 1));
}
export const sumSpectrum = (taus, f) => taus.reduce((s, t) => s + clockSpectrum(t, f), 0);

// The sum of independent clocks, one per time constant, all from one seeded generator, as a program that can be
// run a piece at a time: fill(x, from, to) writes the steps from … to − 1.
export function createClockSum(taus, seed = 1) {
  const random = seededRandom(seed), K = taus.length;
  const a = taus.map(coefficient), b = a.map(v => Math.sqrt(1 - v * v)), s = taus.map(() => gaussian(random));
  return {fill(x, from, to) {
    for (let i = from; i < to; i++) {
      let sum = 0;
      for (let j = 0; j < K; j++) { sum += s[j]; s[j] = a[j] * s[j] + b[j] * gaussian(random); }
      x[i] = sum;
    }
  }};
}
export function clockSum(n, taus, seed = 1) {
  const x = new Float64Array(n);
  createClockSum(taus, seed).fill(x, 0, n);
  return x;
}

// The band where the sum should look like 1/f: from twice the slowest corner to half the fastest one.
// null when it is shorter than one octave.
export function middleBand(taus) {
  const lo = 2 * cornerFrequency(Math.max(...taus)), hi = cornerFrequency(Math.min(...taus)) / 2;
  return hi >= 2 * lo ? [lo, hi] : null;
}

// ---- measuring a spectrum ----
// The average of the periodograms of consecutive segments of length `segment` (a power of 2), averaged in bins of
// equal width on a log scale. Frequencies in cycles per step. A constant shifts only bin 0, which is not used, so the
// mean of the signal needs no removal. createAverager adds one segment at a time, for figures that work in slices.
export function createAverager(segment, perOctave = 4) {
  const sum = new Float64Array(segment / 2 + 1);
  const avg = {count: 0,
    add(part) { const p = powerSpectrum(part); for (let k = 0; k < p.length; k++) sum[k] += p[k]; avg.count++; },
    result() {
      const raw = sum.map(v => v / Math.max(1, avg.count)), {fs, ps} = logBins(raw, perOctave);
      return {f: fs.map(k => k / segment), p: ps, raw};
    }};
  return avg;
}
// The same measurement on a program that writes its steps with fill(part, from, to). The generator yields after
// each chunk of steps, so that a figure can spread the work over several frames. The final value is the result.
export function* measureProgram(fill, segment, count, perOctave = 4, chunk = 4096) {
  const avg = createAverager(segment, perOctave), part = new Float64Array(segment);
  for (let c = 0; c < count; c++) {
    for (let from = 0; from < segment; from += chunk) {
      fill(part, from, Math.min(segment, from + chunk));
      if (from + chunk >= segment) avg.add(part);
      yield {avg, part, done: from + chunk >= segment};
    }
  }
  return avg.result();
}
export function measuredSpectrum(x, segment, perOctave = 4) {
  const avg = createAverager(segment, perOctave);
  for (let c = 0; (c + 1) * segment <= x.length; c++) avg.add(x.subarray(c * segment, (c + 1) * segment));
  return avg.result();
}

// The slope of log S against log f in the band lo ≤ f ≤ hi, fitted to the averaged periodogram m.raw (not to the
// log bins, whose few low values would bias the fit) with the shared spectrumSlope: every bin, weight 1/k.
// Each raw bin averages the same number of periodograms, so the log of every bin is low by the same constant
// and the slope is not biased.
export function bandSlope(m, lo, hi) {
  const segment = 2 * (m.raw.length - 1), kmin = Math.max(1, Math.ceil(lo * segment)), kmax = Math.min(m.raw.length - 2, Math.floor(hi * segment));
  return kmax - kmin >= 2 ? spectrumSlope(m.raw, {kmin, kmax}) : NaN;
}
// The same fit applied to a theory curve S(f), sampled at 24 points per octave.
export function theorySlope(S, lo, hi) {
  const xs = [], ys = [], n = Math.max(3, Math.round(24 * Math.log2(hi / lo)));
  for (let i = 0; i <= n; i++) { const f = lo * (hi / lo) ** (i / n); xs.push(f); ys.push(S(f)); }
  return logSlope(xs, ys);
}

// ---- the dice program ----
// ctz(n): the number of trailing zero bits of n ≥ 1.
export const ctz = n => 31 - Math.clz32(n & -n);

export const DIE_VARIANCE = 35 / 12;              // the variance of one fair die with faces 1 … 6
export const DIE_MEAN = 3.5;

// K dice. Row 0 is rerolled at every step. At step n = 1, 2, 3, … row 1 + ctz(n) is rerolled too, if it exists.
// So row k ≥ 1 changes at the steps n = 2^(k−1), 3·2^(k−1), 5·2^(k−1), …: once every 2^k steps.
export function createDice(K, seed = 1) {
  const random = seededRandom(seed), roll = () => 1 + Math.floor(6 * random());
  const rows = Int8Array.from({length: K}, roll);
  const dice = {rows, n: 0, changed: -1, sum: rows.reduce((s, v) => s + v, 0),
    step() {
      dice.n++;
      rows[0] = roll();
      const k = 1 + ctz(dice.n);
      dice.changed = k < K ? k : -1;
      if (k < K) rows[k] = roll();
      let s = 0; for (let j = 0; j < K; j++) s += rows[j];
      dice.sum = s;
      return s;
    }};
  return dice;
}
// The same program as a writer of steps, for measureProgram.
export function diceProgram(K, seed = 1) {
  const dice = createDice(K, seed);
  return {dice, fill(x, from, to) { for (let i = from; i < to; i++) x[i] = dice.step(); }};
}
// Voss's original rule, as Gardner (1978) describes it according to Pachet et al. (2015): at step n, reroll every
// die whose bit changes between n − 1 and n in base 2. Those are the bits 0 … ctz(n). Row k is again held for 2^k steps.
export const vossChangedRows = (n, K) => Array.from({length: Math.min(K, ctz(n) + 1)}, (_, k) => k);
// The sums of n steps.
export function diceSignal(n, K, seed = 1) {
  const dice = createDice(K, seed), x = new Float64Array(n);
  for (let i = 0; i < n; i++) x[i] = dice.step();
  return x;
}
// The rows that change at step n (row 0 always, and row 1 + ctz(n) if it exists).
export const changedRows = (n, K) => 1 + ctz(n) < K ? [0, 1 + ctz(n)] : [0];

// The spectrum of the dice sum, averaged over time. A row held for T steps has the autocovariance
// σ²·max(0, 1 − |m|/T), whose spectrum is σ²·sin²(πfT) / (T·sin²(πf)) (the Fejér kernel).
export function heldSpectrum(T, f) {
  const s = Math.sin(Math.PI * f);
  return Math.abs(s) < 1e-12 ? T : Math.sin(Math.PI * f * T) ** 2 / (T * s * s);
}
export function diceSpectrum(K, f) {
  let s = 1;
  for (let k = 1; k < K; k++) s += heldSpectrum(2 ** k, f);
  return DIE_VARIANCE * s;
}
// The band where the dice sum should look like 1/f: from 2/2^(K−1) to 1/8. null when shorter than one octave.
export function diceBand(K) {
  const lo = 2 / 2 ** (K - 1), hi = 1 / 8;
  return hi >= 2 * lo ? [lo, hi] : null;
}

// ---- the derivation ----
// For the Lorentzian, f·S(f) = sech(ln(2πfτ)) / (2π): one bump of the same shape for every τ, moved along log f.
export const bump = (tau, f) => f * lorentzian(tau, f);
// With time constants spaced by a factor r, the sum of the bumps is close to 1/(2 ln r): S(f) ≈ 1 / (2 ln r · f).
export const plateau = (r = 2) => 1 / (2 * Math.log(r));
export const bumpSum = (taus, f) => taus.reduce((s, t) => s + bump(t, f), 0);
// The highest ÷ the lowest value of the summed bumps on 61 points spread evenly on log f over [lo, hi].
export function bumpSpread(taus, [lo, hi]) {
  let a = Infinity, b = 0;
  for (let i = 0; i <= 60; i++) { const v = bumpSum(taus, lo * (hi / lo) ** (i / 60)); a = Math.min(a, v); b = Math.max(b, v); }
  return b / a;
}
