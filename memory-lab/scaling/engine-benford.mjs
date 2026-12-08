// Leading digits and Benford's law. Pure functions, no DOM.
// A positive number x is a point on the "Benford wheel": the circle of u = ⟨log₁₀ x⟩, the fractional part of its
// decimal logarithm, measured in turns. The first significant digit of x is d exactly when log₁₀ d ≤ u < log₁₀(d + 1).
// A change of units, x ↦ a·x, turns every point of the wheel by log₁₀ a.
import {seededRandom} from '../engine.mjs';

export const DIGITS = [1, 2, 3, 4, 5, 6, 7, 8, 9];
export const EDGES = Array.from({length: 10}, (_, k) => Math.log10(k + 1));    // log₁₀ 1, …, log₁₀ 10: the sector ends
export const LAW = DIGITS.map(d => Math.log10(1 + 1 / d));                      // Benford's law, P(D = d)
export const LOG2 = Math.log10(2);
export const N_MAX = 5000;
export const frac = x => x - Math.floor(x);

// The first significant digit of a positive double, exactly. toExponential(16) rounds the double to 17
// significant digits. Next to a power of 10 the doubles are more than 10^−16 apart in relative terms, so this
// rounding never carries into a new power of 10, and the first character is the first digit.
export function leadingDigit(x) {
  if (!(x > 0) || !Number.isFinite(x)) throw new RangeError('leadingDigit needs a finite positive number');
  return Number(x.toExponential(16)[0]);
}

// The digit whose sector contains the point u of the wheel, 0 ≤ u < 1.
export function digitAt(u) {
  for (let d = 9; d > 1; d--) if (u >= EDGES[d - 1]) return d;
  return 1;
}

// ---------- the four kinds of data ----------
// Each kind gives the decimal logarithms of its numbers, so that numbers far beyond the range of doubles
// (2^5000) need no special care. The random kinds use a seed, so the same N gives the same numbers.
export const KINDS = {
  lognormal: {name: 'Six decades', mean: 3, sd: 1},        // log₁₀ x normal with mean 3 and standard deviation 1
  uniform: {name: 'Even spread', lo: 0, hi: 1e6},          // x uniform between 0 and 10^6
  narrow: {name: 'Narrow', lo: 120, hi: 190},              // x uniform between 120 and 190
  powers: {name: 'Powers of 2'},                           // x = 2^k for k = 1, …, N
};

// Decimal logarithms of N_MAX numbers of the given kind, and for each number a second value in [0, 1) that the
// figure uses as the distance from the centre of the wheel.
export function makeData(kind, seed = 1938) {
  const logs = new Float64Array(N_MAX), radii = new Float64Array(N_MAX), random = seededRandom(seed), k = KINDS[kind];
  for (let i = 0; i < N_MAX; i++) {
    if (kind === 'powers') { logs[i] = (i + 1) * LOG2; radii[i] = i / N_MAX; continue; }
    if (kind === 'lognormal') {                                     // Box–Muller
      const u1 = 1 - random(), u2 = random();
      logs[i] = k.mean + k.sd * Math.sqrt(-2 * Math.log(u1)) * Math.cos(2 * Math.PI * u2);
    } else logs[i] = Math.log10(k.lo + (k.hi - k.lo) * (1 - random()));   // 1 − random() is in (0, 1], so x > 0
    radii[i] = random();
  }
  return {kind, logs, radii};
}

// Positions on the wheel after a change of units by a = 10^shift.
export function positions(logs, shift, n = logs.length) {
  const out = new Float64Array(n);
  for (let i = 0; i < n; i++) out[i] = frac(logs[i] + shift);
  return out;
}

// How many of the first n numbers have first digit 1, …, 9 after the change of units.
export function digitCounts(logs, shift, n = logs.length) {
  const counts = new Array(9).fill(0);
  for (let i = 0; i < n; i++) counts[digitAt(frac(logs[i] + shift)) - 1]++;
  return counts;
}
export const sharesOf = counts => { const n = counts.reduce((a, b) => a + b, 0); return counts.map(c => c / n); };
// The largest difference between a list of nine shares and the law.
export const largestGap = shares => Math.max(...shares.map((s, i) => Math.abs(s - LAW[i])));

// ---------- exact digit distributions ----------

// Digit probabilities of a number uniform between lo and hi, 0 ≤ lo < hi.
export function uniformShares(lo, hi) {
  const top = Math.floor(Math.log10(hi)), bottom = lo > 0 ? Math.floor(Math.log10(lo)) : top - 40, len = hi - lo;
  return DIGITS.map(d => {
    let sum = 0;
    for (let k = bottom; k <= top; k++) { const a = d * 10 ** k, b = (d + 1) * 10 ** k; sum += Math.max(0, Math.min(b, hi) - Math.max(a, lo)); }
    return sum / len;
  });
}
// P(S(X) ≤ t) for X uniform between lo and hi, 0 ≤ lo < hi, where S(X) in [1, 10) is the significand.
export function uniformSignificandCdf(lo, hi, t) {
  const top = Math.floor(Math.log10(hi)), bottom = lo > 0 ? Math.floor(Math.log10(lo)) : top - 40;
  let sum = 0;
  for (let k = bottom; k <= top; k++) sum += Math.max(0, Math.min(t * 10 ** k, hi) - Math.max(10 ** k, lo));
  return sum / (hi - lo);
}

// P(log d ≤ ⟨Y⟩ < log(d + 1)) for Y normal with mean mu and standard deviation sd. The density of ⟨Y⟩ is
// 1 + 2 Σ e^{−2π²sd²n²} cos 2πn(u − mu); integrating it over an arc gives this series.
export function normalShares(mu, sd, terms = 60) {
  const arc = (a, b) => {
    let sum = b - a;
    for (let n = 1; n <= terms; n++) {
      const w = Math.exp(-2 * Math.PI * Math.PI * sd * sd * n * n); if (w < 1e-18) break;
      sum += w / (Math.PI * n) * (Math.sin(2 * Math.PI * n * (b - mu)) - Math.sin(2 * Math.PI * n * (a - mu)));
    }
    return sum;
  };
  return DIGITS.map(d => arc(EDGES[d - 1], EDGES[d]));
}

// The digit probabilities of the distribution that a kind of data is drawn from, after the change of units.
// For the powers of 2 there is no distribution; the limit of the shares as N grows is the law.
export function modelShares(kind, shift) {
  const k = KINDS[kind], a = 10 ** shift;
  if (kind === 'lognormal') return normalShares(k.mean + shift, k.sd);
  if (kind === 'uniform' || kind === 'narrow') return uniformShares(k.lo * a, k.hi * a);
  return LAW.slice();
}

// The share of digit d against the shift, at steps + 1 shifts from 0 to 1: for the sample, and for the model.
export function sampleCurve(logs, n, d = 1, steps = 200) {
  return Array.from({length: steps + 1}, (_, j) => {
    const s = j / steps, lo = EDGES[d - 1], hi = EDGES[d];
    let c = 0; for (let i = 0; i < n; i++) { const u = frac(logs[i] + s); if (u >= lo && u < hi) c++; }
    return [s, c / n];
  });
}
export function modelCurve(kind, d = 1, steps = 200) {
  return Array.from({length: steps + 1}, (_, j) => [j / steps, modelShares(kind, j / steps)[d - 1]]);
}

// ---------- one number on the wheel, and the powers of 2 exactly ----------

// x = S·10^k with 1 ≤ S < 10: the exponent k (which turn of the spiral), the position u = log₁₀ S on the wheel,
// and the first digit d. The digit comes from the decimal string, so it is exact also next to a sector end.
export function onWheel(x) {
  const d = leadingDigit(x), k = Number(x.toExponential(16).split('e')[1]);
  return {k, u: Math.min(Math.max(Math.log10(x) - k, 0), 1 - 1e-16), d};
}

// 2^n as an exact decimal string (BigInt), and the first digits of 2^0, …, 2^(count − 1) from these strings.
export const powerOf2 = n => (1n << BigInt(n)).toString();
export function firstDigitsOfPowersOf2(count) {
  const out = new Uint8Array(count); let x = 1n;
  for (let n = 0; n < count; n++, x <<= 1n) out[n] = x.toString().charCodeAt(0) - 48;
  return out;
}
// The counts of the nine first digits among 2^0, …, 2^999999 that OEIS A008952 reports (comment of R. G. Wilson v).
export const A008952_MILLION = [301030, 176093, 124937, 96911, 79182, 66947, 57990, 51154, 45756];
