// The multifractal spectrum of a multiplicative cascade on [0, 1], and its measurement by the
// method of moments. Pure functions, no DOM. Logarithms are to base 2 unless a name says otherwise.
import {seededRandom} from '../engine.mjs';

const LN2 = Math.LN2, xlog2x = x => x > 0 ? x * Math.log2(x) : 0;

// ---------- The binomial cascade: each split gives the fraction p to one half ----------

// Returns τ(q) = −log₂(p^q + (1 − p)^q), the exponent of the sums Z_n(q) = 2^(−n τ(q)).
export function tau(q, p) { return -Math.log2(p ** q + (1 - p) ** q); }

// Returns t(q) = p^q / (p^q + (1 − p)^q): the fraction of turns to the half with the weight p
// at the points that the order q selects.
export function turnFraction(q, p) { return 1 / (1 + ((1 - p) / p) ** q); }

// Returns the exponent α (the local dimension) of a point whose path has the fraction t of turns to the half with the weight p.
export function alphaOfFraction(t, p) { return -(t * Math.log2(p) + (1 - t) * Math.log2(1 - p)); }

// Returns the entropy −(t log₂ t + (1 − t) log₂(1 − t)): the Hausdorff dimension of the set of
// numbers whose binary digits have the fraction t of zeros.
export function entropy(t) { return Math.max(0, -(xlog2x(t) + xlog2x(1 - t))); }

// Returns the exact point {q, tau, alpha, f, t} of the spectrum that the order q selects.
export function exactPoint(q, p) {
  const t = turnFraction(q, p);
  return {q, tau: tau(q, p), alpha: alphaOfFraction(t, p), f: entropy(t), t};
}

// Returns the generalised dimension D_q = τ(q) / (q − 1); at q = 1 its limit, the entropy of (p, 1 − p).
export function generalisedDimension(q, p) { return Math.abs(q - 1) < 1e-9 ? entropy(p) : tau(q, p) / (q - 1); }

// ---------- A cascade with a random multiplier, uniform between 1 − p and p ----------

// Returns the mean of W^q for W uniform on [a, b], and with `log` the mean of W^q ln W.
function uniformMoment(q, a, b, log = false) {
  if (b - a < 1e-12) return log ? a ** q * Math.log(a) : a ** q;
  const la = Math.log(a), lb = Math.log(b), s = q + 1;
  if (Math.abs(s) < 1e-7) return log ? (lb * lb - la * la) / (2 * (b - a)) : (lb - la) / (b - a);
  const A = a ** s, B = b ** s;
  return log ? ((B * lb - A * la) / s - (B - A) / (s * s)) / (b - a) : (B - A) / (s * (b - a));
}

// Returns the point {q, tau, alpha, f} of the Legendre transform of τ(q) = −log₂ E[W^q + (1 − W)^q],
// the exponent of the mean of Z_n(q), for the multiplier W uniform on [1 − p, p]. Here f can be negative.
export function multiplierPoint(q, p) {
  const m = uniformMoment(q, 1 - p, p), t = -1 - Math.log2(m), alpha = -uniformMoment(q, 1 - p, p, true) / (m * LN2);
  return {q, tau: t, alpha, f: q * alpha - t};
}

// Returns the two orders {minus, plus} at which the curve of multiplierPoint meets f = 0
// (−Infinity or Infinity where it stays above 0 up to |q| = limit).
export function criticalOrders(p, limit = 200) {
  const f = q => multiplierPoint(q, p).f;
  const root = sign => {
    if (!(f(sign * limit) < 0)) return sign * Infinity;
    let inside = 0, outside = sign * limit;
    for (let k = 0; k < 80; k++) { const mid = (inside + outside) / 2; if (f(mid) > 0) inside = mid; else outside = mid; }
    return (inside + outside) / 2;
  };
  return {minus: root(-1), plus: root(1)};
}

// ---------- The data: the masses of the 2^n dyadic intervals ----------

// Returns the masses of the 2^steps intervals after `steps` splits, from left to right, as a Float64Array.
//   kind 'fixed'       the left half always gets the fraction p
//   kind 'order'       a fair coin decides at each split which half gets the fraction p
//   kind 'multiplier'  the left half gets a fraction W, uniform between 1 − p and p; the right half gets 1 − W
// The random numbers are drawn split by split, coarse steps first. So the cascade with one more step
// refines the one before it, and a change of p reuses the same random numbers.
export function cascade(kind, p, steps, seed = 1) {
  const random = seededRandom(seed);
  let masses = Float64Array.of(1);
  for (let k = 0; k < steps; k++) {
    const next = new Float64Array(2 * masses.length);
    for (let i = 0; i < masses.length; i++) {
      const u = kind === 'fixed' ? 0 : random();
      const left = kind === 'fixed' ? p : kind === 'order' ? (u < .5 ? p : 1 - p) : 1 - p + (2 * p - 1) * u;
      next[2 * i] = masses[i] * left; next[2 * i + 1] = masses[i] * (1 - left);
    }
    masses = next;
  }
  return masses;
}

// Returns the masses of the intervals of twice the length: the sums of neighbouring pairs.
export function coarsen(masses) {
  const out = new Float64Array(masses.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = masses[2 * i] + masses[2 * i + 1];
  return out;
}

// Returns the list [level 0, level 1, …, level n] of mass arrays that one array of 2^n masses gives by coarsening.
export function levelsOf(masses) {
  const levels = [masses];
  while (levels[0].length > 1) levels.unshift(coarsen(levels[0]));
  return levels;
}

// Returns log₂ Z(q) = log₂ Σ μ(I)^q over the intervals of one level. Intervals without mass are left out.
export function logPartition(masses, q) {
  let top = -Infinity;
  for (const m of masses) if (m > 0) top = Math.max(top, q * Math.log(m));
  let sum = 0;
  for (const m of masses) if (m > 0) sum += Math.exp(q * Math.log(m) - top);
  return (top + Math.log(sum)) / LN2;
}

// Returns the slope of the least-squares line through the points (x[i], y[i]).
export function slope(x, y) {
  const n = x.length, mx = x.reduce((a, b) => a + b, 0) / n, my = y.reduce((a, b) => a + b, 0) / n;
  let num = 0, den = 0;
  for (let i = 0; i < n; i++) { num += (x[i] - mx) * (y[i] - my); den += (x[i] - mx) ** 2; }
  return num / den;
}

// Returns the measured τ(q): minus the slope of log₂ Z_k(q) against the step k, fitted over all the levels given.
export function measuredTau(levels, q) {
  const k = levels.map((_, i) => i);
  return -slope(k, levels.map(masses => logPartition(masses, q)));
}

// Returns {alpha, f} at the order q for any function τ: the Legendre transform α = τ′(q), f = qα − τ(q),
// with the derivative taken as a central difference of width 2h.
export function legendre(tauOf, q, h = .01) {
  const alpha = (tauOf(q + h) - tauOf(q - h)) / (2 * h);
  return {alpha, f: q * alpha - tauOf(q)};
}

// Returns the measured point {q, tau, alpha, f} of the spectrum at the order q, from the levels of one cascade.
export function measuredPoint(levels, q, h = .01) {
  const tauOf = s => measuredTau(levels, s);
  return {q, tau: tauOf(q), ...legendre(tauOf, q, h)};
}

// Returns the measured generalised dimension D_q of the data; at q = 1 the measured α(1), which is its limit.
export function measuredDimension(levels, q) {
  return Math.abs(q - 1) < 1e-9 ? measuredPoint(levels, 1).alpha : measuredTau(levels, q) / (q - 1);
}

// Returns the share μ(I)^q / Z(q) of each interval in the sum Z(q), as a Float64Array with sum 1.
export function shares(masses, q) {
  const out = new Float64Array(masses.length);
  let top = -Infinity, sum = 0;
  for (const m of masses) if (m > 0) top = Math.max(top, q * Math.log(m));
  for (let i = 0; i < masses.length; i++) if (masses[i] > 0) sum += out[i] = Math.exp(q * Math.log(masses[i]) - top);
  for (let i = 0; i < out.length; i++) out[i] /= sum;
  return out;
}

// Returns the exponent log μ(I) / log |I| of each interval at step n = log₂(number of intervals); NaN at step 0.
export function exponents(masses) {
  const n = Math.log2(masses.length);
  return Float64Array.from(masses, m => -Math.log2(m) / n);
}
