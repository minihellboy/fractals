// Rare large jumps: three generators of random numbers whose averages behave differently, the width of the mean of
// n samples, heavy tails, and Lévy flights in the plane. Pure functions, no DOM; every sample comes from a seed.
import {seededRandom, gaussian, logSlope} from './engine.mjs';

export {seededRandom, gaussian, logSlope};

// ——— Three laws and one line of code for each ———
// α is the index of stability: the mean of n samples has the same shape as one sample, scaled by n^(1/α − 1).
export const LAWS = ['gauss', 'cauchy', 'levy'];
export const ALPHA = {gauss: 2, cauchy: 1, levy: .5};
export const NAME = {gauss: 'Gaussian', cauchy: 'Cauchy', levy: 'Lévy'};
export const cauchy = random => Math.tan(Math.PI * (Math.min(1 - 1e-16, Math.max(1e-16, random())) - .5));
export const levy = random => { const g = gaussian(random); return 1 / (g * g || 1e-300); };
export const DRAW = {gauss: gaussian, cauchy, levy};
// The exponent of the width of the mean: 1/α − 1.
export const widthExponent = alpha => 1 / alpha - 1;

// n numbers of one law from one seed.
export function sample(law, n, seed = 1) {
  const random = seededRandom(seed), draw = DRAW[law], x = new Float64Array(n);
  for (let i = 0; i < n; i++) x[i] = draw(random);
  return x;
}

// ——— The error function and the Gaussian quantile ———
// erfc with a fractional error below 1.2e-7 (the Chebyshev fit of Numerical Recipes), and erf by its series near 0,
// where 1 − erfc would lose digits.
export function erfc(x) {
  const z = Math.abs(x), t = 1 / (1 + z / 2);
  const r = t * Math.exp(-z * z - 1.26551223 + t * (1.00002368 + t * (.37409196 + t * (.09678418 + t * (-.18628806 + t * (.27886807 + t * (-1.13520398 + t * (1.48851587 + t * (-.82215223 + t * .17087277)))))))));
  return x >= 0 ? r : 2 - r;
}
export function erf(x) {
  if (Math.abs(x) > .5) return 1 - erfc(x);
  let term = x, s = x;
  for (let k = 1; k < 30; k++) { term *= -x * x / k; s += term / (2 * k + 1); }
  return 2 / Math.sqrt(Math.PI) * s;
}
// Φ⁻¹(p), the point below which a standard Gaussian number falls with probability p, by bisection.
export function normalQuantile(p) {
  let lo = -40, hi = 40;
  for (let k = 0; k < 200; k++) { const m = (lo + hi) / 2; if (erfc(-m / Math.SQRT2) / 2 < p) lo = m; else hi = m; }
  return (lo + hi) / 2;
}

// ——— The width of the mean of n samples ———
// The quartiles of one sample: Gaussian ±Φ⁻¹(3/4); Cauchy ±1; Lévy 1/Z²: P(X ≤ x) = P(|Z| ≥ 1/√x), so the
// p-quantile is 1/Φ⁻¹(1 − p/2)².
export function quartiles(law) {
  if (law === 'gauss') { const z = normalQuantile(.75); return [-z, z]; }
  if (law === 'cauchy') return [-1, 1];
  return [1 / normalQuantile(.875) ** 2, 1 / normalQuantile(.625) ** 2];
}
// The mean of n samples has the law of one sample times n^(1/α − 1), so its quartiles scale the same way.
export const meanQuartiles = (law, n) => quartiles(law).map(q => q * n ** widthExponent(ALPHA[law]));
export const theoryIQR = (law, n) => { const [a, b] = meanQuartiles(law, n); return b - a; };
export const median = law => law === 'levy' ? 1 / normalQuantile(.75) ** 2 : 0;

// The p-quantile of a sorted list, by linear interpolation between ranks.
export function quantile(sorted, p) {
  const h = (sorted.length - 1) * p, i = Math.floor(h);
  return i + 1 < sorted.length ? sorted[i] + (h - i) * (sorted[i + 1] - sorted[i]) : sorted[i];
}
export const iqr = values => { const s = Float64Array.from(values).sort(); return quantile(s, .75) - quantile(s, .25); };

// The study of the width: for each n, `trials` means of n samples, and the interquartile range of those means.
// The work is cut into units of one mean, so that a figure can spread it over frames; after each unit the
// generator yields the rows that are finished so far.
export const SIZES = [1, 3, 10, 30, 100, 300, 1000, 3000, 10000];
export const TRIALS = 400;
export function* widthStudy(law, seed = 1, {sizes = SIZES, trials = TRIALS} = {}) {
  const random = seededRandom(seed * 7919 + LAWS.indexOf(law)), draw = DRAW[law], rows = [];
  for (const n of sizes) {
    const means = new Float64Array(trials);
    for (let t = 0; t < trials; t++) {
      let s = 0; for (let i = 0; i < n; i++) s += draw(random);
      means[t] = s / n;
      if (t < trials - 1 && (t & 7) === 7) yield rows;
    }
    rows.push({n, iqr: iqr(means), means});
    if (n !== sizes.at(-1)) yield rows;
  }
  return rows;
}
export function runWidthStudy(law, seed = 1, options) {
  const it = widthStudy(law, seed, options); let step;
  do step = it.next(); while (!step.done);
  return step.value;
}
// The fitted exponent of the width: the slope of ln IQR against ln n.
export const widthSlope = rows => logSlope(rows.map(r => r.n), rows.map(r => r.iqr));

// ——— Running means ———
// A program that keeps a sum and a count. After each sample it may record the mean at a checkpoint: every n up to
// 100, then 100 checkpoints per decade (n on a log scale). step(k) draws k more samples.
export const LAST = 1e6;
export function runner(law, seed = 1, last = LAST) {
  const random = seededRandom(seed * 104729 + LAWS.indexOf(law) * 15485863), draw = DRAW[law];
  const ns = [], means = [];
  let n = 0, sum = 0, next = 1;
  return {
    law, ns, means,
    get n() { return n; }, get done() { return n >= last; },
    step(k) {
      const stop = Math.min(last, n + k);
      while (n < stop) {
        sum += draw(random); n++;
        if (n === next) {
          ns.push(n); means.push(sum / n);
          // the next checkpoint; every power of 10 is one
          const decade = 10 ** Math.ceil(Math.log10(n + 1));
          next = n < 100 ? n + 1 : Math.min(decade, Math.max(n + 1, Math.round(10 ** (Math.log10(n) + .01))));
        }
      }
      if (n === last && ns.at(-1) !== n) { ns.push(n); means.push(sum / n); }
      return this;
    },
    // the mean after m samples (m must be a checkpoint or the current count)
    at(m) { let i = ns.length - 1; while (i > 0 && ns[i] > m) i--; return {n: ns[i], mean: means[i]}; }
  };
}
export const runningMeans = (law, seed = 1, last = LAST) => runner(law, seed, last).step(last);
// The largest change of the running mean between neighbouring checkpoints with n ≥ from: a jump.
export function largestJump({ns, means}, from = 1) {
  let best = {n: 0, size: 0};
  for (let i = 1; i < ns.length; i++) if (ns[i - 1] >= from) { const d = Math.abs(means[i] - means[i - 1]); if (d > best.size) best = {n: ns[i], size: d}; }
  return best;
}

// ——— Heavy tails ———
// P(|X| > r) for the Gaussian and the Cauchy law, and P(X > r) for the Lévy law (which is positive).
export const TAIL = {
  gauss: r => erfc(r / Math.SQRT2),
  cauchy: r => 2 / Math.PI * Math.atan(1 / r),
  levy: r => erf(1 / Math.sqrt(2 * r)),
};
// The size of each number of a sample, sorted: |x| for the symmetric laws, x for the Lévy law.
export function sizes(law, n, seed = 1) {
  const x = sample(law, n, seed * 31 + LAWS.indexOf(law));
  for (let i = 0; i < n; i++) x[i] = Math.abs(x[i]);
  return x.sort();
}
// The fraction of a sorted sample above r.
export function above(sorted, r) {
  let lo = 0, hi = sorted.length;
  while (lo < hi) { const m = (lo + hi) >> 1; if (sorted[m] <= r) lo = m + 1; else hi = m; }
  return (sorted.length - lo) / sorted.length;
}
// The slope of the measured tail on log–log axes between r = a and r = b, from `points` values of r spaced evenly
// on the log scale.
export function tailSlope(sorted, a = 10, b = 1000, points = 21) {
  const rs = Array.from({length: points}, (_, k) => a * (b / a) ** (k / (points - 1)));
  return logSlope(rs, rs.map(r => above(sorted, r)));
}
export const TAIL_N = 100000;

// ——— Lévy flights ———
// Each step has a direction θ = 2πu and a length L = (1 − v)^(−1/α), so P(L > r) = r^(−α) for r ≥ 1. The numbers
// u and v come from the seed in a fixed order, so one seed gives the same directions for every α: only the
// lengths change with α.
export function flight(steps, alpha, seed = 1) {
  const random = seededRandom(seed), xs = new Float64Array(steps + 1), ys = new Float64Array(steps + 1), lengths = new Float64Array(steps);
  let total = 0, longest = 0, at = 0;
  for (let i = 0; i < steps; i++) {
    const theta = 2 * Math.PI * random(), L = (1 - random()) ** (-1 / alpha);
    lengths[i] = L; total += L;
    if (L > longest) { longest = L; at = i; }
    xs[i + 1] = xs[i] + L * Math.cos(theta); ys[i + 1] = ys[i] + L * Math.sin(theta);
  }
  return {xs, ys, lengths, total, longest, at, share: longest / total};
}
// The mean share of the longest step over `seeds` paths (seeds 1, 2, …): for α < 1 it stays large as the path
// grows, for α > 1 it falls toward 0.
export function meanShare(steps, alpha, seeds = 200) {
  let s = 0; for (let k = 1; k <= seeds; k++) s += flight(steps, alpha, k).share;
  return s / seeds;
}

// The window of a zoom: split the square window (cx, cy, half) into cells × cells squares, and return the square
// that holds the most points of the path, as the next window.
export function densest(xs, ys, {cx, cy, half}, cells = 5) {
  const counts = new Int32Array(cells * cells), w = 2 * half / cells;
  for (let i = 0; i < xs.length; i++) {
    const a = Math.floor((xs[i] - cx + half) / w), b = Math.floor((ys[i] - cy + half) / w);
    if (a >= 0 && a < cells && b >= 0 && b < cells) counts[b * cells + a]++;
  }
  let best = 0; for (let k = 1; k < counts.length; k++) if (counts[k] > counts[best]) best = k;
  const a = best % cells, b = Math.floor(best / cells);
  return {cx: cx - half + (a + .5) * w, cy: cy - half + (b + .5) * w, half: half / cells, count: counts[best]};
}
// The square window around the whole path.
export function bounds(xs, ys) {
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (let i = 0; i < xs.length; i++) { x0 = Math.min(x0, xs[i]); x1 = Math.max(x1, xs[i]); y0 = Math.min(y0, ys[i]); y1 = Math.max(y1, ys[i]); }
  return {cx: (x0 + x1) / 2, cy: (y0 + y1) / 2, half: Math.max(x1 - x0, y1 - y0) / 2 * 1.04 || 1};
}
// Three nested windows: the whole path, then twice the densest cell.
export function zooms(xs, ys, cells = 5) {
  const w0 = bounds(xs, ys), w1 = densest(xs, ys, w0, cells), w2 = densest(xs, ys, w1, cells);
  return [w0, w1, w2];
}

// ——— A test of fit ———
// The Kolmogorov–Smirnov distance between a sample and a distribution function F: the largest gap between the
// empirical distribution function and F.
export function ksDistance(values, F) {
  const s = Float64Array.from(values).sort(), n = s.length; let d = 0;
  for (let i = 0; i < n; i++) { const f = F(s[i]); d = Math.max(d, (i + 1) / n - f, f - i / n); }
  return d;
}
export const cauchyCdf = x => .5 + Math.atan(x) / Math.PI;

// `trials` means of n Cauchy numbers from one seed: by stability they are again Cauchy numbers with scale 1.
export function cauchyMeans(trials = 2000, n = 1000, seed = 5) {
  const random = seededRandom(seed), out = new Float64Array(trials);
  for (let t = 0; t < trials; t++) { let s = 0; for (let i = 0; i < n; i++) s += cauchy(random); out[t] = s / n; }
  return out;
}
