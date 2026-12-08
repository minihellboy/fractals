// Put a power law on trial: three curves and their slopes, and a sample from a power-law distribution with three
// estimates of its exponent. Pure functions, no DOM; the sample is made with a seeded generator.
import {seededRandom} from '../engine.mjs';

// The three curves. Each has y(1) = 1.
//   power        y = x^a                                  a = −1.5
//   exponential  y = e^{−(x − 1)/ℓ}                      ℓ = 20
//   broken       y = x^{a₁} up to the break x₀, then x₀^{a₁} (x/x₀)^{a₂}   a₁ = −0.5, a₂ = −2, x₀ = 20
export const CURVES = {
  power: {a: -1.5},
  exponential: {length: 20},
  broken: {a1: -.5, a2: -2, x0: 20},
};

// ln y. It is computed in logarithms, so that an exponential far out does not underflow.
export function lnValue(kind, x) {
  if (kind === 'power') return CURVES.power.a * Math.log(x);
  if (kind === 'exponential') return -(x - 1) / CURVES.exponential.length;
  const {a1, a2, x0} = CURVES.broken;
  return x <= x0 ? a1 * Math.log(x) : a1 * Math.log(x0) + a2 * Math.log(x / x0);
}
export const value = (kind, x) => Math.exp(lnValue(kind, x));

// The local slope on log–log axes, d ln y / d ln x. For the broken power law, at the break itself, the slope on the left.
export function logLogSlope(kind, x) {
  if (kind === 'power') return CURVES.power.a;
  if (kind === 'exponential') return -x / CURVES.exponential.length;
  const {a1, a2, x0} = CURVES.broken;
  return x <= x0 ? a1 : a2;
}
// The local slope on semilog axes, d ln y / dx = (d ln y / d ln x) / x.
export const semilogSlope = (kind, x) => logLogSlope(kind, x) / x;

// The slopes of the chord from (xa, ya) to (xb, yb) on log–log and on semilog axes; null if the two points coincide.
export function chord(lnYa, lnYb, xa, xb) {
  if (!(Number.isFinite(lnYa) && Number.isFinite(lnYb)) || Math.abs(xb - xa) < 1e-12 * Math.max(xa, xb)) return null;
  return {logLog: (lnYb - lnYa) / (Math.log(xb) - Math.log(xa)), semilog: (lnYb - lnYa) / (xb - xa)};
}
export const curveChord = (kind, xa, xb) => chord(lnValue(kind, xa), lnValue(kind, xb), xa, xb);

// ——— A sample from a power-law distribution ———
// The density p(x) = (α − 1)/x_min · (x/x_min)^{−α} for x ≥ x_min. Its complementary distribution is
// P(x) = Pr(X ≥ x) = (x/x_min)^{−(α − 1)}. If r is uniform on [0, 1), then x_min (1 − r)^{−1/(α − 1)} has this density.
export const density = (alpha, x, xmin = 1) => (alpha - 1) / xmin * (x / xmin) ** -alpha;
export const survival = (alpha, x, xmin = 1) => (x / xmin) ** (1 - alpha);
export const inverse = (alpha, r, xmin = 1) => xmin * (1 - r) ** (-1 / (alpha - 1));

// n values, sorted in increasing order. The same seed draws the same values first, so a larger n adds values to a
// smaller sample.
export function paretoSample(n, alpha, seed = 1, xmin = 1) {
  const random = seededRandom(seed), xs = new Float64Array(n);
  for (let i = 0; i < n; i++) xs[i] = inverse(alpha, random(), xmin);
  return xs.sort();
}

// The maximum-likelihood estimate α̂ = 1 + n / Σ ln(x_i/x_min), and its standard error (α̂ − 1)/√n.
export function mle(xs, xmin = 1) {
  let s = 0;
  for (const x of xs) s += Math.log(x / xmin);
  const alpha = 1 + xs.length / s;
  return {alpha, sigma: (alpha - 1) / Math.sqrt(xs.length)};
}
// For a known x_min, (α̂ − 1)/n has an inverse gamma distribution (Clauset, Shalizi and Newman, appendix B).
// So α̂ has the mean (nα − 1)/(n − 1) and the standard deviation n(α − 1)/((n − 1)√(n − 2)).
export const mleMean = (n, alpha) => (n * alpha - 1) / (n - 1);
export const mleSpread = (n, alpha) => n * (alpha - 1) / ((n - 1) * Math.sqrt(n - 2));

// Least-squares line y = slope·x + intercept through the points [x, y].
export function leastSquares(points) {
  const n = points.length; if (n < 2) return null;
  let mx = 0, my = 0; for (const [x, y] of points) { mx += x; my += y; } mx /= n; my /= n;
  let num = 0, den = 0; for (const [x, y] of points) { num += (x - mx) * (y - my); den += (x - mx) ** 2; }
  if (!den) return null;
  const slope = num / den; return {slope, intercept: my - slope * mx};
}

// A histogram with logarithmic bins: `perDecade` bins in each factor of 10, from x_min up to the largest value.
// Each bin {lo, hi, mid, count, density}: mid is the geometric centre, density = count / (n · width).
export const PER_DECADE = 5;
export function logHistogram(xs, xmin = 1, perDecade = PER_DECADE) {
  const n = xs.length, ratio = 10 ** (1 / perDecade), top = xs[n - 1], bins = [];
  for (let lo = xmin, k = 0; lo <= top; k++, lo = xmin * ratio ** k) bins.push({lo, hi: xmin * ratio ** (k + 1), count: 0});
  for (const x of xs) bins[Math.min(bins.length - 1, Math.floor(Math.log(x / xmin) / Math.log(ratio) + 1e-12))].count++;
  return bins.map(b => ({...b, mid: Math.sqrt(b.lo * b.hi), density: b.count / (n * (b.hi - b.lo))}));
}
// The usual practice: a straight line through ln(density) against ln x over the bins that are not empty.
// The slope estimates −α.
export function histogramFit(xs, xmin = 1, perDecade = PER_DECADE) {
  const bins = logHistogram(xs, xmin, perDecade);
  const fit = leastSquares(bins.filter(b => b.count).map(b => [Math.log(b.mid), Math.log(b.density)]));
  return {bins, fit, alpha: fit ? -fit.slope : NaN};
}
// The complementary distribution of the sample: the value of rank i (from the largest, i = 1) has P = i/n.
// A straight line through ln P against ln x over all n points; its slope estimates −(α − 1).
// r2 is the fraction of the variance of ln P that the line accounts for.
export function complementaryFit(xs) {
  const n = xs.length, pts = new Array(n);
  for (let j = 0; j < n; j++) pts[j] = [Math.log(xs[j]), Math.log((n - j) / n)];
  const fit = leastSquares(pts);
  return {fit, alpha: fit ? 1 - fit.slope : NaN, r2: fit ? rSquared(pts, fit) : NaN};
}
// The fraction of the variance of y that the line y = slope·x + intercept accounts for: 1 − Σ residual² / Σ (y − ȳ)².
export function rSquared(points, {slope, intercept}) {
  let my = 0; for (const [, y] of points) my += y; my /= points.length;
  let total = 0, rest = 0;
  for (const [x, y] of points) { total += (y - my) ** 2; rest += (y - slope * x - intercept) ** 2; }
  return total ? 1 - rest / total : NaN;
}
// The fraction of the sample that is ≥ x (xs sorted in increasing order).
export function empiricalSurvival(xs, x) {
  let lo = 0, hi = xs.length;
  while (lo < hi) { const mid = (lo + hi) >> 1; if (xs[mid] < x) lo = mid + 1; else hi = mid; }
  return (xs.length - lo) / xs.length;
}
// The density of the histogram bin that contains x, or 0 outside the bins.
export function histogramAt(bins, x) {
  const b = bins.find(b => x >= b.lo && x < b.hi) || (bins.length && x === bins.at(-1).hi ? bins.at(-1) : null);
  return b ? b.density : 0;
}

// How many decades a sample covers. The largest of n values has Pr(max < x) = (1 − (x/x_min)^{−(α − 1)})^n.
// Its median m solves (m/x_min)^{−(α − 1)} = 1 − 2^{−1/n}; so log₁₀(m/x_min) = −log₁₀(1 − 2^{−1/n}) / (α − 1),
// which is close to log₁₀(n / ln 2) / (α − 1).
export const medianDecades = (n, alpha) => -Math.log10(-Math.expm1(-Math.LN2 / n)) / (alpha - 1);
// The sample size whose largest value has the median 10^D x_min: n = ln 2 / (−ln(1 − 10^{−D(α − 1)})).
export const samplesForDecades = (D, alpha) => Math.LN2 / -Math.log1p(-(10 ** (-D * (alpha - 1))));
export const decadesOf = (xs, xmin = 1) => Math.log10(xs[xs.length - 1] / xmin);

// ——— Many samples ———
// For each sample size, `runs` samples with the seeds 1001, 1002, …; the mean and the standard deviation of the
// three estimates. The work is cut into units, one sample each, so that a figure can spread it over frames. After
// each unit the generator yields the summaries of the sizes that are finished so far.
export const SIZES = [50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000];
export const RUNS = 24;
export function* study(alpha, {sizes = SIZES, runs = RUNS} = {}) {
  const done = [];
  for (const n of sizes) {
    const est = {mle: [], histogram: [], complementary: []};
    for (let k = 0; k < runs; k++) {
      const xs = paretoSample(n, alpha, 1001 + k);
      est.mle.push(mle(xs).alpha); est.histogram.push(histogramFit(xs).alpha); est.complementary.push(complementaryFit(xs).alpha);
      if (k < runs - 1) yield done;
    }
    done.push({n, mle: summary(est.mle), histogram: summary(est.histogram), complementary: summary(est.complementary)});
    if (n !== sizes.at(-1)) yield done;
  }
  return done;
}
export function summary(values) {
  const n = values.length, mean = values.reduce((a, b) => a + b, 0) / n;
  return {mean, sd: Math.sqrt(values.reduce((a, b) => a + (b - mean) ** 2, 0) / Math.max(1, n - 1))};
}
// Run a study to its end (for tests and for Node).
export function runStudy(alpha, options) {
  const it = study(alpha, options); let step;
  do step = it.next(); while (!step.done);
  return step.value;
}

// ——— A sample that is not a power law ———
// The log-normal distribution: ln X is Gaussian with mean μ and standard deviation σ. Only the values x ≥ x_min are
// kept, as a power law is fitted above x_min. With μ = −8 and σ = 2.5 the part above x_min = 1 is the far tail of
// the Gaussian, and its complementary distribution looks almost straight on log–log axes.
export const LOGNORMAL = {mu: -8, sigma: 2.5};
// n values of X conditioned on X ≥ x_min, sorted. With z = (ln X − μ)/σ the condition is z ≥ a = (ln x_min − μ)/σ.
// z is drawn by rejection: propose z = a + E/a with E exponential of mean 1, and accept it with the probability
// e^{−(z − a)²/2}. The accepted z have the density e^{−z²/2} restricted to z ≥ a, up to a constant (needs a > 0).
// The same seed draws the same values first, so a larger n adds values to a smaller sample.
export function logNormalTail(n, {mu = LOGNORMAL.mu, sigma = LOGNORMAL.sigma, seed = 7, xmin = 1} = {}) {
  const random = seededRandom(seed), a = (Math.log(xmin) - mu) / sigma, xs = new Float64Array(n);
  if (!(a > 0)) throw new RangeError('logNormalTail needs x_min above the median e^μ');
  for (let i = 0; i < n;) {
    const z = a - Math.log(1 - random()) / a;
    if (random() <= Math.exp(-((z - a) ** 2) / 2)) xs[i++] = Math.exp(mu + sigma * z);
  }
  return xs.sort();
}
