import test from 'node:test';
import assert from 'node:assert/strict';
import {CURVES, lnValue, value, logLogSlope, semilogSlope, chord, curveChord, density, survival, inverse, paretoSample, mle,
  mleMean, mleSpread, leastSquares, logHistogram, histogramFit, complementaryFit, empiricalSurvival, histogramAt,
  medianDecades, samplesForDecades, decadesOf, study, runStudy, summary, SIZES, RUNS, PER_DECADE, rSquared, LOGNORMAL, logNormalTail} from '../memory-lab/scaling/engine-trial.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);
const KINDS = ['power', 'exponential', 'broken'];

test('the three curves: y(1) = 1, the formulas, and the broken power law is continuous at its break', () => {
  for (const kind of KINDS) near(value(kind, 1), 1, 1e-15, kind);
  for (const x of grid(1, 1e4, 50)) {
    near(value('power', x), x ** -1.5, 1e-15 * Math.max(1, x ** -1.5));
    near(lnValue('exponential', x), -(x - 1) / 20, 1e-12);
  }
  const {a1, a2, x0} = CURVES.broken;
  near(lnValue('broken', x0), a1 * Math.log(x0), 1e-15); near(lnValue('broken', x0 * (1 + 1e-12)), lnValue('broken', x0), 1e-10);
  near(value('broken', 100), 20 ** -.5 * 5 ** -2, 1e-15);
  // far out the exponential is computed in logarithms: e^{−(10⁴ − 1)/20} underflows nothing
  near(lnValue('exponential', 1e4), -9999 / 20, 1e-9);
});

test('the local slopes agree with derivatives by central differences', () => {
  const h = 1e-6;
  for (const kind of KINDS) for (const x of [1.5, 2, 3.7, 10, 19, 21, 55, 300, 4000]) {
    const t = Math.log(x), dLogLog = (lnValue(kind, Math.exp(t + h)) - lnValue(kind, Math.exp(t - h))) / (2 * h);
    near(logLogSlope(kind, x), dLogLog, 1e-6 * Math.max(1, Math.abs(dLogLog)), `${kind} log–log at ${x}`);
    const dSemi = (lnValue(kind, x + h * x) - lnValue(kind, x - h * x)) / (2 * h * x);
    near(semilogSlope(kind, x), dSemi, 1e-6 * Math.max(1, Math.abs(dSemi)), `${kind} semilog at ${x}`);
  }
  // the local slope of the exponential is −x/ℓ: −0.05 at x = 1 and −500 at x = 10,000
  near(logLogSlope('exponential', 1), -.05, 1e-15); near(logLogSlope('exponential', 1e4), -500, 1e-12);
  assert.equal(logLogSlope('broken', 20), -.5); assert.equal(logLogSlope('broken', 20.0001), -2);
});

test('a chord on log–log axes has the slope a for a power law, and a chord on semilog axes the slope −1/ℓ for an exponential', () => {
  const random = seededRandom(5);
  for (let k = 0; k < 200; k++) {
    const xa = 1 + 1e4 * random(), xb = 1 + 1e4 * random();
    near(curveChord('power', xa, xb).logLog, -1.5, 1e-9); near(curveChord('exponential', xa, xb).semilog, -1 / 20, 1e-9);
  }
  assert.equal(curveChord('power', 3, 3), null); assert.equal(chord(-Infinity, 0, 1, 2), null);
});

test('across the break the chord is the average of the two exponents, weighted by ln(20/x_A) and ln(x_B/20)', () => {
  for (const [xa, xb] of [[10 ** .5, 10 ** 1.5], [2, 50], [1.1, 9000], [19, 21]]) {
    const expected = (-.5 * Math.log(20 / xa) - 2 * Math.log(xb / 20)) / Math.log(xb / xa);
    near(curveChord('broken', xa, xb).logLog, expected, 1e-12, `${xa}, ${xb}`);
  }
  // the figure's first probes, at 10^0.5 and 10^1.5, give −0.798
  near(curveChord('broken', 10 ** .5, 10 ** 1.5).logLog, -.798, 5e-4);
});

test('the density integrates to 1, and P(x) = (x/x_min)^−(α−1) is its integral from x to infinity', () => {
  for (const alpha of [1.5, 2.5, 3.5]) for (const xmin of [1, 3]) {
    near(survival(alpha, xmin, xmin), 1, 1e-15);
    // ∫ from x to 1e8 by the midpoint rule on a log grid, plus the exact tail beyond 1e8
    for (const x of [xmin, 2 * xmin, 50 * xmin]) {
      const N = 40000, a = Math.log(x), b = Math.log(1e8); let s = 0;
      for (let i = 0; i < N; i++) { const t = a + (b - a) * (i + .5) / N, u = Math.exp(t); s += density(alpha, u, xmin) * u * (b - a) / N; }
      near(s + survival(alpha, 1e8, xmin), survival(alpha, x, xmin), 1e-6, `α = ${alpha}, x = ${x}`);
    }
  }
});

test('the transformation method: P(x_min (1 − r)^{−1/(α−1)}) = 1 − r', () => {
  for (const alpha of [1.5, 2.5, 3.5]) for (const r of grid(0, .999, 37)) near(survival(alpha, inverse(alpha, r)), 1 - r, 1e-12);
  const xs = paretoSample(5000, 2.5, 7);
  for (let i = 1; i < xs.length; i++) assert.ok(xs[i] >= xs[i - 1]);
  assert.ok(xs[0] >= 1);
  // the same seed draws the same values first: the sample of 100 is part of the sample of 1,000
  const small = paretoSample(100, 2.5, 3), large = new Set(paretoSample(1000, 2.5, 3));
  for (const x of small) assert.ok(large.has(x));
});

test('a sample of 100,000 values follows P(x): the Kolmogorov–Smirnov distance is below 1.63/√n (a test, not a proof)', () => {
  for (const alpha of [1.5, 2.5, 3.5]) {
    const xs = paretoSample(100000, alpha, 11), n = xs.length; let D = 0;
    for (let j = 0; j < n; j++) D = Math.max(D, Math.abs((n - j) / n - survival(alpha, xs[j])), Math.abs((n - j - 1) / n - survival(alpha, xs[j])));
    assert.ok(D < 1.63 / Math.sqrt(n), `α = ${alpha}: D = ${D}`);
    near(empiricalSurvival(xs, 1), 1, 0); assert.equal(empiricalSurvival(xs, xs[n - 1]), 1 / n); assert.equal(empiricalSurvival(xs, xs[n - 1] * 1.01), 0);
  }
});

test('the maximum-likelihood estimate is the maximum of the log-likelihood', () => {
  const xs = paretoSample(2000, 2.2, 4), n = xs.length, S = xs.reduce((a, x) => a + Math.log(x), 0);
  const L = a => n * Math.log(a - 1) - a * S, {alpha, sigma} = mle(xs);
  near(alpha, 1 + n / S, 1e-12); near(sigma, (alpha - 1) / Math.sqrt(n), 1e-15);
  for (const d of [1e-3, 1e-2, .1]) { assert.ok(L(alpha) > L(alpha + d)); assert.ok(L(alpha) > L(alpha - d)); }
  // the derivative n/(α − 1) − S is zero there
  near(n / (alpha - 1) - S, 0, 1e-8);
});

test('the mean and the spread of α̂ match (nα − 1)/(n − 1) and n(α − 1)/((n − 1)√(n − 2)) over 4,000 samples (a test, not a proof)', () => {
  for (const [n, alpha] of [[20, 2.5], [50, 3], [200, 1.8]]) {
    const est = Array.from({length: 4000}, (_, k) => mle(paretoSample(n, alpha, 50000 + k)).alpha), {mean, sd} = summary(est);
    const m = mleMean(n, alpha), s = mleSpread(n, alpha);
    near(mean, m, 4 * s / Math.sqrt(4000), `mean for n = ${n}, α = ${alpha}`); near(sd, s, .06 * s, `spread for n = ${n}, α = ${alpha}`);
  }
  near(mleMean(1000, 2.5), (2500 - 1) / 999, 1e-15);
});

test('least squares finds an exact line, and a line through exact quantiles has the slope −(α − 1)', () => {
  const fit = leastSquares(grid(0, 5, 20).map(x => [x, 3 - 2 * x]));
  near(fit.slope, -2, 1e-12); near(fit.intercept, 3, 1e-12); assert.equal(leastSquares([[1, 2]]), null); assert.equal(leastSquares([[1, 2], [1, 3]]), null);
  for (const alpha of [1.5, 2.5, 3.5]) {
    const n = 500, xs = Float64Array.from({length: n}, (_, j) => ((n - j) / n) ** (-1 / (alpha - 1)));
    near(complementaryFit(xs).alpha, alpha, 1e-9, `α = ${alpha}`);
  }
});

test('the logarithmic histogram: bins of the ratio 10^{1/5}, counts that add up to n, and densities that integrate to 1', () => {
  const xs = paretoSample(3000, 2.5, 9), bins = logHistogram(xs);
  assert.equal(PER_DECADE, 5);
  assert.equal(bins.reduce((a, b) => a + b.count, 0), xs.length);
  near(bins.reduce((a, b) => a + b.density * (b.hi - b.lo), 0), 1, 1e-12);
  for (const [k, b] of bins.entries()) { near(b.lo, 10 ** (k / 5), 1e-9 * b.lo); near(b.hi / b.lo, 10 ** .2, 1e-12); near(b.mid, Math.sqrt(b.lo * b.hi), 1e-12 * b.mid); }
  assert.ok(bins.at(-1).lo <= xs.at(-1) && xs.at(-1) < bins.at(-1).hi);
  assert.equal(histogramAt(bins, .5), 0); assert.equal(histogramAt(bins, 1), bins[0].density); assert.equal(histogramAt(bins, bins[3].lo * 1.01), bins[3].density);
  // the expected density in a bin is the mean of p over the bin; with many values the histogram comes close to it
  const big = paretoSample(400000, 2.5, 2), hb = logHistogram(big);
  // (tolerance: four standard deviations of a count with the expected value e)
  for (const b of hb.slice(0, 10)) {
    const p = survival(2.5, b.lo) - survival(2.5, b.hi), e = big.length * p;
    near(b.density, p / (b.hi - b.lo), 4 / Math.sqrt(e) * p / (b.hi - b.lo), `bin from ${b.lo}`);
  }
});

test('the median number of decades: Pr(M < m) = ½ exactly, and the formula is inverted by samplesForDecades', () => {
  for (const alpha of [1.5, 2.5, 3.5]) for (const n of [50, 1000, 100000]) {
    const D = medianDecades(n, alpha);
    near((1 - survival(alpha, 10 ** D)) ** n, .5, 1e-9, `α = ${alpha}, n = ${n}`);
    near(samplesForDecades(D, alpha), n, 1e-6 * n);
    near(D, Math.log10(n / Math.LN2) / (alpha - 1), .5 / n + 1e-9, 'close to log₁₀(n / ln 2)/(α − 1)');
  }
  // the numbers on the page, for α = 2.5
  near(medianDecades(1000, 2.5), 2.1, .01); near(samplesForDecades(3, 2.5), 22000, 200); near(samplesForDecades(4, 2.5), 690000, 4000);
  near(10 ** 1.5, 32, .5);
  // about 22 values lie above m/10, for every large n
  for (const n of [1000, 1e5, 1e7]) { const m = 10 ** medianDecades(n, 2.5); near(n * survival(2.5, m / 10), 10 ** 1.5 * Math.LN2, .02, `n = ${n}`); }
  near(10 ** 1.5 * Math.LN2, 22, .5);
});

test('in 2,000 samples the largest value lies below the median m about half of the time (a test, not a proof)', () => {
  const n = 300, alpha = 2.5, m = 10 ** medianDecades(n, alpha);
  let below = 0; for (let k = 0; k < 2000; k++) if (paretoSample(n, alpha, 9000 + k).at(-1) < m) below++;
  near(below / 2000, .5, .04);
  assert.equal(decadesOf(Float64Array.of(1, 2, 1000)), 3);
});

test('the study yields after every sample and returns one row for each size', () => {
  const it = study(2.5, {sizes: [50, 100], runs: 3}); let steps = 0, last;
  for (let s = it.next(); ; s = it.next()) { steps++; if (s.done) { last = s.value; break; } }
  assert.equal(steps, 6); assert.deepEqual(last.map(r => r.n), [50, 100]);
  assert.deepEqual(SIZES, [50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000]); assert.equal(RUNS, 24);
  // the rows are the same as for each size alone: the seeds do not depend on the order
  const alone = runStudy(2.5, {sizes: [100], runs: 3})[0];
  assert.deepEqual(last[1], alone);
});

test('the figure as on the page: the line through the histogram stays below α at every size and every α of the slider; maximum likelihood and the complementary line come close for n ≥ 500', () => {
  // This checks the figure's own setting (24 samples of each size, seeds 1001 to 1024). It is a test of these numbers, not a theorem.
  for (let k = 15; k <= 35; k++) {
    const alpha = k / 10, rows = runStudy(alpha);
    for (const r of rows) {
      assert.ok(r.histogram.mean < alpha - .02, `α = ${alpha}, n = ${r.n}: histogram ${r.histogram.mean}`);
      if (r.n >= 500) {
        near(r.mle.mean, alpha, .03, `α = ${alpha}, n = ${r.n}: maximum likelihood`);
        near(r.complementary.mean, alpha, .05, `α = ${alpha}, n = ${r.n}: complementary distribution`);
      }
    }
  }
});

test('the first sample of the figure: n = 1,000, α = 2.5, seed 1', () => {
  const xs = paretoSample(1000, 2.5, 1), m = mle(xs), h = histogramFit(xs), c = complementaryFit(xs);
  near(m.alpha, 2.525, 5e-4); near(m.sigma, .048, 5e-4); near(h.alpha, 2.278, 5e-4); near(c.alpha, 2.452, 5e-4);
  near(decadesOf(xs), 2.56, 5e-3);
});

test('r²: 1 for points on a line, the textbook value for a small example, and part of the fit to the complementary distribution', () => {
  near(rSquared(grid(0, 5, 20).map(x => [x, 3 - 2 * x]), {slope: -2, intercept: 3}), 1, 1e-15);
  // y = 1, 2, 2, 4 at x = 1, 2, 3, 4: the line 0.9x; residuals 0.1, 0.2, −0.7, 0.4; Σ (y − ȳ)² = 4.75; r² = 1 − 0.70/4.75
  const pts = [[1, 1], [2, 2], [3, 2], [4, 4]], fit = leastSquares(pts);
  near(fit.slope, .9, 1e-12); near(fit.intercept, 0, 1e-12); near(rSquared(pts, fit), 1 - .7 / 4.75, 1e-12);
  const xs = paretoSample(1000, 2.5, 1), c = complementaryFit(xs);
  const all = Array.from(xs, (x, j) => [Math.log(x), Math.log((xs.length - j) / xs.length)]);
  near(c.r2, rSquared(all, c.fit), 1e-15); assert.ok(c.r2 > .99 && c.r2 < 1);
});

// Pr(Z ≥ w) for a standard Gaussian Z, by Simpson's rule on [w, w + 14] (the rest is below 1e-40 of the total here).
function gaussTail(w) {
  const N = 4000, h = 14 / N, phi = t => Math.exp(-t * t / 2) / Math.sqrt(2 * Math.PI);
  let s = phi(w) + phi(w + 14);
  for (let i = 1; i < N; i++) s += (i % 2 ? 4 : 2) * phi(w + i * h);
  return s * h / 3;
}

test('the log-normal tail: values ≥ x_min, sorted, prefix-stable, and Kolmogorov–Smirnov distance below 1.63/√n against the exact law (a test, not a proof)', () => {
  near(gaussTail(0), .5, 1e-12); near(gaussTail(1.96), .0249979, 1e-6);
  const {mu, sigma} = LOGNORMAL; assert.equal(mu, -8); assert.equal(sigma, 2.5);
  for (const [opts, n] of [[{}, 100000], [{mu: -2, sigma: 1.5, seed: 3}, 50000], [{mu: 0, sigma: 1, xmin: 2, seed: 4}, 50000]]) {
    const xs = logNormalTail(n, opts), m = opts.mu ?? mu, s = opts.sigma ?? sigma, xmin = opts.xmin ?? 1, a = (Math.log(xmin) - m) / s, Qa = gaussTail(a);
    assert.ok(xs[0] >= xmin); for (let i = 1; i < n; i++) assert.ok(xs[i] >= xs[i - 1]);
    // the exact complementary distribution at a grid of points, and the sample's maximal deviation from it
    let D = 0;
    for (let j = 0; j < n; j += 37) {
      const P = gaussTail((Math.log(xs[j]) - m) / s) / Qa;
      D = Math.max(D, Math.abs((n - j) / n - P), Math.abs((n - j - 1) / n - P));
    }
    assert.ok(D < 1.63 / Math.sqrt(n), `${JSON.stringify(opts)}: D = ${D}`);
  }
  const small = logNormalTail(100), large = new Set(logNormalTail(1000));
  for (const x of small) assert.ok(large.has(x));
  assert.throws(() => logNormalTail(10, {mu: 1}), RangeError);
});

test('the numbers on the page: one sample of each kind looks straight, with r² above 0.99', () => {
  const p = paretoSample(1000, 2.5, 1), q = logNormalTail(1000);
  const cp = complementaryFit(p), cq = complementaryFit(q);
  assert.ok(cp.r2 > .99 && cq.r2 > .99, `${cp.r2} ${cq.r2}`);
  near(mle(p).alpha, 2.525, 5e-4); near(mle(q).alpha, 2.54, .01);
  // with 100,000 values the power law's r² comes close to 1; the log-normal's stays below
  const P = complementaryFit(paretoSample(100000, 2.5, 1)), Q = complementaryFit(logNormalTail(100000));
  assert.ok(P.r2 > .9995 && Q.r2 < .999, `${P.r2} ${Q.r2}`);
  // the estimates of one sample of 1,000 (seed 1, α = 2.5): the line through the histogram is far too low
  const xs = paretoSample(1000, 2.5, 1);
  near(histogramFit(xs).alpha, 2.278, 5e-4); near(complementaryFit(xs).alpha, 2.452, 5e-4);
});

test('Vuong likelihood-ratio test separates the log-normal impostor at large n while r² stays above 0.99', async () => {
  const {vuongLogNormal, truncatedLogNormalSurvival} = await import('../memory-lab/scaling/engine-trial.mjs');
  const vpSmall = vuongLogNormal(paretoSample(1000, 2.5, 1));
  const vlSmall = vuongLogNormal(logNormalTail(1000));
  const vpBig = vuongLogNormal(paretoSample(100000, 2.5, 1));
  const vlBig = vuongLogNormal(logNormalTail(100000));
  assert.equal(vpSmall.R, 0); assert.equal(vpSmall.p, 1);
  assert.equal(vpBig.R, 0); assert.equal(vpBig.p, 1);
  assert.ok(vlSmall.R < 0 && vlSmall.p > .1, `n = 1000 log-normal is still hard to separate: p = ${vlSmall.p}`);
  assert.ok(vlBig.R < -100 && vlBig.z < -8 && vlBig.p < 1e-15, `n = 100,000 log-normal decisively rejected: z = ${vlBig.z}`);
  near(vlBig.mu, LOGNORMAL.mu, 1.2, 'fitted mu near −8');
  near(vlBig.sigma, LOGNORMAL.sigma, .3, 'fitted sigma near 2.5');
  // truncated survival agrees with direct Simpson integration
  const Qa = gaussTail((0 - LOGNORMAL.mu) / LOGNORMAL.sigma);
  for (const x of [1, 2, 10, 100]) {
    near(truncatedLogNormalSurvival(x, LOGNORMAL.mu, LOGNORMAL.sigma, 1), gaussTail((Math.log(x) - LOGNORMAL.mu) / LOGNORMAL.sigma) / Qa, 1e-6);
  }
});
