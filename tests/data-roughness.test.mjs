import test from 'node:test';
import assert from 'node:assert/strict';
import {fgnCovariance, circulantEigenvalues, fgn, runningSum, sampleAutocovariance, shuffled, withTrend, trendAt, TRENDS, windowLengths, dfa, localTrend, rescaledRange, anisLloyd, logSlope, estimates, makeRecord, summary, expectedF2} from '../memory-lab/data/engine-roughness.mjs';
const near = (x, y, tol) => assert.ok(Math.abs(x - y) < tol, `${x} is not within ${tol} of ${y}`);
const mean = values => values.reduce((a, b) => a + b, 0) / values.length;
// the mean of each estimate over `count` records made by `make(seed)`
const average = (make, count = 40) => summary(Array.from({length: count}, (_, k) => estimates(make(k + 1))));

test('the covariance of the model: exact values, the white noise at H = ½, and the sum that decides the memory', () => {
  for (const H of [.1, .5, .9]) assert.equal(fgnCovariance(H, 0), 1);
  for (const H of [.2, .5, .7]) { near(fgnCovariance(H, 1), 2 ** (2 * H - 1) - 1, 1e-14); assert.equal(fgnCovariance(H, -3), fgnCovariance(H, 3)); }
  for (let k = 1; k < 50; k++) assert.equal(fgnCovariance(.5, k), 0);
  // far out the covariance is H(2H − 1) k^(2H − 2): positive above ½, negative below
  for (const H of [.3, .7, .9]) near(fgnCovariance(H, 1000) / (H * (2 * H - 1) * 1000 ** (2 * H - 2)), 1, 1e-4);
  // the sum of γ(k) over −m ≤ k ≤ m telescopes to (m + 1)^2H − m^2H: it grows without bound for H > ½ and tends to 0 for H < ½
  for (const H of [.2, .8]) for (const m of [10, 1000]) {
    let sum = 0; for (let k = -m; k <= m; k++) sum += fgnCovariance(H, k);
    near(sum, (m + 1) ** (2 * H) - m ** (2 * H), 1e-9);
  }
  assert.ok((1001) ** 1.6 - 1000 ** 1.6 > 100 && 1001 ** .4 - 1000 ** .4 < .01);
});

test('circulant embedding: no eigenvalue is negative, for both lengths of the figure and H from 0.02 to 0.98', () => {
  for (const n of [512, 4096]) for (let H = .02; H < .985; H += .04) {
    const eigen = circulantEigenvalues(n, H); let low = Infinity, total = 0;
    for (const v of eigen) { low = Math.min(low, v); total += v; }
    assert.ok(low > 0, `n = ${n}, H = ${H.toFixed(2)}: smallest eigenvalue ${low}`);
    near(total / eigen.length, 1, 1e-9);   // the mean of the eigenvalues is γ(0)
  }
  for (const v of circulantEigenvalues(64, .5)) near(v, 1, 1e-12);
});

test('circulant embedding is exact: the eigenvalues give back γ(k) for every lag that is kept', () => {
  // The covariance of two generated values k places apart is (1/2n) Σ_j λ_j cos(2π jk / 2n).
  for (const H of [.15, .5, .85]) {
    const n = 64, m = 2 * n, eigen = circulantEigenvalues(n, H);
    for (let k = 0; k < n; k++) {
      let sum = 0; for (let j = 0; j < m; j++) sum += eigen[j] * Math.cos(2 * Math.PI * j * k / m);
      near(sum / m, fgnCovariance(H, k), 1e-12);
    }
  }
});

test('the same seed gives the same record, and a record has the length asked for', () => {
  const a = fgn(1024, .7, 5), b = fgn(1024, .7, 5), c = fgn(1024, .7, 6);
  assert.equal(a.length, 1024); assert.deepEqual(a, b); assert.notDeepEqual(a, c);
  assert.deepEqual(makeRecord({n: 512, H: .3, seed: 2, trend: 'sine', shuffle: true}), makeRecord({n: 512, H: .3, seed: 2, trend: 'sine', shuffle: true}));
  assert.deepEqual([...runningSum(Float64Array.of(1, 2, 3, -6))], [1, 3, 6, 0]);
});

test('for H = ½ the generator returns independent values: mean 0, variance 1, covariances near 0', () => {
  const lags = 6, acc = new Float64Array(lags + 1), records = 50; let total = 0, fourth = 0;
  for (let seed = 1; seed <= records; seed++) {
    const x = fgn(4096, .5, seed), c = sampleAutocovariance(x, lags);
    for (let k = 0; k <= lags; k++) acc[k] += c[k] / records;
    for (const v of x) { total += v; fourth += v ** 4; }
  }
  // 204,800 values: the standard error of each number is about 0.002 (0.003 for the variance)
  near(total / (records * 4096), 0, .01); near(acc[0], 1, .015);
  for (let k = 1; k <= lags; k++) near(acc[k], 0, .01);
  near(fourth / (records * 4096), 3, .1);   // the fourth moment of a normal value
});

test('the sample autocovariance of the generated noise matches γ(k) at lags 0 to 8, within 0.02 over 100 records', () => {
  for (const H of [.2, .35, .65, .8]) {
    const lags = 8, acc = new Float64Array(lags + 1), records = 100;
    for (let seed = 1; seed <= records; seed++) { const c = sampleAutocovariance(fgn(4096, H, seed), lags); for (let k = 0; k <= lags; k++) acc[k] += c[k] / records; }
    for (let k = 0; k <= lags; k++) near(acc[k], fgnCovariance(H, k), .02);
  }
});

test('the window lengths run from 8 to a quarter of the record', () => {
  assert.deepEqual(windowLengths(4096), [8, 11, 16, 23, 32, 45, 64, 91, 128, 181, 256, 362, 512, 724, 1024]);
  assert.deepEqual(windowLengths(512), [8, 11, 16, 23, 32, 45, 64, 91, 128]);
});

test('detrended fluctuation analysis of a pure straight trend: order 1 gives exactly √((n² − 1)(n² − 4)/720), order 2 gives zero', () => {
  // The record x_i = i has the running sum i(i + 1)/2, a parabola. A line leaves ½·p2 in each window.
  const x = Float64Array.from({length: 4096}, (_, i) => i), lengths = [8, 32, 128, 512];
  for (const {n, F} of dfa(x, 1, lengths)) near(F / Math.sqrt((n * n - 1) * (n * n - 4) / 720), 1, 1e-9);
  near(logSlope(dfa(x, 1, [64, 128, 256, 512, 1024]), p => p.F), 2, 1e-3);   // F grows like n², as Hu and co-authors derive
  for (const {n, F} of dfa(x, 2, lengths)) assert.ok(F < 1e-6 * n * n, `order 2 leaves ${F} at n = ${n}`);
});

test('the fitted pieces and the fluctuation agree: F(n)² is the mean square of the running sum minus its local trend', () => {
  const x = fgn(1024, .7, 3), y = runningSum(x);
  for (const order of [1, 2]) for (const n of [8, 23, 64, 181]) {
    const fit = localTrend(y, n, order); let sum = 0;
    assert.equal(fit.length, Math.floor(1024 / n) * n);
    for (let i = 0; i < fit.length; i++) sum += (y[i] - fit[i]) ** 2;
    near(Math.sqrt(sum / fit.length), dfa(x, order, [n])[0].F, 1e-9);
  }
  // a parabola is fitted exactly by order 2 and not by order 1
  const parabola = Float64Array.from({length: 64}, (_, i) => .5 * i * i - 3 * i + 2), exact = localTrend(parabola, 32, 2), line = localTrend(parabola, 32, 1);
  for (let i = 0; i < 64; i++) near(exact[i], parabola[i], 1e-9);
  assert.ok(Math.abs(line[0] - parabola[0]) > 10);
});

test('the expected F(n)² of the model: the closed form for white noise, and the mean over generated records', () => {
  // for independent values and order 1 the trace formula reduces to (n² − 4)/(15n)
  for (const n of [4, 8, 32, 100]) near(expectedF2(n, .5, 1), (n * n - 4) / (15 * n), 1e-9);
  // 150 records of 4,096 values against the exact expectation, within 3 per cent
  for (const H of [.3, .7]) for (const order of [1, 2]) for (const n of [16, 64]) {
    let total = 0; const records = 150;
    for (let seed = 1; seed <= records; seed++) total += dfa(fgn(4096, H, seed), order, [n])[0].F ** 2 / records;
    near(total / expectedF2(n, H, order), 1, .03);
  }
});

test('the expected F(n) of the model grows like n^H: the exact slope between n = 256 and n = 512 is H within 0.002', () => {
  for (const order of [1, 2]) for (const H of [.1, .3, .5, .7, .9])
    near(Math.log(expectedF2(512, H, order) / expectedF2(256, H, order)) / (2 * Math.log(2)), H, .002);
  // short windows read too high: this is why the fit over 8 to 1,024 values gives 0.115 for H = 0.1 with lines
  near(Math.log(expectedF2(16, .1, 1) / expectedF2(8, .1, 1)) / (2 * Math.log(2)), .187, .002);
  near(logSlope(windowLengths(4096).map(n => ({n, F: Math.sqrt(expectedF2(n, .1, 1))})), p => p.F), .115, .002);
});

test('detrended fluctuation analysis recovers H on average: within 0.025 with lines and 0.035 with parabolas', () => {
  for (const H of [.3, .5, .7]) {
    const m = average(seed => fgn(4096, H, seed));
    near(m.dfa1.mean, H, .025); near(m.dfa2.mean, H, .035);
    assert.ok(m.dfa1.sd > .01 && m.dfa1.sd < .05, `spread ${m.dfa1.sd}`);
  }
});

test('the rescaled range of small records by hand, and the formula of Anis and Lloyd', () => {
  // 3, 1, −1, −3: the sums are 3, 4, 3, 0, so R = 4, and S = √5
  near(rescaledRange(Float64Array.of(3, 1, -1, -3), [4])[0].RS, 4 / Math.sqrt(5), 1e-12);
  near(rescaledRange(Float64Array.of(1, -1, 1, -1, 5, 3, 5, 3), [4])[0].RS, 1, 1e-12);
  // two values always give R/S = 1; three values give (2/π)(3/√2)
  near(anisLloyd(2), 1, 1e-12); near(anisLloyd(3), 2 / Math.PI * 3 / Math.SQRT2, 1e-12);
  // for long windows the expected range of a Brownian bridge takes over: √(πn/2)
  near(anisLloyd(1e5) / Math.sqrt(Math.PI * 1e5 / 2), 1, .005);
  assert.ok(anisLloyd(1e5) < Math.sqrt(Math.PI * 1e5 / 2));
});

test('the mean R/S of generated white noise matches the formula of Anis and Lloyd within 1.5 per cent', () => {
  for (const n of [8, 32, 128]) {
    let total = 0; const records = 60;
    for (let seed = 1; seed <= records; seed++) total += rescaledRange(fgn(4096, .5, seed), [n])[0].RS / records;
    near(total / anisLloyd(n), 1, .015);
  }
});

test('R/S is biased: about 0.55 for white noise, too high for H = 0.3 and too low for H = 0.9', () => {
  const lengths = windowLengths(4096), expected = logSlope(lengths.map(n => ({n, RS: anisLloyd(n)})), p => p.RS);
  near(expected, .553, .002);   // the slope of the expected values over the window lengths of the figure
  near(average(seed => fgn(4096, .5, seed)).rs.mean, expected, .015);
  const low = average(seed => fgn(4096, .3, seed)), high = average(seed => fgn(4096, .9, seed));
  assert.ok(low.rs.mean > .36 && low.rs.mean - low.dfa1.mean > .05, `H = 0.3: R/S ${low.rs.mean}, lines ${low.dfa1.mean}`);
  assert.ok(high.rs.mean < .87 && high.dfa1.mean - high.rs.mean > .03, `H = 0.9: R/S ${high.rs.mean}, lines ${high.dfa1.mean}`);
});

test('a shuffled record keeps its values and loses its memory: the estimates fall to about ½', () => {
  const x = fgn(4096, .85, 4), s = shuffled(x, 9);
  assert.deepEqual([...s].sort((a, b) => a - b), [...x].sort((a, b) => a - b)); assert.notDeepEqual(s, x);
  const before = average(seed => fgn(4096, .85, seed), 30), after = average(seed => shuffled(fgn(4096, .85, seed), seed + 50), 30);
  assert.ok(before.dfa1.mean > .8);
  near(after.dfa1.mean, .5, .03); near(after.dfa2.mean, .5, .035); near(after.rs.mean, .553, .03);
});

test('a straight trend raises the estimates of the methods that do not remove it, and leaves order 2 unchanged', () => {
  assert.equal(TRENDS.linear.rise, 4); near(trendAt('linear', 0, 4096), -2, 1e-12); near(trendAt('linear', 4095, 4096), 2, 1e-12); assert.equal(trendAt('none', 7, 4096), 0);
  for (const H of [.3, .5]) {
    const plain = average(seed => fgn(4096, H, seed), 30), tilted = average(seed => withTrend(fgn(4096, H, seed), 'linear'), 30);
    assert.ok(tilted.dfa1.mean > plain.dfa1.mean + .15, `lines: ${plain.dfa1.mean} to ${tilted.dfa1.mean}`);
    assert.ok(tilted.rs.mean > plain.rs.mean + .15, `R/S: ${plain.rs.mean} to ${tilted.rs.mean}`);
    near(tilted.dfa2.mean, plain.dfa2.mean, 1e-6);
  }
  // record by record, not only on average
  const x = fgn(4096, .4, 11), a = estimates(x), b = estimates(withTrend(x, 'linear'));
  near(b.dfa2, a.dfa2, 1e-6); assert.ok(b.dfa1 > a.dfa1 + .15);
});

test('a sine trend of half the size of the noise raises all three estimates', () => {
  near(trendAt('sine', 128, 4096), .5, 1e-12);   // a quarter of the period of 512 places
  const plain = average(seed => fgn(4096, .5, seed), 30), wavy = average(seed => withTrend(fgn(4096, .5, seed), 'sine'), 30);
  for (const key of ['dfa1', 'dfa2', 'rs']) assert.ok(wavy[key].mean > plain[key].mean + .2, `${key}: ${plain[key].mean} to ${wavy[key].mean}`);
});

test('the record of the figure: the shuffle comes after the trend and removes it too', () => {
  const m = average(seed => makeRecord({n: 4096, H: .5, seed, trend: 'linear', shuffle: true}), 30);
  near(m.dfa1.mean, .5, .03); near(m.dfa2.mean, .5, .035);
  assert.deepEqual(makeRecord({n: 512, H: .6, seed: 3}), fgn(512, .6, 3));
});

test('a short record gives a wider spread of estimates', () => {
  const long = average(seed => fgn(4096, .7, seed), 60), short = average(seed => fgn(512, .7, seed), 60);
  assert.ok(short.dfa1.sd > 1.5 * long.dfa1.sd, `${short.dfa1.sd} against ${long.dfa1.sd}`);
  near(short.dfa1.mean, .7, .04);
});

test('summary returns the mean and the standard deviation of each estimate', () => {
  const s = summary([{dfa1: 1, dfa2: 2, rs: 0}, {dfa1: 3, dfa2: 2, rs: 4}]);
  assert.deepEqual(s.dfa1, {mean: 2, sd: Math.SQRT2}); assert.deepEqual(s.dfa2, {mean: 2, sd: 0}); near(s.rs.sd, Math.sqrt(8), 1e-12);
  assert.ok(mean([1, 2, 3]) === 2);
});
