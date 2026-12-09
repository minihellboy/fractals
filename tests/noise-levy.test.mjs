// Unit tests of the chapter "Rare large jumps" (memory-lab/noise/engine-levy.mjs). Every number in the text of the
// chapter is checked here.
import test from 'node:test';
import assert from 'node:assert/strict';
import {LAWS, ALPHA, sample, erf, erfc, normalQuantile, quartiles, meanQuartiles, theoryIQR, median, quantile, iqr, widthExponent,
  runWidthStudy, widthSlope, SIZES, TRIALS, runner, runningMeans, largestJump, TAIL, sizes, above, tailSlope, TAIL_N, flight,
  meanShare, densest, bounds, zooms, ksDistance, cauchyCdf, cauchyMeans, seededRandom, gaussian} from '../memory-lab/noise/engine-levy.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

test('erf, erfc and the Gaussian quantile agree with known values', () => {
  near(erf(1), .8427007929, 2e-7); near(erfc(2), .0046777350, 1e-9); near(erf(.1), .1124629160, 1e-10);
  near(erf(.4) + erfc(.4), 1, 2e-7);
  near(normalQuantile(.75), .6744897502, 1e-6); near(normalQuantile(.975), 1.959963985, 1e-6);
  // Nolan's Table 1.1: P(X > 3) for the normal, Cauchy and Lévy laws
  near(TAIL.gauss(3) / 2, .001347, 5e-6);   // the table prints 0.001347; the exact value is 0.0013499
  near(TAIL.cauchy(3) / 2, .1024, 1e-4); near(TAIL.levy(3), .4363, 1e-4);
  near(TAIL.levy(1), .6827, 1e-4); near(TAIL.levy(5), .3453, 1e-4);
});

test('the quartiles: Gaussian ±0.674, Cauchy ±1, Lévy 0.756 and 9.85; the Lévy median 2.198', () => {
  const [g1, g3] = quartiles('gauss'); near(g3, .6745, 5e-5); near(g1, -g3, 1e-15);
  assert.deepEqual(quartiles('cauchy'), [-1, 1]);
  near(cauchyCdf(1), .75, 1e-15); near(cauchyCdf(-1), .25, 1e-15);
  const [l1, l3] = quartiles('levy'); near(l1, .756, 5e-4); near(l3, 9.85, 5e-3);
  // they are quartiles of 1/Z²: P(1/Z² ≤ x) = 1 − P(1/Z² > x)
  near(1 - TAIL.levy(l1), .25, 1e-6); near(1 - TAIL.levy(l3), .75, 1e-6);
  near(median('levy'), 2.198, 5e-4);
  // IQR(1) is 1.349, 2 and 9.09
  near(theoryIQR('gauss', 1), 1.349, 5e-4); assert.equal(theoryIQR('cauchy', 1), 2); near(theoryIQR('levy', 1), 9.094, 5e-3);
});

test('the width of the mean scales like n^(1/α − 1): −1/2, 0 and 1', () => {
  assert.equal(widthExponent(2), -.5); assert.equal(widthExponent(1), 0); assert.equal(widthExponent(.5), 1);
  for (const law of LAWS) near(theoryIQR(law, 1e4) / theoryIQR(law, 1), 1e4 ** widthExponent(ALPHA[law]), 1e-9 * 1e4);
  assert.deepEqual(meanQuartiles('cauchy', 1e6), [-1, 1]);
});

test('the sample of each generator matches its law (Kolmogorov–Smirnov on fixed seeds)', () => {
  const n = 20000, bound = 1.63 / Math.sqrt(n);          // the 1 % level
  near(ksDistance(sample('gauss', n, 3), x => 1 - erfc(x / Math.SQRT2) / 2), 0, bound, 'Gaussian');
  near(ksDistance(sample('cauchy', n, 3), cauchyCdf), 0, bound, 'Cauchy');
  near(ksDistance(sample('levy', n, 3), x => 1 - TAIL.levy(x)), 0, bound, 'Lévy');
  assert.ok(sample('levy', 1000, 4).every(x => x > 0));
  assert.deepEqual(sample('cauchy', 5, 9), sample('cauchy', 5, 9));
});

test('the mean of 1,000 Cauchy numbers is again a Cauchy number: KS distance 0.014 for 2,000 means', () => {
  const means = cauchyMeans(2000, 1000, 5), d = ksDistance(means, cauchyCdf);
  near(d, .014, 5e-4, 'the distance quoted in the text');
  assert.ok(d < 1.36 / Math.sqrt(2000), 'not rejected at the 5 % level');
  // and its IQR is about 2, not 2/√1000
  near(iqr(means), 2, .2);
});

test('the measured width exponents with seed 1 are −0.51, −0.01 and 1.00', () => {
  const quoted = {gauss: -.51, cauchy: -.01, levy: 1.00};
  for (const law of LAWS) {
    const rows = runWidthStudy(law, 1);
    assert.equal(rows.length, SIZES.length); assert.equal(rows[0].means.length, TRIALS);
    const s = widthSlope(rows);
    near(s, widthExponent(ALPHA[law]), .03, `${law}: slope against theory`);
    near(Math.round(s * 100) / 100, quoted[law], 1e-9, `${law}: the slope in the text`);
    // each measured width is within 35 % of the exact one (400 means give an error of about 18 % for the upper Lévy quartile)
    for (const r of rows) near(Math.log(r.iqr / theoryIQR(law, r.n)), 0, Math.log(1.35), `${law} at n = ${r.n}`);
  }
  // other seeds also give the exponents
  for (const seed of [2, 3]) for (const law of LAWS) near(widthSlope(runWidthStudy(law, seed)), widthExponent(ALPHA[law]), .05, `seed ${seed}, ${law}`);
});

test('quantile interpolates between ranks', () => {
  const s = Float64Array.from([1, 2, 3, 4, 5]);
  assert.equal(quantile(s, .25), 2); assert.equal(quantile(s, .5), 3); near(quantile(s, .1), 1.4, 1e-12);
  assert.equal(iqr([5, 1, 4, 2, 3]), 2);
});

test('running means: checkpoints at every n ≤ 100 and every power of 10; the Gaussian settles, the Cauchy jumps late', () => {
  const r = runningMeans('cauchy', 1);
  for (const n of [1, 2, 99, 100, 1000, 1e4, 1e5, 1e6]) assert.ok(r.ns.includes(n), `checkpoint ${n}`);
  // the mean at a checkpoint is the plain mean of the first n samples of the same stream
  const small = runner('gauss', 1).step(500), again = runner('gauss', 1).step(100);
  near(small.at(100).mean, again.means.at(-1), 1e-15);
  const g = runningMeans('gauss', 1), l = runningMeans('levy', 1);
  near(g.means.at(-1), 0, 3 / Math.sqrt(1e6), 'the Gaussian mean after 10⁶ samples');
  assert.ok(largestJump(r, 1e5).size > 1, 'the Cauchy mean of seed 1 jumps by more than 1 after n = 100,000');
  assert.ok(largestJump(g, 1e3).size < .05, 'the Gaussian mean hardly moves after n = 1000');
  // the Lévy mean after 10⁶ samples lies far above 10⁵: it grows like n
  assert.ok(l.means.at(-1) > 1e5 && l.means.at(-1) > l.at(1e4).mean);
});

test('heavy tails: the measured slopes are −1 (Cauchy) and −1/2 (Lévy); 277 and 20,492 sizes above 3 for seed 1', () => {
  const g = sizes('gauss', TAIL_N, 1), c = sizes('cauchy', TAIL_N, 1), l = sizes('levy', TAIL_N, 1);
  near(tailSlope(c), -1, .05, 'Cauchy'); near(tailSlope(l), -.5, .05, 'Lévy');
  assert.equal(Math.round(above(g, 3) * TAIL_N), 277); assert.equal(Math.round(above(c, 3) * TAIL_N), 20492);
  // the exact tails: (2/π) arctan(1/r) ≈ 0.64/r, erf(1/√(2r)) ≈ 0.80/√r
  near(TAIL.cauchy(1e4) * 1e4, 2 / Math.PI, 1e-6); near(2 / Math.PI, .64, .005);
  near(TAIL.levy(1e6) * 1e3, Math.sqrt(2 / Math.PI), 1e-5); near(Math.sqrt(2 / Math.PI), .80, .005);
  assert.ok(TAIL.gauss(10) < 1e-20);
  // the counts above 3 agree with the exact tails within 4 standard errors
  for (const [s, law] of [[g, 'gauss'], [c, 'cauchy']]) { const p = TAIL[law](3); near(above(s, 3), p, 4 * Math.sqrt(p * (1 - p) / TAIL_N), law); }
});

test('Lévy flights: the step lengths have P(L > r) = r^(−α), and the directions do not depend on α', () => {
  const f = flight(20000, 1.5, 3), L = Float64Array.from(f.lengths).sort();
  assert.ok(L[0] >= 1);
  for (const r of [2, 10, 50]) { const p = r ** -1.5; near(above(L, r), p, 4 * Math.sqrt(p / 20000), `r = ${r}`); }
  near(f.total, f.lengths.reduce((a, b) => a + b, 0), 1e-6 * f.total);
  near(f.share, Math.max(...f.lengths) / f.total, 1e-15); assert.equal(f.lengths[f.at], f.longest);
  // the same seed: the same direction of every step
  const a = flight(50, .7, 9), b = flight(50, 2.2, 9);
  for (let i = 0; i < 50; i++) {
    const da = Math.atan2(a.ys[i + 1] - a.ys[i], a.xs[i + 1] - a.xs[i]), db = Math.atan2(b.ys[i + 1] - b.ys[i], b.xs[i + 1] - b.xs[i]);
    near(da, db, 1e-9);
  }
});

test('the share of the longest step: 60 % at α = 0.5 for 1,000 and for 10,000 steps; 2.3 % and 0.9 % at α = 2', () => {
  const s05 = [meanShare(1000, .5), meanShare(10000, .5)], s2 = [meanShare(1000, 2), meanShare(10000, 2)];
  assert.deepEqual(s05.map(s => Math.round(100 * s)), [60, 60]);
  assert.deepEqual(s2.map(s => (100 * s).toFixed(1)), ['2.3', '0.9']);
  // for α > 1 the share falls like N^(1/α − 1): about √10 for 10 times as many steps at α = 2
  near(s2[0] / s2[1], Math.sqrt(10), .6);
});

test('the zoom: each window is a fifth of the last, holds the most points of its 5 × 5 grid, and nests', () => {
  const {xs, ys} = flight(20000, 1.2, 1), [w0, w1, w2] = zooms(xs, ys, 5);
  for (let i = 0; i < xs.length; i++) assert.ok(Math.abs(xs[i] - w0.cx) <= w0.half && Math.abs(ys[i] - w0.cy) <= w0.half);
  near(w1.half, w0.half / 5, 1e-9); near(w2.half, w1.half / 5, 1e-9);
  assert.ok(Math.abs(w2.cx - w1.cx) < w1.half && Math.abs(w2.cy - w1.cy) < w1.half);
  // a dense window: more points than an even spread would give
  assert.ok(w1.count > xs.length / 25 && w2.count > w1.count / 25);
  assert.deepEqual(densest([-5, .1, .2, 5], [-5, .1, .2, 5], {cx: 0, cy: 0, half: 10}, 2), {cx: 5, cy: 5, half: 5, count: 3});
  const b = bounds([0, 4], [1, 2]); assert.equal(b.cx, 2); assert.equal(b.cy, 1.5);
});

test('the Gaussian generator of the shared engine is the one the chapter uses', () => {
  const r1 = seededRandom(4), r2 = seededRandom(4);
  near(sample('gauss', 1, 4)[0], gaussian(r1), 0); near(sample('levy', 1, 4)[0], 1 / gaussian(r2) ** 2, 0);
});
