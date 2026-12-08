import test from 'node:test';
import assert from 'node:assert/strict';
import {term, partialSum, holderExponent, regime, dimension, holderConstant, frequency, aliasFrequency, resolvedBySamples, termsResolved,
  sampledCos, weight, shown, shownSample, halfWidth, heightScale, drawable, hiddenAmplitude, sampleIndices, boxCount} from '../memory-lab/scaling/engine-rough.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (lo, hi, n) => Array.from({length: n + 1}, (_, k) => lo + (hi - lo) * k / n);

test('the terms and the partial sums; W(0) = Σ aⁿ is the largest value', () => {
  near(term(.5, 3, 2, .1), .25 * Math.cos(Math.PI * .9), 1e-15);
  for (const [a, b] of [[.7, 3], [.6, 2], [.3, 5]]) {
    near(partialSum(a, b, 40, 0), (1 - a ** 40) / (1 - a), 1e-12, 'geometric sum');
    for (const x of grid(-1, 1, 50)) assert.ok(partialSum(a, b, 10, x) <= partialSum(a, b, 10, 0) + 1e-12);
  }
  // for odd b every cos(bⁿπ) is −1, so W(1) = −Σ aⁿ
  near(partialSum(.7, 3, 20, 1), -(1 - .7 ** 20) / .3, 1e-9);
});

test('self-affinity of the partial sums: W_N(x) = cos(πx) + a·W_{N−1}(bx)', () => {
  for (const [a, b] of [[.7, 3], [.6, 2], [.45, 5]]) for (const x of grid(-1, 1, 40))
    near(partialSum(a, b, 8, x), Math.cos(Math.PI * x) + a * partialSum(a, b, 7, b * x), 1e-12, `a=${a} b=${b} x=${x}`);
});

test('the zoom by bᵏ: W_N(u/bᵏ) = S_k(u/bᵏ) + aᵏ·W_{N−k}(u), and the figure removes exactly S_k at whole k', () => {
  for (const [a, b] of [[.7, 3], [.6, 2]]) for (const k of [1, 2, 3]) for (const u of grid(-1, 1, 20)) {
    const x = u / b ** k;
    near(partialSum(a, b, 10, x), partialSum(a, b, k, x) + a ** k * partialSum(a, b, 10 - k, u), 1e-11);
    near(shown(a, b, 10, k, true, x), a ** k * partialSum(a, b, 10 - k, u), 1e-11, 'smooth part removed');
    near(shown(a, b, 10, k, false, x), partialSum(a, b, 10, x), 1e-15, 'smooth part kept');
  }
  // the weights fade linearly and are 1 for every n ≥ z
  assert.equal(weight(0, 0, true), 1); assert.equal(weight(0, 1, true), 0); near(weight(1, 1.25, true), .75, 1e-15);
  assert.equal(weight(3, 1.5, true), 1); assert.equal(weight(0, 2.5, false), 1);
  near(halfWidth(3, 2), 1 / 9, 1e-15); near(heightScale(.7, 2), .49, 1e-15);
});

test('the dimension 2 + ln a / ln b, and the regimes ab > 1, ab < 1, ab = 1', () => {
  near(dimension(.7, 3), 2 + Math.log(.7) / Math.log(3), 1e-15); near(dimension(.7, 3), 1.6753, 1e-4);
  // a = b^(−1/2) gives dimension 3/2
  near(dimension(1 / Math.sqrt(2), 2), 1.5, 1e-14); near(dimension(1 / Math.sqrt(5), 5), 1.5, 1e-14);
  near(holderExponent(.25, 2), 2, 1e-15);
  assert.equal(regime(.7, 3), 'rough'); assert.equal(regime(.3, 3), 'smooth'); assert.equal(regime(.5, 2), 'boundary'); assert.equal(regime(.2, 5), 'boundary');
  assert.equal(dimension(.3, 3), 1); assert.equal(dimension(.5, 2), 1);
  // the dimension lies strictly between 1 and 2 in the rough regime and grows with a
  let last = 1;
  for (const a of grid(.36, .95, 30)) { const d = dimension(a, 3); assert.ok(d > last && d < 2); last = d; }
});

test('the Hölder bound |W(x) − W(y)| ≤ C|x − y|^α holds on many pairs', () => {
  for (const [a, b] of [[.7, 3], [.6, 2], [.45, 5], [.95, 2]]) {
    const C = holderConstant(a, b), al = holderExponent(a, b);
    for (const x of grid(-1, 1, 23)) for (const d of [1, .3, .1, .01, 1e-3, 1e-4]) {
      const diff = Math.abs(partialSum(a, b, 30, x) - partialSum(a, b, 30, x + d));
      assert.ok(diff <= C * d ** al, `a=${a} b=${b} x=${x} δ=${d}: ${diff} > ${C * d ** al}`);
    }
  }
});

test('box counting of the drawn curve gives slopes near 2 + ln a / ln b (a numerical test, not a proof)', () => {
  for (const [a, b, N, ks] of [[.7, 3, 12, [4, 7]], [.6, 2, 18, [6, 12]], [.8, 2, 18, [6, 12]]]) {
    const [k0, k1] = ks, s = Math.log(boxCount(a, b, N, b ** k1) / boxCount(a, b, N, b ** k0)) / ((k1 - k0) * Math.log(b));
    near(s, dimension(a, b), .06, `a=${a} b=${b}`);
  }
});

test('aliasing: f and f ± km give the same samples, folded into [0, m/2]', () => {
  assert.equal(aliasFrequency(121.5, 64), 6.5); assert.equal(aliasFrequency(10, 64), 10); assert.equal(aliasFrequency(32, 64), 32);
  assert.equal(aliasFrequency(64, 64), 0); assert.equal(aliasFrequency(100, 64), 28);
  for (const f of [3, 7.5, 40, 121.5, 1000.5]) for (const m of [4, 17, 64, 200]) {
    const fa = aliasFrequency(f, m);
    assert.ok(fa >= 0 && fa <= m / 2);
    for (let j = -20; j <= 20; j++) near(Math.cos(2 * Math.PI * f * j / m), Math.cos(2 * Math.PI * fa * j / m), 1e-9, `f=${f} m=${m} j=${j}`);
  }
  // term n is resolved exactly when bⁿ < m
  assert.ok(resolvedBySamples(3, 3, 64)); assert.ok(!resolvedBySamples(3, 4, 64)); assert.ok(!resolvedBySamples(2, 6, 64));
  assert.equal(termsResolved(3, 6, 64), 4); assert.equal(termsResolved(2, 10, 64), 6); assert.equal(termsResolved(5, 16, 4), 1);
  near(frequency(3, 5), 121.5, 0);
});

test('exact samples: sampledCos agrees with the cosine where floats are exact, and stays exact beyond', () => {
  for (const b of [2, 3, 5]) for (const n of [0, 1, 4, 7]) for (const m of [4, 37, 64, 256]) for (const j of [-9, -1, 0, 3, 50])
    near(sampledCos(b, n, j, m), Math.cos(Math.PI * b ** n * j / m), 1e-9, `b=${b} n=${n} m=${m} j=${j}`);
  // b = 2, m = 64: the waves with 2ⁿ ≥ 128 have all their samples equal to 1
  for (const n of [7, 10, 40, 60]) for (let j = -64; j <= 64; j++) assert.equal(sampledCos(2, n, j, 64), 1);
  // 3^40 is beyond 2^53; whole-number arithmetic still gives the right sign pattern: 3^40 ≡ 1 (mod 8), so cos(3^40 π j/4) = cos(πj/4)
  for (let j = 0; j < 8; j++) near(sampledCos(3, 40, j, 4), Math.cos(Math.PI * j / 4), 1e-15);
  // the samples of the shown curve add the waves with their weights
  for (const j of [-5, 0, 3]) near(shownSample(.7, 3, 6, 0, true, j, 64), partialSum(.7, 3, 6, j / 64), 1e-12);
  near(shownSample(.7, 3, 6, 1, true, 2, 64), partialSum(.7, 3, 6, 2 / 64, 1), 1e-12);
});

test('the samples in the window and the waves that can be drawn', () => {
  assert.equal(sampleIndices(64, 1).length, 129); assert.equal(sampleIndices(64, 1 / 9).length, 15); assert.equal(sampleIndices(4, 1 / 125).length, 1);
  // a wave is drawn if a cycle spans at least 4 columns: b = 3, window of width 2, 800 columns → 3ⁿ ≤ 100
  assert.equal(drawable(3, 12, 2, 800), 5); assert.equal(drawable(3, 3, 2, 800), 3);
  near(hiddenAmplitude(.5, 4, 2), .25 + .125, 1e-15); near(hiddenAmplitude(.5, 4, 0, 1.5, true), .5 * .5 + .25 + .125, 1e-15);
});

test('box columns: the counts add the columns, a shift by whole boxes moves every box, and the estimate follows the formula', async () => {
  const {boxColumns, boxCount, boxEstimate, fitSlope, columnRange} = await import('../memory-lab/scaling/engine-rough.mjs');
  const cols = boxColumns(.7, 3, 12, 27, 16, .1);
  assert.equal(cols.length, 27);
  assert.equal(cols.reduce((s, [lo, hi]) => s + hi - lo + 1, 0), boxCount(.7, 3, 12, 27, 16, .1));
  // moving the curve up by 5 boxes moves each column's boxes by 5 and keeps the count
  const moved = boxColumns(.7, 3, 12, 27, 16, .1, 5 / 27);
  moved.forEach(([lo, hi], i) => { assert.ok(Math.abs(lo - 5 - cols[i][0]) <= 1 && Math.abs(hi - 5 - cols[i][1]) <= 1); });
  // a straight line y = x/2 meets about 1/δ boxes in every grid, so its counts grow with slope 1
  assert.ok(Math.abs(fitSlope([1, 2, 3], [2, 4, 6]) - 2) < 1e-12);
  // the estimate: the curve fits in the unit square, and the slope is at most 0.15 below the formula for b = 3 (the boxes are not small enough)
  for (const a of [.5, .6, .7, .8]) {
    const e = boxEstimate(a, 3);
    assert.deepEqual(e.ks, [1, 2, 3, 4, 5]);
    for (const [lo, hi] of boxColumns(a, 3, 16, 243, 16, e.scale, .5)) assert.ok(lo >= 0 && hi < 243);
    assert.ok(e.slope <= dimension(a, 3) + .02 && e.slope > dimension(a, 3) - .15, `a=${a}: ${e.slope} vs ${dimension(a, 3)}`);
  }
  // a smooth curve: slope near 1
  assert.ok(Math.abs(boxEstimate(.3, 3).slope - 1) < .08);
  // the column range of a smooth function brackets it
  const {lo, hi} = columnRange(Math.sin, 0, 3, 30);
  for (let i = 0; i < 30; i++) { const x = (i + .5) / 10; assert.ok(lo[i] <= Math.sin(x) + 1e-12 && hi[i] >= Math.sin(x) - 1e-12); assert.ok(hi[i] - lo[i] <= .1 + 1e-12); }
});
