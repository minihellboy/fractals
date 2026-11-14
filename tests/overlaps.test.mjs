import test from 'node:test';
import assert from 'node:assert/strict';
import {bernoulliHistogram, histogramMoments, selfSimilarParts, similarityDimension, units, multinacci, rootOf, powers, exactLevels, LINE, TRIANGLE, entropyBits, overlapTable, lowestTerms, shadowLevels, shadowCounts, shadowCover, kenyonSeparated, shadowPieces, shadowWidth, minGaps, minGapsRational, minGapsExact, fatGasketDensity, ZERO_AREA_BELOW, INTERIOR_FROM, goldenGasketDimension, gasketPieceCounts} from '../memory-lab/overlaps/engine.mjs';
const near = (x, y, tol) => assert.ok(Math.abs(x - y) < tol, `${x} is not within ${tol} of ${y}`);
const golden = (Math.sqrt(5) - 1) / 2;

test('a Bernoulli convolution has total mass 1, mean 0 and variance (1 − λ)/(1 + λ)', () => {
  for (const lambda of [.5, .55, golden, .7, Math.SQRT1_2, .8, .9, .95]) {
    const {mass, complete} = bernoulliHistogram(lambda), m = histogramMoments(mass);
    assert.ok(complete); near(m.total, 1, 1e-9); near(m.mean, 0, 1e-9); near(m.variance, (1 - lambda) / (1 + lambda), 2e-5);
    for (let i = 0; i < mass.length / 2; i++) near(mass[i], mass[mass.length - 1 - i], 1e-12);
  }
});
test('λ = ½ gives the uniform distribution and λ = 2^(−½) a trapezoid (Wintner)', () => {
  const uniform = bernoulliHistogram(.5).mass, n = uniform.length;
  for (let i = 2; i < n - 2; i++) near(uniform[i] * n, 1, 1e-3);
  // the sum of a uniform variable on [−2, 2] and one on [−2λ, 2λ], rescaled to [−1, 1]:
  // flat for |x| ≤ (2 − 2λ)(1 − λ), then falling in a straight line to 0 at |x| = 1
  const lambda = Math.SQRT1_2, {mass} = bernoulliHistogram(lambda), flat = (2 - 2 * lambda) * (1 - lambda), top = .25 * (2 / n) / (1 - lambda);
  for (let i = 0; i < n; i++) {
    const x = Math.abs(-1 + (2 * i + 1) / n), expected = x <= flat ? top : top * (1 - x) / (1 - flat);
    if (Math.abs(x - flat) > 4 / n && x < 1 - 4 / n) near(mass[i] / top, expected / top, 4e-3);
  }
});
test('the distribution is the average of its two shrunken copies', () => {
  for (const lambda of [.55, golden, .75, .9]) {
    const {mass} = bernoulliHistogram(lambda), {left, right} = selfSimilarParts(mass, lambda), peak = Math.max(...mass);
    // bin by bin, and summed from the left: the two copies rebuild the whole to a small part of one bin.
    // Where the measure is rough (λ near ½) a bin is only resolved to a few percent; where it is smooth, far better.
    let worst = 0, sum = 0, drift = 0;
    for (let i = 0; i < mass.length; i++) { const miss = left[i] + right[i] - mass[i]; worst = Math.max(worst, Math.abs(miss)); sum += miss; drift = Math.max(drift, Math.abs(sum)); }
    assert.ok(worst < (lambda < .7 ? .06 : .002) * peak, `λ = ${lambda}: the two copies miss the whole by ${worst / peak} of the peak`);
    assert.ok(drift < .05 * peak, `λ = ${lambda}: cumulative miss ${drift / peak} of the peak`);
    // the left copy lives on [−1, 2λ − 1] and carries half of the mass
    near(left.reduce((a, b) => a + b, 0), .5, 1e-9);
    const end = Math.ceil((2 * lambda) / 2 * mass.length) + 1; for (let i = end; i < mass.length; i++) near(left[i], 0, 1e-12);
  }
});
test('a sum of few terms is a set of atoms, and at the golden ratio two words already meet at the third term', () => {
  const one = bernoulliHistogram(.7, {terms: 1}).mass, n = one.length;
  // ±(1 − λ) = ±0.3, each with weight ½
  const around = (mass, x) => { const i = Math.round((x + 1) / 2 * n); let s = 0; for (let k = i - 2; k <= i + 1; k++) s += mass[k]; return s; };
  near(around(one, -.3), .5, 1e-9); near(around(one, .3), .5, 1e-9);
  // at the golden ratio 1 = λ + λ², so +1 − λ − λ² and −1 + λ + λ² are both 0: two of the eight words
  near(around(bernoulliHistogram(golden, {terms: 3}).mass, 0), 2 / 8, 1e-9);
  near(around(bernoulliHistogram(.7, {terms: 3}).mass, (1 - .7) * (1 - .7 - .49)), 1 / 8, 1e-9);
  assert.equal(similarityDimension(2, .5), 1); near(similarityDimension(2, golden), 1.4404, 1e-4); near(similarityDimension(3, 1 / 3), 1, 1e-12);
});
test('exact arithmetic: the three special values and their relations', () => {
  near(rootOf(units.golden.reduce), golden, 1e-12);
  const t = rootOf(units.tribonacci.reduce), p = rootOf(units.plastic.reduce);
  near(t + t * t + t ** 3, 1, 1e-12); near(p * p + p ** 3, 1, 1e-12); near(1 / p, 1.3247179572, 1e-9);
  // the coefficient vectors really are the powers of λ
  for (const {reduce} of Object.values(units)) { const lambda = rootOf(reduce); powers(reduce, 20).forEach((v, k) => near(v.reduce((s, c, i) => s + c * lambda ** i, 0), lambda ** k, 1e-9)); }
  for (const m of [2, 3, 4, 5]) { const w = rootOf(multinacci(m)); let s = 0; for (let k = 1; k <= m; k++) s += w ** k; near(s, 1, 1e-12); }
});
test('at the golden ratio the level-n points number F(n+3) − 1, far fewer than 2ⁿ', () => {
  const fib = [1, 1]; while (fib.length < 30) fib.push(fib.at(-1) + fib.at(-2));   // F(1) = F(2) = 1
  const levels = exactLevels(units.golden.reduce, LINE, 20);
  levels.forEach((level, n) => {
    assert.equal(level.length, fib[n + 2] - 1);
    assert.equal(level.reduce((s, q) => s + q.count, 0), 2 ** n);
    // the numeric coordinate agrees with the exact one
    const lambda = golden; for (const q of level.slice(0, 50)) near(q.x[0], q.v[0] + q.v[1] * lambda, 1e-9);
  });
  // 100 and 011 are the same point: 1 = λ + λ²
  assert.equal(levels[3].find(q => Math.abs(q.x[0] - 1) < 1e-9).count, 2);
  // tribonacci: N(n) = N(n−1) + N(n−2) + N(n−3) + 1
  const tri = exactLevels(units.tribonacci.reduce, LINE, 14).map(l => l.length);
  for (let n = 3; n <= 14; n++) assert.equal(tri[n], tri[n - 1] + tri[n - 2] + tri[n - 3] + 1);
});
test('the entropy rate at the golden ratio gives the dimension 0.9957 of Alexander and Zagier', () => {
  assert.equal(entropyBits([1, 1, 1, 1]), 2); near(entropyBits([2, 1, 1]), 1.5, 1e-12);
  const table = overlapTable(units.golden.reduce, 22), last = table.at(-1);
  assert.equal(last.n, 22); near(last.estimate, .995713, 2e-6);
  // the estimates settle from above
  for (let n = 8; n <= 22; n++) assert.ok(table[n].estimate <= table[n - 1].estimate + 1e-9 && table[n].estimate > .9957);
  // entropy never exceeds the logarithm of the number of points, and that never exceeds n bits
  for (const row of table) assert.ok(row.entropy <= Math.log2(row.points) + 1e-9 && Math.log2(row.points) <= row.n + 1e-9);
  near(overlapTable(units.tribonacci.reduce, 16).at(-1).estimate, .9804, 1e-4);
  // both values respect the lower bound 0.96399 that holds for every λ above ½ (Kleptsyn, Pollicott and Vytnova, 2022)
  assert.ok(last.estimate > .96399 && overlapTable(units.tribonacci.reduce, 16).at(-1).estimate > .96399);
});
test('shadows of the gasket: counts for u = 1, 2, 3 and the symmetry u → 1/u', () => {
  assert.deepEqual(lowestTerms(6, 4), [3, 2]); assert.deepEqual(lowestTerms(0, 5), [0, 1]);
  assert.deepEqual(shadowCounts(1, 1, 8), [1, 2, 4, 8, 16, 32, 64, 128, 256]);
  assert.deepEqual(shadowCounts(2, 1, 8), [0, 1, 2, 3, 4, 5, 6, 7, 8].map(n => 3 ** n));
  // digits 0, 1, 3 in base 3: every second Fibonacci number, so the dimension is log((3 + √5)/2) / log 3
  assert.deepEqual(shadowCounts(3, 1, 8), [1, 3, 8, 21, 55, 144, 377, 987, 2584]);
  const c = shadowCounts(3, 1, 12); near(Math.log(c[12] / c[11]) / Math.log(3), Math.log((3 + Math.sqrt(5)) / 2) / Math.log(3), 1e-6);
  for (const [p, q] of [[3, 1], [5, 2], [4, 3], [7, 1]]) assert.deepEqual(shadowCounts(p, q, 9), shadowCounts(q, p, 9));
  // multiplicities add up to all the words, and the values are the sums Σ d_k 3^(n−k)
  const level = shadowLevels(5, 2, 7)[7]; assert.equal(level.counts.reduce((a, b) => a + b, 0), 3 ** 7);
  for (let i = 1; i < level.values.length; i++) assert.ok(level.values[i] > level.values[i - 1]);
  assert.equal(level.values.at(-1), 5 * (3 ** 7 - 1) / 2);
});
test('Kenyon: for u = p/q in lowest terms, two words give the same piece unless 3 divides p + q', () => {
  let checked = 0;
  for (let q = 1; q <= 7; q++) for (let p = 0; p <= 14; p++) {
    const [a, b] = lowestTerms(p, q); if (a !== p || b !== q) continue;
    assert.equal(shadowCounts(p, q, 10)[10] === 3 ** 10, kenyonSeparated(p, q), `u = ${p}/${q}`); checked++;
  }
  assert.ok(checked > 60);
});
test('the length of a shadow: the pieces of each level cover it, and the cover falls toward 1/q or toward 0', () => {
  near(shadowCover(2, 1, 8), 1, 1e-12); near(shadowCover(1, 2, 8), .5, 1e-12);   // digits 0, 1, 2: the whole interval
  // 3 divides p + q: the length is 1/q (Głąb and Kula, 2025). The cover stays above it and comes down toward it.
  for (const [p, q] of [[5, 1], [4, 5], [7, 2], [1, 5], [8, 1], [5, 4]]) {
    const cover = [6, 9, 12].map(n => shadowCover(p, q, n));
    assert.ok(kenyonSeparated(p, q) && cover[0] > cover[1] && cover[1] > cover[2] && cover[2] > 1 / q && cover[2] < 2 / q, `u = ${p}/${q}: ${cover}`);
  }
  near(shadowCover(1, 5, 12), shadowCover(4, 5, 12), 1e-12);
  // 3 does not divide p + q: the dimension is below 1, so the cover goes to 0
  for (const [p, q] of [[1, 1], [3, 1], [5, 2]]) assert.ok(!kenyonSeparated(p, q) && shadowCover(p, q, 12) < .82 * shadowCover(p, q, 9) && shadowCover(p, q, 9) < .82 * shadowCover(p, q, 6));
  assert.ok(shadowCover(1, 1, 12) < .01);
});
test('the pieces of a shadow for any real u', () => {
  const u = Math.SQRT2, pieces = shadowPieces(u, 6); assert.equal(pieces.length, 3 ** 6);
  near(Math.max(...pieces) + shadowWidth(u) * 3 ** -6, shadowWidth(u), 1e-12); assert.equal(Math.min(...pieces), 0);
  // an irrational u keeps all the pieces apart
  assert.equal(new Set([...pieces].map(x => x.toFixed(12))).size, 3 ** 6);
  // a rational u agrees with the exact integers
  const exact = shadowLevels(5, 2, 6)[6], float = [...new Set([...shadowPieces(2.5, 6)].map(x => Math.round(x * 2 * 3 ** 6)))].sort((a, b) => a - b);
  assert.deepEqual(float, [...exact.values]);
});
test('for λ = 2/3 the closest pieces at level n are exactly 3⁻ⁿ apart', () => {
  const exact = minGapsRational(2, 3, 20), float = minGaps(2 / 3, 20);
  exact.forEach((g, k) => { assert.equal(g.whole, 1); near(g.gap * 3 ** g.n, 1, 1e-12); near(float[k].gap / g.gap, 1, 1e-4); });
  assert.equal(minGapsRational(7, 10, 30).length, 15);   // stops while 10ⁿ is still an exact double
});
test('2ⁿ points in [0, 1] cannot all stay 2⁻ⁿ apart, and the gaps shrink from level to level', () => {
  for (const lambda of [.55, .7, Math.SQRT1_2, .85]) {
    const gaps = minGaps(lambda, 16);
    gaps.forEach((g, k) => { assert.ok(g.gap <= 1 / (2 ** g.n - 1) + 1e-15); if (k) assert.ok(g.gap <= gaps[k - 1].gap + 1e-15); assert.ok(g.gap > 1e-13); });
  }
  near(minGaps(.7, 1)[0].gap, .3, 1e-12);
});
test('at a Pisot value two words meet, and the points that differ stay about λⁿ apart (Garsia)', () => {
  const gaps = minGapsExact(units.golden.reduce, 18);
  assert.ok(gaps[0].gap > 0 && gaps[1].gap > 0); for (const g of gaps.slice(2)) assert.equal(g.gap, 0);
  for (const g of gaps) { const ratio = g.distinct / golden ** g.n; assert.ok(ratio > .3 && ratio < 1.01, `level ${g.n}: ${ratio}`); }
  assert.equal(minGapsExact(units.plastic.reduce, 6).findIndex(g => g.gap === 0), 3);   // 1 = λ² + λ³ first appears with four terms
});
test('the fat gasket: thresholds, golden gaskets and their piece counts (Broomhead, Montaldi, Sidorov)', () => {
  near(ZERO_AREA_BELOW, .57735, 1e-5); near(INTERIOR_FROM, .6478, 5e-5); near(INTERIOR_FROM ** 3 - INTERIOR_FROM ** 2 + INTERIOR_FROM, .5, 1e-12);
  // the table of dimensions printed in the paper
  near(goldenGasketDimension(2).dimension, 1.93063, 1.5e-5); near(goldenGasketDimension(3).dimension, 1.73219, 1.5e-5); near(goldenGasketDimension(4).dimension, 1.65411, 1.5e-5);
  near(goldenGasketDimension(2).tau, 2 / Math.sqrt(3) * Math.cos(7 * Math.PI / 18), 1e-12);
  // counted exactly, the pieces obey N(n+m+1) = 3N(n+m) − 3N(n)
  for (const m of [2, 3]) { const c = gasketPieceCounts(m, 9); assert.deepEqual(c.slice(0, m + 1), Array.from({length: m + 1}, (_, n) => 3 ** n)); for (let n = 0; n + m + 1 <= 9; n++) assert.equal(c[n + m + 1], 3 * c[n + m] - 3 * c[n]); }
  // and their growth rate approaches 1/τ
  const c = gasketPieceCounts(2, 11); near(c[11] / c[10], 1 / goldenGasketDimension(2).tau, 2e-3);
  assert.equal(exactLevels(units.golden.reduce, TRIANGLE, 3)[3].filter(q => q.count === 2).length, 3);   // 100 = 011, 200 = 022, 211 = 122
});
test('the chaos game on the fat gasket: the classic gasket at ½, the whole triangle at ⅔', () => {
  const thin = fatGasketDensity(.5, {size: 128, samples: 4e5}), full = fatGasketDensity(2 / 3, {size: 128, samples: 4e5}), mid = fatGasketDensity(golden, {size: 128, samples: 4e5});
  assert.equal(thin.counts.reduce((a, b) => a + b, 0), 4e5);
  assert.ok(thin.reached < .45, `${thin.reached}`); assert.ok(full.reached > .97, `${full.reached}`); assert.ok(mid.reached > thin.reached && mid.reached < full.reached);
  // same seed, same picture
  assert.deepEqual(fatGasketDensity(.6, {size: 64, samples: 1e4}).counts, fatGasketDensity(.6, {size: 64, samples: 1e4}).counts);
});
