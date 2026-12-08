import test from 'node:test';
import assert from 'node:assert/strict';
import {DIGITS, EDGES, LAW, LOG2, N_MAX, frac, leadingDigit, digitAt, KINDS, makeData, positions, digitCounts, sharesOf, largestGap,
  uniformShares, uniformSignificandCdf, normalShares, modelShares, sampleCurve, modelCurve} from '../memory-lab/scaling/engine-benford.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);
const firstDigitOfPowerOf2 = n => Number((1n << BigInt(n)).toString()[0]);

test('the law: log₁₀(1 + 1/d), the nine sector lengths of the wheel, adds up to 1', () => {
  // the values that MathWorld lists for d = 1, …, 9
  const listed = [0.30103, 0.176091, 0.124939, 0.09691, 0.0791812, 0.0669468, 0.0579919, 0.0511525, 0.0457575];
  LAW.forEach((p, i) => { near(p, listed[i], 6e-7, `P(D = ${i + 1})`); near(p, EDGES[i + 1] - EDGES[i], 1e-15, 'sector length'); });
  near(LAW.reduce((a, b) => a + b, 0), 1, 1e-15);
  assert.equal(EDGES[0], 0); assert.equal(EDGES[9], 1); near(LOG2, LAW[0], 0);
  // Berger and Hill: the two smallest digits together have close to 50 percent, the two largest less than 10 percent
  assert.ok(LAW[0] + LAW[1] > .47 && LAW[0] + LAW[1] < .5); assert.ok(LAW[7] + LAW[8] < .1);
});

test('the digit of a point of the wheel is the digit of the number', () => {
  for (const d of DIGITS) { assert.equal(digitAt(EDGES[d - 1]), d); assert.equal(digitAt(EDGES[d] - 1e-12), d); }
  for (const x of [1, 2, 9.99, 10, 0.0314, 314, 2019, 0.02019, Math.SQRT2, 1 / Math.PI, Math.exp(Math.PI), 7e-300, 9.999999999999998, 1e21]) {
    const d = leadingDigit(x); assert.equal(Number(String(x.toExponential(20))[0]), d);
    if (Math.abs(frac(Math.log10(x)) - EDGES[d - 1]) > 1e-12) assert.equal(digitAt(frac(Math.log10(x))), d, `x = ${x}`);
  }
  // the examples of Berger and Hill: D₁(√2) = 1, D₁(1/π) = 3, D₁(e^π) = 2
  assert.equal(leadingDigit(Math.SQRT2), 1); assert.equal(leadingDigit(1 / Math.PI), 3); assert.equal(leadingDigit(Math.exp(Math.PI)), 2);
});

test('a change of units by a turns every point of the wheel by log₁₀ a', () => {
  const {logs} = makeData('lognormal');
  for (const a of [2, 2.54, 0.4536, 1000, 7.3e-5]) {
    const s = Math.log10(a), turned = positions(logs, s, 500), first = positions(logs, 0, 500);
    for (let i = 0; i < 500; i++) {
      const gap = frac(turned[i] - first[i] - s + .5) - .5; near(gap, 0, 1e-12);
      // and the digit read from the wheel is the digit of a·x, away from the sector ends
      const x = 10 ** logs[i] * a, u = turned[i];
      if (EDGES.every(e => Math.abs(u - e) > 1e-9)) assert.equal(digitAt(u), leadingDigit(x));
    }
  }
  // a factor 10 is a whole turn and changes nothing
  assert.deepEqual(digitCounts(logs, 0), digitCounts(logs, 1));
});

test('the powers of 2: the wheel agrees with exact integers for n ≤ 3000, and with OEIS A008952', () => {
  const {logs} = makeData('powers');
  for (let n = 1; n <= 3000; n++) assert.equal(digitAt(frac(logs[n - 1])), firstDigitOfPowerOf2(n), `2^${n}`);
  // A008952 from n = 0: 1, 2, 4, 8, 1, 3, 6, 1, 2, 5, …
  const oeis = [1, 2, 4, 8, 1, 3, 6, 1, 2, 5, 1, 2, 4, 8, 1, 3, 6, 1, 2, 5, 1, 2, 4, 8, 1, 3, 6, 1, 2, 5, 1, 2, 4, 8, 1, 3, 6, 1, 2, 5, 1, 2, 4, 8, 1, 3, 7, 1, 2, 5, 1, 2, 4, 9, 1, 3, 7, 1, 2, 5];
  oeis.forEach((d, n) => assert.equal(digitAt(frac(n * LOG2)), d, `2^${n}`));
});

test('the first million powers of 2 give the counts that OEIS A008952 reports', () => {
  // Wilson's comment in A008952: in the first 1,000,000 terms (n = 0, …, 999,999), 1 appears 301030 times, 2 176093, …
  const reported = [301030, 176093, 124937, 96911, 79182, 66947, 57990, 51154, 45756], counts = new Array(9).fill(0);
  for (let n = 0; n < 1e6; n++) counts[digitAt(frac(n * LOG2)) - 1]++;
  assert.deepEqual(counts, reported);
  // and they are close to the law (Weyl's theorem gives only the limit)
  counts.forEach((c, i) => near(c / 1e6, LAW[i], 2e-5));
});

test('a uniform number has no scale-invariant digits: 1/9 and 5/9 (Berger and Hill)', () => {
  // U uniform on [0, 1]: P(S(U) ≤ 2) = 1/9 but P(S(2U) ≤ 2) = 5/9; and P(D₁ = 1) = 1/9 < 11/27 = P(D₁(3U/2) = 1)
  near(uniformSignificandCdf(0, 1, 2), 1 / 9, 1e-15); near(uniformSignificandCdf(0, 2, 2), 5 / 9, 1e-15);
  near(uniformShares(0, 1)[0], 1 / 9, 1e-15); near(uniformShares(0, 1.5)[0], 11 / 27, 1e-15);
  // the figure's even spread from 0 to 10^6 has the same digits as U, since 10^6 is a whole number of turns
  uniformShares(0, 1e6).forEach((p, i) => near(p, uniformShares(0, 1)[i], 1e-14));
  uniformShares(0, 1e6).forEach(p => near(p, 1 / 9, 1e-14));
  near(modelShares('uniform', LOG2)[0], 5 / 9, 1e-14, 'a = 2');
  for (const [lo, hi] of [[0, 1], [3, 7], [120, 190], [0.02, 55]]) near(uniformShares(lo, hi).reduce((a, b) => a + b, 0), 1, 1e-13);
});

test('no uniform distribution on [a, b] with a ≥ 0 comes within 0.134 of the law (Berger and Hill, a test, not a proof)', () => {
  const ts = grid(1, 10, 3000);
  for (const [lo, hi] of [[0, 1], [0, 3.7], [0, 1e6], [1, 10], [1, 1e6], [2, 2e9], [0.5, 7], [13, 17000]]) {
    const worst = Math.max(...ts.map(t => Math.abs(uniformSignificandCdf(lo, hi, t) - Math.log10(t))));
    assert.ok(worst >= .1339, `[${lo}, ${hi}]: ${worst}`);
  }
});

test('the narrow interval: every number from 120 to 190 starts with 1; after × 2 the digits are 2 and 3', () => {
  assert.deepEqual(uniformShares(120, 190), [1, 0, 0, 0, 0, 0, 0, 0, 0]);
  const two = modelShares('narrow', LOG2);
  near(two[1], 60 / 140, 1e-14); near(two[2], 80 / 140, 1e-14);
  const {logs} = makeData('narrow');
  assert.deepEqual(digitCounts(logs, 0), [N_MAX, 0, 0, 0, 0, 0, 0, 0, 0]);
});

test('log₁₀ x normal with standard deviation 1: within 2·10⁻⁹ of the law for every change of units', () => {
  for (const mu of grid(0, 1, 40)) normalShares(mu, 1).forEach((p, i) => near(p, LAW[i], 2e-9, `mu = ${mu}, d = ${i + 1}`));
  // Berger and Hill: for mean 0 and sd 1, max |P(⟨X⟩ ≤ s) − s| < 8.516·10⁻¹⁰; the first term is e^{−2π²}/π
  const dev = s => Math.sin(2 * Math.PI * s) / Math.PI * Math.exp(-2 * Math.PI ** 2);
  const worst = Math.max(...grid(0, 1, 1000).map(dev)); assert.ok(worst < 8.516e-10 && worst > 8.5e-10);
  // the series agrees with a direct integral of the normal density
  for (const [mu, sd] of [[0.3, 0.2], [0, 0.05], [3.4, 0.4]]) {
    const shares = normalShares(mu, sd), direct = new Array(9).fill(0), h = sd / 400;
    for (let y = mu - 12 * sd; y < mu + 12 * sd; y += h) {
      const m = y + h / 2, w = Math.exp(-((m - mu) ** 2) / (2 * sd * sd)) / (sd * Math.sqrt(2 * Math.PI)) * h;
      direct[digitAt(frac(m)) - 1] += w;
    }
    shares.forEach((p, i) => near(p, direct[i], 3e-3, `mu = ${mu}, sd = ${sd}, d = ${i + 1}`));
  }
  // a narrow normal is far from the law: sd 0.03 around log₁₀ 7 puts almost everything on the digits 5 to 8
  const tight = normalShares(Math.log10(7), .03); assert.ok(tight[0] < 1e-6 && tight[4] + tight[5] + tight[6] + tight[7] > .99);
});

test('the samples: a fixed seed gives fixed data; large samples of the spread data lie near the law', () => {
  for (const kind of Object.keys(KINDS)) {
    const a = makeData(kind), b = makeData(kind);
    assert.deepEqual([...a.logs], [...b.logs]); assert.equal(a.logs.length, N_MAX);
    for (const r of a.radii) assert.ok(r >= 0 && r < 1);
  }
  const {logs} = makeData('lognormal');
  for (const s of [0, .2, .55, .9]) assert.ok(largestGap(sharesOf(digitCounts(logs, s))) < .025, `shift ${s}`);
  // the sample spreads over about six decades: from 10^0 to 10^6 for 99.7% of the numbers
  const inside = [...logs].filter(l => l > 0 && l < 6).length / N_MAX; assert.ok(inside > .99);
  const even = makeData('uniform').logs; assert.ok(Math.abs(sharesOf(digitCounts(even, 0))[0] - 1 / 9) < .02);
});

test('the curves of the share of digit 1 against the change of units', () => {
  const law = modelCurve('lognormal'); for (const [, p] of law) near(p, LAW[0], 2e-9);
  const narrow = modelCurve('narrow', 1, 100);
  assert.equal(narrow[0][1], 1); assert.ok(Math.min(...narrow.map(p => p[1])) === 0, 'the narrow data leave the sector of 1 for some units');
  const {logs} = makeData('powers'), curve = sampleCurve(logs, 1000, 1, 50);
  near(curve[0][1], digitCounts(logs, 0, 1000)[0] / 1000, 1e-15);
  for (const [s, p] of curve) near(p, sharesOf(digitCounts(logs, s, 1000))[0], 1e-15, `s = ${s}`);
});

test('one number on the wheel: x = S·10^k, u = log₁₀ S, d = first digit', async () => {
  const {onWheel} = await import('../memory-lab/scaling/engine-benford.mjs');
  for (const [x, k, d] of [[1, 0, 1], [2, 0, 2], [20, 1, 2], [200, 2, 2], [9.5, 0, 9], [999.9, 2, 9], [1000, 3, 1], [0.0417, -2, 4], [3841.2, 3, 3]]) {
    const w = onWheel(x); assert.equal(w.k, k, `k of ${x}`); assert.equal(w.d, d, `d of ${x}`);
    assert.ok(w.u >= 0 && w.u < 1); near(w.k + w.u, Math.log10(x), 1e-12, `log of ${x}`);
    if (EDGES.every(e => Math.abs(w.u - e) > 1e-12)) assert.equal(digitAt(w.u), d, `sector of ${x}`);
  }
  // 2, 20 and 200 sit at the same position u = log₁₀ 2
  for (const x of [2, 20, 200]) near(onWheel(x).u, LOG2, 1e-15);
});

test('the powers of 2 from BigInt: exact strings, first digits, and the million counts of A008952', async () => {
  const {powerOf2, firstDigitsOfPowersOf2, A008952_MILLION} = await import('../memory-lab/scaling/engine-benford.mjs');
  assert.equal(powerOf2(0), '1'); assert.equal(powerOf2(10), '1024'); assert.equal(powerOf2(57), '144115188075855872');
  assert.equal(powerOf2(100), '1267650600228229401496703205376'); assert.equal(powerOf2(1000).length, 302);
  const digits = firstDigitsOfPowersOf2(3001);
  for (let n = 0; n <= 3000; n++) { assert.equal(digits[n], Number(powerOf2(n)[0])); assert.equal(digits[n], digitAt(frac(n * LOG2)), `2^${n}`); }
  assert.deepEqual([...digits.slice(0, 10)], [1, 2, 4, 8, 1, 3, 6, 1, 2, 5]);
  assert.equal(A008952_MILLION.reduce((a, b) => a + b, 0), 1e6);
  // ten doublings move the position by log₁₀ 1024 − 3 = 0.0103 of a turn, so a row of the strip walks round the wheel in about 97 columns
  near(10 * LOG2 - 3, 0.0103, 1e-6);
});
