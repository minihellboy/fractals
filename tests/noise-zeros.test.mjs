// Unit tests of the chapter "The dust of zeros": exact values against enumeration of all walks, the closed forms,
// and the simulations of the page against theory, for the fixed seeds that the text quotes.
import test from 'node:test';
import assert from 'node:assert/strict';
import {coin, walk, zeros, u, uTable, tail, firstReturn, tailAsymptote, truncatedMean, expectedReturns, expectedReturnsSum,
  enumerate, boxCount, boxCurve, boxSlope, FIT, returnSampler, returnTimes, fractionAbove, tailSteps, gaps, longestShare,
  shares, shareSummary, SHARE, windowAt, countIn} from '../memory-lab/noise/engine-zeros.mjs';
import {logSlope} from '../memory-lab/noise/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const L = 1 << 16;

const binom = (n, k) => { let r = 1n; for (let i = 1n; i <= BigInt(k); i++) r = r * (BigInt(n) - BigInt(k) + i) / i; return r; };

test('u(m) = C(2m, m)/4^m, and u(m) ~ 1/√(πm)', () => {
  for (let m = 0; m <= 40; m++) near(u(m), Number(binom(2 * m, m)) / 4 ** m, 1e-15 * Math.max(1, u(m)), `m = ${m}`);
  const t = uTable(40); for (let m = 0; m <= 40; m++) near(t[m], u(m), 1e-16);
  near(u(50), 0.0795892373871788, 1e-15, 'u(50)');
  // the ratio tends to 1 from below, with the error about 1/(8m)
  for (const m of [10, 100, 1000, 10000]) { const r = u(m) / tailAsymptote(m); assert.ok(r < 1 && 1 - r < 1 / (7 * m), `m = ${m}: ${r}`); }
  // the numbers of the text: about 8 % still away after 100 steps, 0.8 % after 10,000
  assert.equal((100 * tail(50)).toFixed(0), '8'); assert.equal((100 * tail(5000)).toFixed(1), '0.8');
});

test('P(T > 2n) = u(n) and the expected number of returns, against all 2^L walks', () => {
  for (let L = 1; L <= 20; L++) {
    const {walks, away, returns} = enumerate(L);
    near(away / walks, u(Math.floor(L / 2)), 1e-15, `no return in ${L} steps`);
    near(returns / walks, expectedReturns(L), 1e-12, `mean returns in ${L} steps`);
  }
  // first returns: P(T = 2m) = P(T > 2m − 2) − P(T > 2m) by enumeration, and the formula u(m)/(2m − 1)
  for (let m = 1; m <= 10; m++) {
    const a = enumerate(2 * m - 2), b = enumerate(2 * m);
    near(a.away / a.walks - b.away / b.walks, firstReturn(m), 1e-15, `f(${m})`);
    near(firstReturn(m), u(m - 1) - u(m), 1e-15);
  }
});

test('the closed forms: Σ u(m) = (2M + 1) u(M) − 1, the truncated mean grows like 4√(N/π)', () => {
  for (const L of [2, 3, 10, 101, 1000, 65536]) near(expectedReturns(L), expectedReturnsSum(L), 1e-9 * expectedReturns(L), `L = ${L}`);
  assert.equal(expectedReturns(65536).toFixed(1), '203.3');
  near(expectedReturns(65536), Math.sqrt(2 * 65536 / Math.PI), 1.01, '≈ √(2L/π)');
  for (const N of [1, 2, 5, 100, 4096]) near(truncatedMean(N), 2 * (2 * N - 1) * u(N - 1), 1e-9 * truncatedMean(N), `N = ${N}`);
  // no limit: each factor 4 in N roughly doubles the mean
  let last = truncatedMean(16);
  for (let N = 64; N <= 1 << 20; N *= 4) { const m = truncatedMean(N); near(m / last, 2, .05, `N = ${N}`); near(m / (4 * Math.sqrt(N / Math.PI)), 1, .02); last = m; }
});

test('the walk: fair ±1 steps from a seed, zeros only at even steps', () => {
  assert.deepEqual(walk(1000, 5), walk(1000, 5));
  assert.notDeepEqual(walk(1000, 5), walk(1000, 6));
  const s = walk(L, 4);
  for (let t = 1; t <= L; t++) assert.equal(Math.abs(s[t] - s[t - 1]), 1);
  const z = zeros(s); for (const t of z) assert.equal(t % 2, 0);
  // the coin is fair: 2^20 flips
  const c = coin(3); let sum = 0; for (let i = 0; i < 1 << 20; i++) sum += c();
  assert.ok(Math.abs(sum) < 4 * Math.sqrt(1 << 20));
  // the counts of the text and the figure
  assert.equal(zeros(walk(L, 7)).length, 8, 'seed 7 returns only 8 times');
  assert.equal(zeros(walk(L, 4)).length, 354);
});

test('box counting: N(1) = N(2) = the number of zeros, and the slopes on fixed seeds', () => {
  const z = zeros(walk(L, 4)), rows = boxCurve(z, L);
  assert.equal(rows.length, 17); assert.equal(rows[0].count, z.length); assert.equal(rows[1].count, z.length); assert.equal(rows.at(-1).count, 1);
  // a brute-force count for one size
  const b = 512, boxes = new Set(z.map(t => Math.floor((t - 1) / b))); assert.equal(boxCount(z, b), boxes.size);
  near(boxSlope(rows), -.506, .001, 'seed 4');
  // the steps of the text: b = 4,096 → 512 → 64 → 8, the count roughly triples
  const at = k => rows[k].count;
  for (const [k1, k2] of [[12, 9], [9, 6], [6, 3]]) { const r = at(k2) / at(k1); assert.ok(r > 2.3 && r < 3.2, `${2 ** k1} → ${2 ** k2}: ${r}`); }
  // most walks give a slope between −0.6 and −0.4; the mean count of 200 walks gives a slope close to −0.5
  const acc = new Float64Array(17); let inside = 0;
  for (let seed = 1; seed <= 200; seed++) {
    const r = boxCurve(zeros(walk(L, seed)), L); r.forEach((q, i) => { acc[i] += q.count; });
    const s = boxSlope(r); if (s >= -.6 && s <= -.4) inside++;
  }
  assert.ok(inside >= 150, `${inside} of 200 slopes in [−0.6, −0.4]`);
  const mean = [...acc].map((c, i) => ({b: 2 ** i, delta: 2 ** i / L, count: c / 200}));
  near(boxSlope(mean), -.5, .02, 'slope of the mean of 200 walks');
  assert.equal(boxSlope(mean).toFixed(3), '-0.507');
  // the fit uses the boxes of 8 … 4,096 steps
  assert.deepEqual(FIT, [8, 4096]);
  near(boxSlope(rows), logSlope(rows.slice(3, 13).map(q => q.delta), rows.slice(3, 13).map(q => q.count)), 1e-12);
});

test('simulated first return times follow P(T > 2n) = u(n)', () => {
  const cap = 16384, n = 100000, ts = returnTimes(n, 1, cap);
  for (const t of ts) assert.ok(t === Infinity || (t % 2 === 0 && t >= 2 && t <= cap));
  for (const k of tailSteps(cap)) {
    const p = u(k / 2), se = Math.sqrt(p * (1 - p) / n);
    near(fractionAbove(ts, k), p, 4 * se, `P(T > ${k})`);
  }
  near(fractionAbove(ts, 1), 1, 0); near(fractionAbove(ts, 2), .5, .005);
  // the sampler of the figure gives the same times as the batch
  const next = returnSampler(1, cap); for (let i = 0; i < 50; i++) assert.equal(next(), ts[i]);
  assert.deepEqual(tailSteps(64), [2, 4, 6, 8, 12, 16, 22, 32, 46, 64]);
});

test('gaps: they fill the run, and the shares of the longest gap quoted in the text', () => {
  for (const seed of [1, 2, 3, 7]) {
    const z = zeros(walk(SHARE.L, seed)), g = gaps(z, SHARE.L);
    assert.equal(g.list.reduce((s, [a, b]) => s + b - a, 0), SHARE.L);
    assert.equal(g.list.length, z.filter(t => t < SHARE.L).length + 1);
    for (const [a, b] of g.list) assert.ok(g.longest[1] - g.longest[0] >= b - a);
  }
  assert.deepEqual([1, 2, 3].map(s => Math.round(100 * longestShare(SHARE.L, s))), [57, 83, 31]);
  const xs = shares(), {mean, aboveHalf} = shareSummary(xs);
  assert.equal(xs.length, 1000);
  assert.equal(Math.round(100 * mean), 62); assert.equal(Math.round(100 * aboveHalf), 63);
  // a walk with no return has one gap: the whole run
  assert.deepEqual(gaps([], 10), {list: [[0, 10]], longest: [0, 10], share: 1});
});

test('the zoom windows centre on the nearest zero and stay inside', () => {
  const z = zeros(walk(L, 4));
  for (const at of [0, 1000, 20000, 40000, 65536]) {
    const w = windowAt(z, at, 8192, 0, L);
    assert.equal(w.to - w.from, 8192); assert.ok(w.from >= 0 && w.to <= L);
    assert.ok(z.includes(w.centre));
    for (const t of z) assert.ok(Math.abs(t - at) >= Math.abs(w.centre - at));
    const v = windowAt(z, w.from + 4096, 1024, w.from, w.to);
    assert.ok(v.from >= w.from && v.to <= w.to && countIn(z, v.from, v.to) >= 1);
  }
  assert.equal(countIn([2, 4, 6], 2, 6), 2);
});
