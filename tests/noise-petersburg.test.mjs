import test from 'node:test';
import assert from 'node:assert/strict';
import {payout, probability, contribution, tosses, games, median, records, below, atLeast, MEDIAN, cappedTerms, cappedExpectation,
  cappedByEnumeration, logGrid, run, study, runStudy, seedList, quantile, meansAt, ratioAt, priceTable, N_MAX, GAMES, PRICE, MEANS, RATIO} from '../memory-lab/noise/engine-petersburg.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

test('the convention: the first head at toss J pays 2^J, with P(J = j) = 2^−j, and every term of the expectation is 1', () => {
  assert.equal(payout(1), 2); assert.equal(payout(2), 4); assert.equal(payout(10), 1024);
  let p = 0; for (let j = 1; j <= 60; j++) { assert.equal(contribution(j), 1); p += probability(j); }
  near(p, 1, 1e-15, 'the probabilities add up to 1');
});

test('the coin: J from the leading zeros of 32 random bits has P(J = j) = 2^−j, also beyond 32 tosses', () => {
  // a generator that returns given numbers: 0.5 is the bits 1000…, so heads at once; 0 is 32 tails
  const fixed = values => { let i = 0; return () => values[i++]; };
  assert.equal(tosses(fixed([.5])), 1); assert.equal(tosses(fixed([.25])), 2); assert.equal(tosses(fixed([.75])), 1);
  assert.equal(tosses(fixed([2 ** -32])), 32); assert.equal(tosses(fixed([0, .5])), 33); assert.equal(tosses(fixed([0, 0, .125])), 67);
  // frequencies over a million games against 2^−j: within four standard deviations
  const random = seededRandom(7), n = 1e6, count = new Array(40).fill(0);
  for (let i = 0; i < n; i++) count[Math.min(39, tosses(random))]++;
  for (let j = 1; j <= 12; j++) { const p = 2 ** -j; near(count[j] / n, p, 4 * Math.sqrt(p * (1 - p) / n), `P(J = ${j})`); }
  // three games in four pay 2 or 4
  near((count[1] + count[2]) / n, .75, 4 * Math.sqrt(.75 * .25 / n), 'P(Y ≤ 4)');
});

test('the distribution of Y: P(Y ≤ 2) = 1/2, P(Y ≥ 4) = 1/2, P(Y ≤ 4) = 3/4, P(Y ≥ 2^j) = 2^−(j−1), so the median is 2 to 4', () => {
  assert.equal(below(2), .5); assert.equal(atLeast(4), .5); assert.equal(below(4), .75); assert.equal(below(1.9), 0); assert.equal(atLeast(2), 1);
  for (let j = 1; j <= 40; j++) { assert.equal(atLeast(2 ** j), 2 ** -(j - 1)); assert.equal(atLeast(2 ** j) * 2 ** j, 2); assert.equal(below(2 ** j), 1 - 2 ** -j); }
  assert.equal(atLeast(3), .5); assert.equal(below(3), .5);
  // every value of [2, 4] is a median: P(Y ≤ y) ≥ 1/2 and P(Y ≥ y) ≥ 1/2
  for (const y of [2, 2.5, 3, 4]) assert.ok(below(y) >= .5 && atLeast(y) >= .5, `median ${y}`);
  for (const y of [1.99, 4.01]) assert.ok(!(below(y) >= .5 && atLeast(y) >= .5), `not a median ${y}`);
  assert.equal(MEDIAN, 2);
  assert.equal(median([2, 2, 4, 8]), 2); assert.equal(median([2, 4, 8]), 4); assert.equal(median([4]), 4);
});

test('the capped expectation E[min(Y, 2^m)] = m + 1, as a sum of m + 1 terms 1 and by enumeration of all 2^m toss sequences', () => {
  for (let m = 1; m <= 60; m++) {
    const terms = cappedTerms(m);
    assert.equal(terms.length, m + 1); assert.ok(terms.every(t => t.part === 1));
    assert.equal(terms.at(-1).tail, true); assert.equal(terms.at(-1).pay, 2 ** m);
    near(terms.reduce((s, t) => s + t.p, 0), 1, 1e-15, `probabilities, m = ${m}`);
    assert.equal(cappedExpectation(m), m + 1);
  }
  for (let m = 1; m <= 16; m++) assert.equal(cappedByEnumeration(m), BigInt(m + 1) * 2n ** BigInt(m), `m = ${m}`);
  // the numbers in the text: a bank of 2^30 (about a billion) makes the game worth 31
  assert.equal(cappedExpectation(30), 31); assert.equal(2 ** 30, 1073741824);
  // the expectation is linear in m: each doubling of the bank adds 1
  for (let m = 1; m < 30; m++) assert.equal(cappedExpectation(m + 1) - cappedExpectation(m), 1);
});

test('the capped expectation by simulation: the mean of min(Y, 2^m) over 10^6 games is near m + 1', () => {
  for (const m of [3, 10]) {
    const {pays} = games(1e6, 100 + m);
    let s = 0, s2 = 0; for (const y of pays) { const c = Math.min(y, 2 ** m); s += c; s2 += c * c; }
    const mean = s / 1e6, sd = Math.sqrt(s2 / 1e6 - mean ** 2);
    near(mean, m + 1, 4 * sd / 1e3, `m = ${m}`);
  }
});

test('the first figure: 200 games of seed 2, their median, mean and records', () => {
  const {js, pays} = games(GAMES, 2);
  assert.equal(pays.length, 200);
  for (let i = 0; i < 200; i++) assert.equal(pays[i], 2 ** js[i]);
  assert.ok([2, 4].includes(median(pays)), 'the median of the sample is 2 or 4');
  for (let s = 1; s <= 40; s++) assert.ok([2, 4].includes(median(games(200, s).pays)), `seed ${s}: median 2 or 4`);
  const rec = records(pays);
  assert.equal(rec[0], 0);
  for (let k = 1; k < rec.length; k++) assert.ok(pays[rec[k]] > Math.max(...pays.subarray(0, rec[k])));
  const mean = pays.reduce((a, b) => a + b, 0) / 200;
  assert.ok(mean > 2 * median(pays), 'the mean is far above the median');
  // same seed, same games
  assert.deepEqual(games(200, 2).pays, pays);
});

test('the grid of a run: even on a log scale, with the marks, ending at n', () => {
  const g = logGrid(N_MAX, 48);
  assert.equal(g[0], 1); assert.equal(g.at(-1), N_MAX);
  for (let i = 1; i < g.length; i++) assert.ok(g[i] > g[i - 1]);
  const p = logGrid(1e5, 12, PRICE.sizes);
  for (const n of PRICE.sizes) assert.ok(p.includes(n));
  assert.equal(p.at(-1), 1e5);
});

test('a run in slices gives the same means as a run in one piece, and the means agree with a direct sum', () => {
  const grid = logGrid(5000, 8);
  const a = run(9, grid); while (!a.play(37));
  const b = run(9, grid); b.play();
  assert.deepEqual(a.means, b.means); assert.deepEqual(a.records, b.records);
  const {pays} = games(5000, 9);
  let s = 0, g = 0;
  for (let n = 1; n <= 5000; n++) { s += pays[n - 1]; if (grid[g] === n) near(a.means[g++], s / n, 1e-12 * s / n, `n = ${n}`); }
  // records: the mean just before and just after
  for (const r of a.records) { assert.equal(r.pay, pays[r.n - 1]); const before = pays.subarray(0, r.n - 1).reduce((x, y) => x + y, 0); if (r.n > 1) near(r.before, before / (r.n - 1), 1e-9); near(r.after, (before + r.pay) / r.n, 1e-9); }
  // the generator form ends with the same runs
  const it = study([9, 10], grid, 100); let step; do step = it.next(); while (!step.done);
  assert.deepEqual(step.value[0].means, a.means);
});

test('the running mean grows like log₂ n: the median of 24 seeded runs at n = 2^20 is 22.84, and log₂ n = 20', () => {
  const grid = logGrid(N_MAX, 48), runs = runStudy(seedList(MEANS.first, 24), grid), last = grid.length - 1;
  assert.equal(Math.log2(grid[last]), 20);
  const m = median(meansAt(runs, last));
  near(m, 22.84, .005, 'the median quoted in the text');
  // for the fixed seeds, the median of the runs stays between 0 and 5 above log₂ n from n = 2^10 on
  for (let g = 0; g <= last; g++) if (grid[g] >= 1024) { const d = median(meansAt(runs, g)) - Math.log2(grid[g]); assert.ok(d > 0 && d < 5, `n = ${grid[g]}: offset ${d}`); }
  // and its growth from 2^10 to 2^20 is close to 10, the growth of log₂ n
  const g10 = grid.indexOf(1024);
  near(m - median(meansAt(runs, g10)), 10, 2, 'growth over ten doublings');
  // a single run jumps: run 1 has a record of 2^23 at game 378,999
  assert.ok(runs[0].records.some(r => r.pay === 2 ** 23 && r.n === 378999));
});

test('Feller: the ratio S_n / (n log₂ n) of 64 seeded runs; at n = 2^20 the median is 1.17 and the middle 80% spans 0.99 to 1.81', () => {
  const grid = logGrid(N_MAX, 24), runs = runStudy(seedList(RATIO.first, RATIO.runs), grid), last = grid.length - 1;
  const [q10, q50, q90] = ratioAt(runs, grid, last);
  near(q10, .99, .005); near(q50, 1.17, .005); near(q90, 1.81, .005);
  // the band narrows from n = 16 to n = 2^20
  const [a10, , a90] = ratioAt(runs, grid, grid.indexOf(16));
  assert.ok(a90 - a10 > 3 * (q90 - q10));
  // the median moves towards 1
  assert.ok(ratioAt(runs, grid, grid.indexOf(1024))[1] > q50 && q50 > 1);
  assert.equal(quantile([1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .1), 1); assert.equal(quantile([1, 2, 3, 4, 5, 6, 7, 8, 9, 10], .9), 9);
});

test('the price table: 200 seeded runs; the median mean payout is about 3 above the fee log₂ n, and most runs end ahead', () => {
  const grid = logGrid(1e5, 12, PRICE.sizes), runs = runStudy(seedList(PRICE.first, PRICE.runs), grid);
  const rows = priceTable(runs, grid, PRICE.sizes);
  for (const r of rows) {
    near(r.fee, Math.log2(r.n), 1e-12);
    const d = r.median - r.fee;
    assert.ok(d > 2.6 && d < 3.4, `n = ${r.n}: the median is ${d} above the fee`);
    assert.ok(r.ahead > .7, `n = ${r.n}: ${r.ahead} of the runs end ahead`);
    // ratio towards 1
  }
  assert.ok(rows.at(-1).median / rows.at(-1).fee < rows[0].median / rows[0].fee);
  near(rows[0].median, 6, 1e-12); near(rows.at(-1).median, 19.6241, 1e-3);
  // shifting the fee by +3 brings the share of runs ahead right across 50%
  const shifted = priceTable(runs, grid, PRICE.sizes, 3);
  for (const r of shifted) { near(r.fee, Math.log2(r.n) + 3, 1e-12); assert.ok(r.ahead >= .45 && r.ahead <= .58, `offset +3 at n = ${r.n}: ${r.ahead}`); }
  const high = priceTable(runs, grid, PRICE.sizes, 6);
  high.forEach((r, i) => {
    near(r.fee, Math.log2(r.n) + 6, 1e-12);
    assert.ok(r.ahead > .2 && r.ahead < .4 && r.ahead < shifted[i].ahead, `offset +6 at n = ${r.n}: ${r.ahead}`);
  });
});

test('Bernoulli: with the utility log₂ y the expected utility is Σ j 2^−j = 2, the utility of a sure 4', () => {
  let s = 0; for (let j = 1; j <= 80; j++) s += probability(j) * Math.log2(payout(j));
  near(s, 2, 1e-12); assert.equal(2 ** 2, 4);
});
