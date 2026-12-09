import test from 'node:test';
import assert from 'node:assert/strict';
import {returnProbabilities, leadLaw, peakLaw, density, cdf, leaderAtLeast, leaderAtLeastLimit, shareBetween, shareBetweenLimit, isAhead,
  game, stepsAhead, binOf, binEdges, lawBins, peakBins, coinBins, createExperiment, enumerate, centralBinomial} from '../memory-lab/noise/engine-arcsine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

test('u_2m = C(2m, m)/4^m, and u_2m ≈ 1/√(πm)', () => {
  const u = returnProbabilities(60);
  for (let m = 0; m <= 60; m++) near(u[m], Number(centralBinomial(m)) / 4 ** m, 1e-15 * Math.max(1, u[m]), `u_${2 * m}`);
  assert.equal(centralBinomial(5), 252n);
  const big = returnProbabilities(100000);
  near(big[100000] * Math.sqrt(Math.PI * 100000), 1, 2e-6, 'Stirling');
});

test('the exact law sums to 1, is symmetric, and is largest at the ends', () => {
  for (const n of [1, 2, 5, 20, 100, 500, 1000]) {
    const p = leadLaw(n);
    near(p.reduce((s, v) => s + v, 0), 1, 1e-12, `sum for 2n = ${2 * n}`);
    for (let k = 0; k <= n; k++) near(p[k], p[n - k], 1e-16);
    for (let k = 1; k <= n / 2; k++) assert.ok(p[k] < p[k - 1], `falls toward the middle, 2n = ${2 * n}, k = ${k}`);
  }
});

test('every path of up to 20 tosses: the steps ahead and the last tie both follow u_2k · u_2n−2k', () => {
  for (let N = 2; N <= 20; N += 2) {
    const n = N / 2, {ahead, tie} = enumerate(N), u = [];
    for (let m = 0; m <= n; m++) u.push(centralBinomial(m));
    for (let K = 0; K <= N; K++) {
      const want = K % 2 ? 0n : u[K / 2] * u[n - K / 2];                 // C(2k, k) · C(2n − 2k, n − k) paths
      assert.equal(BigInt(ahead[K]), want, `${N} tosses, ${K} steps ahead`);
      assert.equal(BigInt(tie[K]), want, `${N} tosses, last tie at ${K}`);
    }
  }
});

test('the rule for a step at 0, and the counts of a game', () => {
  assert.equal(isAhead(1, 0), true); assert.equal(isAhead(0, 1), true); assert.equal(isAhead(0, -1), false); assert.equal(isAhead(-1, 0), false);
  for (const seed of [1, 2, 3]) {
    const g = game(1000, seed);
    assert.equal(stepsAhead(g.path), g.ahead); assert.equal(g.ahead % 2, 0);
    assert.equal(g.path[g.lastTie], 0); for (let t = g.lastTie + 1; t <= 1000; t++) assert.notEqual(g.path[t], 0);
  }
});

test('the numbers in the text: the game of seed 1', () => {
  const g = game(1000, 1);
  assert.equal((100 * g.ahead / 1000).toFixed(1), '91.8');
  assert.equal(g.lastTie, 376);
});

test('the numbers in the text: 90 %, 75 %, 99 % and the ratio of the ends to the middle', () => {
  assert.equal((100 * leaderAtLeast(100, .9)).toFixed(1), '42.4');
  assert.equal((100 * leaderAtLeastLimit(.9)).toFixed(1), '41.0');
  near(leaderAtLeastLimit(.9), 4 / Math.PI * Math.asin(Math.sqrt(.1)), 1e-15);
  near(leaderAtLeastLimit(.75), 2 / 3, 1e-15, 'arcsin √(3/4) = π/3');
  assert.equal((100 * leaderAtLeast(100, .75)).toFixed(1), '67.6');
  // 99 %: the exact value falls toward the limit
  const e = [10, 100, 1000].map(n => leaderAtLeast(n, .99)), lim = leaderAtLeastLimit(.99);
  assert.ok(e[0] > e[1] && e[1] > e[2] && e[2] > lim);
  // at least 10 % or at most … : the ends and the middle, bands of the same width
  const ends = leaderAtLeast(100, .9), middle = shareBetween(100, .4, .6);
  assert.equal((100 * middle).toFixed(1), '13.4');
  assert.ok(ends / middle > 3 && ends / middle < 3.3, 'about three times as many games at the ends');
  near(shareBetweenLimit(.4, .6), .1282, 1e-4);
  // ahead on all 200 steps against ahead on exactly 100
  const p = leadLaw(100);
  assert.equal((p[100] / p[50]).toFixed(1), '8.9');
  // two in three games of 1,000 tosses have one side ahead at least three quarters of the time
  near(leaderAtLeast(500, .75), 2 / 3, .005);
});

test('n · P(K = 2k) approaches the density, and F(a) = (2/π) arcsin √a is its integral', () => {
  const p = leadLaw(2000);
  for (const a of [.1, .25, .5, .8]) near(2000 * p[Math.round(a * 2000)], density(a), .002 * density(a), `a = ${a}`);
  let s = 0; const M = 200000;
  for (let i = 0; i < M; i++) { const t = (1 - Math.cos(Math.PI * (i + .5) / M)) / 2 * .3, dt = Math.PI / M * Math.sin(Math.PI * (i + .5) / M) / 2 * .3; s += density(t) * dt; }
  near(s, cdf(.3), 1e-4, 'integral of f from 0 to 0.3');
  near(cdf(.5), .5, 1e-15);
});

test('bins: symmetric, half-width ends, and the exact masses add up to 1', () => {
  for (const total of [100, 200, 201, 37]) for (let c = 0; c <= total; c++) assert.equal(binOf(c, total) + binOf(total - c, total), 20, `symmetric for ${c}/${total}`);
  assert.deepEqual(binEdges(0), [0, .025]); assert.deepEqual(binEdges(20), [.975, 1]);
  near(lawBins(100).reduce((s, v) => s + v, 0), 1, 1e-12); near(coinBins(200).reduce((s, v) => s + v, 0), 1, 1e-12);
  const m = lawBins(100);
  for (let j = 1; j <= 10; j++) assert.ok(m[j] < m[j - 1] || j === 1 && m[1] < m[0]);
});

test('4,000 seeded games against the exact law; the coin without memory is concentrated near 1/2', () => {
  const exact = lawBins(100);
  for (const mode of ['ahead', 'tie']) for (const seed of [1, 2, 3]) {
    const ex = createExperiment({mode, N: 200, seed}).play(4000);
    assert.equal(ex.games, 4000);
    ex.counts.forEach((c, j) => { const q = exact[j], sd = Math.sqrt(q * (1 - q) / 4000); near(c / 4000, q, 4 * sd, `${mode}, seed ${seed}, bin ${j}`); });
    near(ex.ends / 4000, leaderAtLeast(100, .9), .035, `${mode}, seed ${seed}: ends`);
    near(ex.middle / 4000, shareBetween(100, .4, .6), .025, `${mode}, seed ${seed}: middle`);
    // the end bins are the tallest: densities of the two half-width end bins exceed every other bin
    const d = j => ex.counts[j] / (binEdges(j)[1] - binEdges(j)[0]);
    for (let j = 1; j < 20; j++) assert.ok(d(0) > d(j) && d(20) > d(j));
  }
  const coin = createExperiment({mode: 'coin', N: 200, seed: 1}).play(4000), cb = coinBins(200);
  assert.ok(coin.middle / 4000 > .99 && coin.ends === 0);
  coin.counts.forEach((c, j) => { const q = cb[j], sd = Math.sqrt(q * (1 - q) / 4000); near(c / 4000, q, 4 * sd + 1e-12, `coin bin ${j}`); });
  // the readings of the figure for seed 1, as the text quotes them ("about")
  const one = createExperiment({mode: 'ahead', N: 200, seed: 1}).play(4000);
  assert.ok(one.ends / one.middle > 2.8 && one.ends / one.middle < 3.6);
  // slicing does not change the result
  const sliced = createExperiment({mode: 'ahead', N: 200, seed: 1});
  for (let i = 0; i < 80; i++) sliced.play(50);
  assert.deepEqual(Array.from(sliced.counts), Array.from(one.counts));
});

test('the third arcsine law (time of first peak): exact enumeration up to 20 tosses and 4,000 seeded games', () => {
  for (let N = 2; N <= 20; N += 2) {
    const n = N / 2, {peak} = enumerate(N), law = peakLaw(n);
    near(law.reduce((s, v) => s + v, 0), 1, 1e-12, `sum for ${N} tosses`);
    for (let t = 0; t <= N; t++) near(peak[t] / 2 ** N, law[t], 1e-15, `${N} tosses, peak at ${t}`);
  }
  const pb = peakBins(100);
  near(pb.reduce((s, v) => s + v, 0), 1, 1e-12);
  const ex = createExperiment({mode: 'peak', N: 200, seed: 1}).play(4000);
  ex.counts.forEach((c, j) => { const q = pb[j], sd = Math.sqrt(q * (1 - q) / 4000); near(c / 4000, q, 4 * sd, `peak bin ${j}`); });
  assert.ok(ex.ends / ex.middle > 2.5, 'peak times crowd near the ends');
});
