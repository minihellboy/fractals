// Unit tests of "A walk hits a wall" (memory-lab/noise/engine-ruin.mjs): the closed forms against an independent
// linear solve and against enumeration, value iteration, the seeded walks against theory, and every number in the text.
import test from 'node:test';
import assert from 'node:assert/strict';
import {ruinExact, ruinCurve, durationExact, solveChain, startVector, gaussSeidelPass, maxError, afterPasses, passesTo,
  walk, sampleWalks, durationStudy, runDurations, histogram, fractionAbove, WALKS, DURATIONS, ITERATION, BIAS} from '../memory-lab/noise/engine-ruin.mjs';
import {seededRandom} from '../memory-lab/noise/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

test('the closed form of u_k equals the solution of the linear system, for fair and biased games', () => {
  for (const N of [2, 5, 48, 200]) for (const p of [.5, .49, .47, .45, .3, .51, .6]) {
    const x = solveChain(N, p);
    for (let k = 0; k <= N; k++) near(ruinExact(k, N, p), x[k], 1e-9, `N = ${N}, p = ${p}, k = ${k}`);
  }
  // the fair line
  for (let k = 0; k <= 48; k++) near(ruinExact(k, 48, .5), 1 - k / 48, 1e-15);
  // the curve satisfies the recurrence and the walls
  for (const p of [.5, .49, .45]) {
    const u = ruinCurve(200, p);
    assert.equal(u[0], 1); assert.equal(u[200], 0);
    for (let k = 1; k < 200; k++) near(u[k], p * u[k + 1] + (1 - p) * u[k - 1], 1e-13, `recurrence at ${k}`);
  }
  // symmetry: the ruin of one player is the win of the other, with p and q exchanged
  for (const p of [.49, .45]) for (const k of [1, 50, 100, 150]) near(ruinExact(k, 200, p), 1 - ruinExact(200 - k, 200, 1 - p), 1e-12);
});

test('small cases by enumeration of all paths', () => {
  // Sum the probabilities of all paths that hit 0 before N, by a breadth-first pass over the distribution.
  const enumerate = (k, N, p, steps) => {
    let dist = new Map([[k, 1]]), ruin = 0, time = 0;
    for (let t = 1; t <= steps; t++) {
      const next = new Map();
      for (const [x, w] of dist) for (const [y, v] of [[x + 1, w * p], [x - 1, w * (1 - p)]]) {
        if (y === 0) { ruin += v; time += t * v; } else if (y === N) time += t * v; else next.set(y, (next.get(y) || 0) + v);
      }
      dist = next;
    }
    return {ruin, time};
  };
  for (const [k, N, p] of [[1, 3, .5], [2, 5, .5], [3, 7, .4], [2, 6, .55]]) {
    const e = enumerate(k, N, p, 3000);
    near(e.ruin, ruinExact(k, N, p), 1e-12, `ruin ${k}, ${N}, ${p}`);
    near(e.time, durationExact(k, N, p), 1e-9, `duration ${k}, ${N}, ${p}`);
  }
  // by hand: from 1 with N = 3 and p = 1/2, ruin 2/3 and mean duration 1 · 2 = 2
  near(ruinExact(1, 3, .5), 2 / 3, 1e-15); assert.equal(durationExact(1, 3, .5), 2);
});

test('the mean duration: k(N − k) for p = 1/2, and the closed form against the linear solve', () => {
  for (const N of [4, 48, 200]) for (const p of [.5, .49, .45, .6]) {
    const D = solveChain(N, p, {a: 0, b: 0, c: 1});
    for (let k = 0; k <= N; k++) near(durationExact(k, N, p), D[k], 1e-7 * Math.max(1, D[k]), `N = ${N}, p = ${p}, k = ${k}`);
  }
  for (let k = 0; k <= 48; k++) assert.equal(durationExact(k, 48, .5), k * (48 - k));
  // the numbers of the text
  assert.equal(durationExact(13, 48, .5), 455); assert.equal(durationExact(24, 48, .5), 576); assert.equal(durationExact(6, 48, .5), 252);
  assert.equal(durationExact(100, 200, .5), 10000);
  assert.equal(Math.round(durationExact(100, 200, .49)), 4820);
  // Meyer's example: from $1 to $1000 takes 999 bets on average
  assert.equal(durationExact(1, 1000, .5), 999);
});

test('value iteration converges to the exact u, and the pass counts of the text', () => {
  const {N, tol} = ITERATION;
  for (const p of ITERATION.ps) {
    const u = afterPasses(N, p, 20000);
    for (let k = 0; k <= N; k++) near(u[k], ruinExact(k, N, p), 1e-10, `p = ${p}, k = ${k}`);
    // the error never grows from one pass to the next
    const v = startVector(N); let e = maxError(v, p);
    for (let i = 0; i < 300; i++) { gaussSeidelPass(v, p); const f = maxError(v, p); assert.ok(f <= e + 1e-15); e = f; }
    // the walls stay fixed
    assert.equal(u[0], 1); assert.equal(u[N], 0);
  }
  assert.equal(passesTo(N, .5, tol), 2032);
  assert.ok(maxError(afterPasses(N, .5, 2032), .5) < tol && maxError(afterPasses(N, .5, 2031), .5) >= tol);
  // the count grows like N²: 505, 2,032, 8,154
  assert.equal(passesTo(24, .5, tol), 505); assert.equal(passesTo(96, .5, tol), 8154);
  // the first pass sweeps upward with the newest values, so it gives u_k = q^k: the 1 at the wall halves at each step
  for (const p of ITERATION.ps) { const u1 = afterPasses(N, p, 1); for (let k = 1; k < N; k++) near(u1[k], (1 - p) ** k, 1e-15); }
});

test('the numbers of the bias panels', () => {
  const {N, k} = BIAS;
  assert.equal(ruinExact(k, N, .5), .5);
  near(ruinExact(k, N, .49), .982, 5e-4, 'p = 0.49, equal money');
  near(ruinExact(150, N, .49), .865, 5e-4, 'p = 0.49, 150 of 200');
  const u45 = ruinExact(k, N, .45);
  assert.ok(1 - u45 > 1.8e-9 && 1 - u45 < 2e-9, `p = 0.45: 1 − u = ${1 - u45}`);
  // "almost certain from any start below 150" for p = 0.45
  for (let j = 1; j < 150; j++) assert.ok(ruinExact(j, N, .45) > .9999);
  // N = 48 with the start 13 of the first figure
  near(ruinExact(13, 48, .5), 35 / 48, 1e-15);
});

test('the walks: seeded, they stop at a wall, and the fraction ruined agrees with u_k', () => {
  const r = seededRandom(3);
  for (let i = 0; i < 200; i++) {
    const w = walk(13, 48, .5, r);
    assert.ok(w.end === 0 || w.end === 48); assert.equal(w.path.length, w.steps + 1);
    for (let j = 1; j < w.path.length; j++) assert.equal(Math.abs(w.path[j] - w.path[j - 1]), 1);
    for (let j = 0; j < w.steps; j++) assert.ok(w.path[j] > 0 && w.path[j] < 48);
  }
  assert.deepEqual(sampleWalks(13, 48, .5, 50, 7).walks.map(w => w.steps), sampleWalks(13, 48, .5, 50, 7).walks.map(w => w.steps));
  // the first figure: 200 walks; the count lies within 3 binomial standard deviations for every start and several seeds
  const {N, p, count} = WALKS;
  for (const k of [6, 13, 24, 40]) for (const seed of [1, 2, 3, 4]) {
    const s = sampleWalks(k, N, p, count, seed), u = ruinExact(k, N, p), sd = Math.sqrt(count * u * (1 - u));
    assert.ok(Math.abs(s.ruined - count * u) < 3 * sd, `k = ${k}, seed ${seed}: ${s.ruined} vs ${count * u}`);
  }
  // seed 1 from k = 13: 142 of 200 end at 0
  assert.equal(sampleWalks(13, N, p, count, 1).ruined, 142);
  // biased: 20,000 walks against u_k
  const b = sampleWalks(24, 48, .47, 20000, 5, 0), u = ruinExact(24, 48, .47);
  near(b.fraction, u, 3 * Math.sqrt(u * (1 - u) / 20000), 'p = 0.47');
});

test('the stopping times: the mean against k(N − k), and the numbers of the text', () => {
  const {N, p, count} = DURATIONS;
  for (const k of [6, 13, 24]) for (const seed of [1, 2, 3]) {
    const d = runDurations(k, N, p, count, seed), D = durationExact(k, N, p);
    let v = 0; for (const t of d.steps) v += (t - d.mean) ** 2;
    const se = Math.sqrt(v / (count - 1) / count);
    assert.ok(Math.abs(d.mean - D) < 4 * se, `k = ${k}, seed ${seed}: ${d.mean} vs ${D} (standard error ${se})`);
  }
  const d = runDurations(24, N, p, count, 1);
  near(d.mean, 576, 10, 'k = 24, seed 1');
  assert.equal(d.longest, 3784);
  const sorted = [...d.steps].sort((a, b) => a - b);
  assert.equal(sorted[1000], 426); assert.ok(d.steps.filter(t => t <= 426).length >= 1000, 'half end within 426 steps');
  assert.equal(Math.round(100 * fractionAbove(d.steps, 2 * 576)), 11);
  assert.equal(d.steps.filter(t => t > 3 * 576).length, 53, 'more than three times the mean');
  const d6 = runDurations(6, N, p, count, 1);
  assert.equal(d6.longest, 2904); assert.ok(d6.longest > 11 * 252);
  // the histogram counts every walk once; nothing beyond the axis of the figure (4,800) for these seeds
  assert.equal(histogram(d.steps, 80).reduce((a, b) => a + b, 0), count);
  assert.ok(d.longest < 4800 && d6.longest < 4800);
  // the study in slices gives the same as at once
  const it = durationStudy(24, N, p, count, 1, 40); let s, slices = 0;
  do { s = it.next(); slices++; } while (!s.done);
  assert.equal(slices, 50); assert.equal(s.value.mean, d.mean); assert.equal(s.value.longest, d.longest);
});
