import test from 'node:test';
import assert from 'node:assert/strict';
import {B_MIN, B_MAX, gcd, trailingZeros, rotationIncrement, rotationStep, rotationPeriod, doublingStep, doublingTail, logisticRound, logisticStep, randomStep, scramble, states, step, startState, findCycle, findCycleByMemory, orbit, tailAndPeriod, lengthsByBits, cycleEntry, countToOne, randomMapEstimate, meanOverRandomMaps} from '../memory-lab/chaos/engine-finite.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

// The logistic step in exact whole numbers: floor((4k(N − k) + N/2) / N) with N = 2^b.
const exactLogistic = (k, bits) => { const N = 2n ** BigInt(bits), K = BigInt(k); return Number((4n * K * (N - K) + N / 2n) / N); };

test('gcd and the zero bits at the end of a number', () => {
  assert.equal(gcd(12, 18), 6); assert.equal(gcd(0, 1024), 1024); assert.equal(gcd(7, 1024), 1); assert.equal(gcd(-12, 8), 4);
  assert.equal(trailingZeros(1), 0); assert.equal(trailingZeros(40), 3); assert.equal(trailingZeros(2 ** 29), 29); assert.equal(trailingZeros(0), Infinity);
});

test('the rounded logistic map is exact for every b up to 30, also where k(2^b − k) exceeds 2^53', () => {
  const random = seededRandom(5);
  for (let bits = B_MIN; bits <= B_MAX; bits++) {
    const N = 2 ** bits, ks = [0, 1, 2, N / 4, N / 2 - 1, N / 2, N / 2 + 1, 3 * N / 4, N - 1, N];
    for (let i = 0; i < 400; i++) ks.push(Math.floor(random() * (N + 1)));
    for (const k of ks) assert.equal(logisticRound(k, bits), exactLogistic(k, bits), `b = ${bits}, k = ${k}`);
  }
});

test('the rounded logistic map: 0 and ¾ are fixed, ½ goes to 1 and 1 goes to 0, and k and 2^b − k have the same image', () => {
  for (let bits = B_MIN; bits <= B_MAX; bits++) {
    const N = 2 ** bits, f = logisticStep(bits);
    assert.equal(f(0), 0); assert.equal(f(3 * N / 4), 3 * N / 4); assert.equal(f(N / 2), N); assert.equal(f(N), 0);
    for (const k of [1, 17, N / 8 + 3, N / 3 | 0]) assert.equal(f(k), f(N - k));
    // the values stay in 0 … 2^b
    for (const k of [1, N / 4 + 1, N / 2 - 1]) assert.ok(f(k) >= 0 && f(k) <= N);
  }
});

test('exactly the k with (2^b − 2k)² ≤ 2^b / 2 are rounded to 1: about √(2^b / 2) of them', () => {
  for (let bits = B_MIN; bits <= 18; bits++) {
    const N = 2 ** bits, f = logisticStep(bits); let n = 0;
    for (let k = 0; k <= N; k++) if (f(k) === N) n++;
    assert.equal(n, countToOne(bits), `b = ${bits}`);
    near(n, Math.sqrt(N / 2), 2, `b = ${bits}`);
  }
});

test("Brent's method finds the same tail and period as a search that remembers every value", () => {
  const random = seededRandom(11);
  for (let bits = B_MIN; bits <= 18; bits++) for (const map of ['logistic', 'random', 'doubling']) {
    const f = step(map, bits), N = states(map, bits);
    for (let i = 0; i < 12; i++) { const k = Math.floor(random() * N); assert.deepEqual(findCycle(f, k), findCycleByMemory(f, k), `${map}, b = ${bits}, k = ${k}`); }
  }
  for (const A of [1, 6, 8, 77, 1024]) for (const k of [0, 5]) assert.deepEqual(findCycle(rotationStep(A, 12), k), findCycleByMemory(rotationStep(A, 12), k));
  assert.equal(findCycle(rotationStep(1, 20), 0, 1000), null, 'a limit on the steps');
});

test('every computed orbit is eventually periodic, and t + p is at most the number of states', () => {
  const random = seededRandom(3);
  for (let bits = B_MIN; bits <= 14; bits++) for (const map of ['logistic', 'random']) {
    const f = step(map, bits), N = states(map, bits);
    for (let i = 0; i < 20; i++) {
      const k = Math.floor(random() * N), {tail, period} = findCycle(f, k), xs = orbit(f, k, tail + 2 * period + 1);
      assert.ok(tail + period <= N);
      for (let n = tail; n + period < xs.length; n++) assert.equal(xs[n + period], xs[n]);
      // t is the first step that comes back: the value before it is not on the cycle
      if (tail) assert.notEqual(xs[tail - 1], xs[tail + period - 1]);
      assert.equal(cycleEntry(f, k, tail), xs[tail]);
    }
  }
});

test('a rotation in b bits: no tail, and the period is 2^b / gcd(A, 2^b)', () => {
  for (let bits = B_MIN; bits <= 14; bits++) for (const A of [0, 1, 2, 3, 12, 2 ** (bits - 1), 2 ** bits - 1, 5 * 2 ** 4 % 2 ** bits]) {
    const found = findCycleByMemory(rotationStep(A, bits), 7);
    assert.equal(found.tail, 0); assert.equal(found.period, rotationPeriod(A, bits)); assert.equal(found.period, 2 ** bits / gcd(A, 2 ** bits));
  }
  // A = round(α · 2^b)
  assert.equal(rotationIncrement(.5, 10), 512); assert.equal(rotationIncrement((Math.sqrt(5) - 1) / 2, 12), 2531); assert.equal(rotationIncrement(1, 10), 0);
});

test('α = 1/3 gives an odd A and the period 2^b for every b; α = 3/8 gives the period 8', () => {
  for (let bits = B_MIN; bits <= B_MAX; bits++) {
    const N = 2 ** bits, A = rotationIncrement(1 / 3, bits);
    assert.equal(A % 2, 1); assert.ok(A === (N - 1) / 3 || A === (N + 1) / 3);
    assert.equal(tailAndPeriod('rotation', bits, .3, 1 / 3).period, N);
    assert.deepEqual(tailAndPeriod('rotation', bits, .3, 3 / 8), {tail: 0, period: 8});
  }
});

test('the doubling map reaches 0 after b minus the zero bits at the end of k steps', () => {
  for (let bits = B_MIN; bits <= 16; bits++) {
    const N = 2 ** bits, f = doublingStep(bits);
    for (const k of [0, 1, 3, 6, 40, N / 2, N - 1]) {
      const found = findCycleByMemory(f, k);
      assert.deepEqual(found, {tail: doublingTail(k, bits), period: 1}); assert.equal(cycleEntry(f, k, found.tail), 0);
      if (k) assert.equal(found.tail, bits - trailingZeros(k));
    }
  }
  assert.deepEqual(tailAndPeriod('doubling', 30, .3), {tail: 30, period: 1}); assert.deepEqual(tailAndPeriod('doubling', 19, .3), {tail: 18, period: 1});
});

test('the logistic map at r = 4 is the doubling map seen through x = sin²(πθ)', () => {
  for (const theta of [.01, .1, .2345, .5, .77, .999]) {
    const x = Math.sin(Math.PI * theta) ** 2;
    near(4 * x * (1 - x), Math.sin(2 * Math.PI * theta) ** 2, 1e-14);
  }
});

test('the random map scatters its images and is many-to-one', () => {
  const bits = 16, N = 2 ** bits, f = randomStep(bits), seen = new Set();
  for (let k = 0; k < N; k++) { const y = f(k); assert.ok(Number.isInteger(y) && y >= 0 && y < N); seen.add(y); }
  // a random map hits about 1 − 1/e of the numbers
  near(seen.size / N, 1 - Math.exp(-1), .01);
  assert.notEqual(scramble(5, 0), scramble(5, 1), 'the seed changes the map');
});

test('averaged over random maps and starts, the tail and the period are close to √(πN/8) (Flajolet and Odlyzko)', () => {
  near(randomMapEstimate(2 ** 20), Math.sqrt(Math.PI * 2 ** 17), 1e-9);
  for (const bits of [12, 14]) for (const seed of [1, 2]) {
    const {tail, period} = meanOverRandomMaps(bits, 2000, seed), e = randomMapEstimate(2 ** bits);
    near(tail / e, 1, .06, `tail, b = ${bits}`); near(period / e, 1, .06, `period, b = ${bits}`);
  }
});

test('the lengths for every b, as the plot shows them, and the default orbit of the figure', () => {
  const rows = lengthsByBits('logistic', .3);
  assert.equal(rows.length, B_MAX - B_MIN + 1); assert.equal(rows[0].bits, B_MIN);
  assert.deepEqual(rows.find(r => r.bits === 19), {bits: 19, tail: 382, period: 416});
  assert.deepEqual(rows.find(r => r.bits === 16), {bits: 16, tail: 225, period: 1});
  assert.deepEqual(rows.find(r => r.bits === 30), {bits: 30, tail: 2120, period: 11970});
  // x0 and 1 − x0 give the same lengths, except for the one first step
  assert.deepEqual(lengthsByBits('logistic', .7), rows);
  for (const r of lengthsByBits('rotation', .3, (Math.sqrt(5) - 1) / 2)) assert.equal(r.period, 2 ** (r.bits - Math.min(r.bits, trailingZeros(rotationIncrement((Math.sqrt(5) - 1) / 2, r.bits)))));
  assert.equal(startState('rotation', 1, 10), 0); assert.equal(startState('logistic', 1, 10), 1024);
});
