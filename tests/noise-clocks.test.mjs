// Unit tests of the chapter "Pink noise from many clocks" (memory-lab/noise/engine-clocks.mjs).
import test from 'node:test';
import assert from 'node:assert/strict';
import {coefficient, timeConstant, cornerFrequency, clockSpectrum, lorentzian, clockSignal, expectedPeriodogram,
  TAU_MIN, spacing, sumSpectrum, createClockSum, clockSum, middleBand, createAverager, measuredSpectrum, bandSlope, theorySlope,
  ctz, DIE_VARIANCE, measureProgram, ONE, MANY, DICE, diceProgram, vossChangedRows, bumpSum, bumpSpread, createDice, diceSignal, changedRows, heldSpectrum, diceSpectrum, diceBand, bump, plateau} from '../memory-lab/noise/engine-clocks.mjs';
import {powerSpectrum} from '../memory-lab/noise/engine.mjs';

const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const variance = x => { let m = 0; for (const v of x) m += v; m /= x.length; let s = 0; for (const v of x) s += (v - m) ** 2; return s / x.length; };

test('a = e^(−1/τ), τ = −1/ln a, and the corner f_c = 1/(2πτ) is where the power falls to one half', () => {
  for (const tau of [2, 4, 32, 256]) near(timeConstant(coefficient(tau)), tau, 1e-12 * tau);
  near(cornerFrequency(1), 1 / (2 * Math.PI), 1e-15);
  // the exact discrete spectrum at f = 1/(2πτ) is close to half of S(0) = (1 + a)/(1 − a)
  for (const tau of [4, 32, 256]) {
    const a = coefficient(tau);
    near(clockSpectrum(tau, 0), (1 + a) / (1 - a), 1e-9 * tau);
    near(clockSpectrum(tau, cornerFrequency(tau)) / clockSpectrum(tau, 0), .5, tau >= 32 ? 2e-4 : 3e-3, `τ = ${tau}`);
  }
  assert.equal((clockSpectrum(32, cornerFrequency(32)) / clockSpectrum(32, 0)).toFixed(2), '0.50');
});

test('the discrete spectrum has variance 1 and is close to the Lorentzian 2τ/(1 + (2πfτ)²) below f = 0.05', () => {
  for (const tau of [2, 16, 128]) {
    let s = 0; const n = 200000;
    for (let i = 0; i < n; i++) s += clockSpectrum(tau, (i + .5) / n - .5) / n;
    near(s, 1, 1e-6, `∫S df for τ = ${tau}`);
  }
  for (const tau of [32, 256]) for (const f of [1e-4, 1e-3, cornerFrequency(tau), .01, .05])
    near(clockSpectrum(tau, f) / lorentzian(tau, f), 1, .06, `τ = ${tau}, f = ${f}`);
  // two decades above the corner the slope is close to −2
  near(theorySlope(f => clockSpectrum(256, f), 10 * cornerFrequency(256), 100 * cornerFrequency(256)), -2, .03);
});

test('one clock: variance 1, and the averaged periodogram agrees with the exact spectrum', () => {
  for (const [tau, seed] of [[4, 1], [32, 2], [256, 3]]) {
    const x = clockSignal(1 << 17, tau, seed);
    near(variance(x), 1, tau === 256 ? .12 : .03, `variance for τ = ${tau}`);
    const m = measuredSpectrum(x, 8192, 4);
    // bins that average at least 2 × 16 periodogram values: within 25 %; all together within 5 %
    const ratios = m.f.map((f, i) => m.p[i] / clockSpectrum(tau, f));
    const wide = ratios.filter((r, i) => m.f[i] * 8192 >= 16 && m.f[i] < .5);   // the last bin is the single Nyquist value
    for (const r of wide) near(r, 1, .25, `τ = ${tau}`);
    near(wide.reduce((s, r) => s + r, 0) / wide.length, 1, .05, `mean ratio for τ = ${tau}`);
  }
});

test('the exact expected periodogram: it matches the average of many periodograms and differs from S(f) by about 2τ/n', () => {
  const tau = 16, n = 256, trials = 400, sum = new Float64Array(n / 2 + 1);
  for (let t = 0; t < trials; t++) { const p = powerSpectrum(clockSignal(n, tau, 100 + t)); for (let k = 0; k <= n / 2; k++) sum[k] += p[k] / trials; }
  for (const k of [2, 8, 32, 100]) near(sum[k] / expectedPeriodogram(tau, n, k), 1, .2, `bin ${k}`);
  // leakage at high frequency, relative to S(f)
  const k = 100, rel = expectedPeriodogram(tau, n, k) / clockSpectrum(tau, k / n) - 1;
  assert.ok(rel > 0 && rel < 3 * 2 * tau / n, `leakage ${rel}`);
});

test('time constants: log spacing doubles, linear spacing keeps the ends', () => {
  assert.deepEqual(spacing(5, 'log'), [2, 4, 8, 16, 32]);
  assert.deepEqual(spacing(5, 'linear'), [2, 9.5, 17, 24.5, 32]);
  assert.deepEqual(spacing(1, 'linear'), [TAU_MIN]);
  assert.equal(middleBand(spacing(3)), null);
  const [lo, hi] = middleBand(spacing(10));
  near(lo, 2 / (2 * Math.PI * 1024), 1e-15); near(hi, 1 / (4 * Math.PI * 2), 1e-15);
  // the stream gives the same numbers as the whole run
  const taus = spacing(6), x = new Float64Array(1000), run = createClockSum(taus, 7);
  run.fill(x, 0, 333); run.fill(x, 333, 1000);
  assert.deepEqual(x, clockSum(1000, taus, 7));
});

test('many clocks: log spacing gives a slope near −1 in the middle band, linear spacing does not (seed 1)', () => {
  for (const K of [6, 8, 10]) {
    const log = spacing(K, 'log'), lin = spacing(K, 'linear'), band = middleBand(log);
    const thLog = theorySlope(f => sumSpectrum(log, f), ...band), thLin = theorySlope(f => sumSpectrum(lin, f), ...band);
    near(thLog, -1, .01, `theory, log, K = ${K}`);
    assert.ok(thLin < -1.35, `theory, linear, K = ${K}: ${thLin}`);
    const mLog = measuredSpectrum(clockSum(1 << 18, log, 1), 1 << 15, 4), mLin = measuredSpectrum(clockSum(1 << 18, lin, 1), 1 << 15, 4);
    near(bandSlope(mLog, ...band), thLog, .06, `measured, log, K = ${K}`);
    near(bandSlope(mLin, ...band), thLin, .06, `measured, linear, K = ${K}`);
  }
  // the numbers quoted in the text, K = 10
  const band = middleBand(spacing(10));
  assert.equal(theorySlope(f => sumSpectrum(spacing(10, 'log'), f), ...band).toFixed(2), '-1.00');
  assert.equal(theorySlope(f => sumSpectrum(spacing(10, 'linear'), f), ...band).toFixed(2), '-1.55');
});

test('the averager in slices equals the whole measurement', () => {
  const x = clockSum(1 << 14, spacing(5), 3), a = createAverager(1 << 11, 4);
  for (let c = 0; c < 8; c++) a.add(x.subarray(c << 11, (c + 1) << 11));
  assert.deepEqual(a.result().p, measuredSpectrum(x, 1 << 11, 4).p);
  assert.equal(a.count, 8);
});

test('ctz and the dice schedule: row k ≥ 1 changes once every 2^k steps', () => {
  assert.deepEqual([1, 2, 3, 4, 5, 6, 7, 8, 12, 96, 1024].map(ctz), [0, 1, 0, 2, 0, 1, 0, 3, 2, 5, 10]);
  for (let n = 1; n < 5000; n++) { let m = n, z = 0; while (!(m & 1)) { m >>= 1; z++; } assert.equal(ctz(n), z); }
  const K = 6, counts = new Array(K).fill(0), last = new Array(K).fill(0), N = 1 << 12;
  for (let n = 1; n <= N; n++) for (const k of changedRows(n, K)) {
    if (k >= 1 && last[k]) assert.equal(n - last[k], 2 ** k, `row ${k} at step ${n}`);
    if (k >= 1 && !last[k]) assert.equal(n, 2 ** (k - 1), `row ${k} starts at 2^(k−1)`);
    last[k] = n; counts[k]++;
  }
  assert.deepEqual(counts, [N, N / 2, N / 4, N / 8, N / 16, N / 32]);
  // the program changes exactly those rows
  const dice = createDice(K, 5);
  for (let n = 1; n <= 64; n++) {
    const before = Int8Array.from(dice.rows); dice.step();
    for (let k = 1; k < K; k++) if (!changedRows(n, K).includes(k)) assert.equal(dice.rows[k], before[k], `row ${k} kept at step ${n}`);
    assert.equal(dice.changed, 1 + ctz(n) < K ? 1 + ctz(n) : -1);
    assert.equal(dice.sum, dice.rows.reduce((s, v) => s + v, 0));
  }
  assert.ok(diceSignal(2000, 4, 1).every(v => v >= 4 && v <= 24));
});

test('the dice spectrum: the Fejér kernel per row, and a slope near −1 that the measurement repeats', () => {
  // the held row: total power over [−1/2, 1/2] is 1, and S(0) = T
  for (const T of [2, 8, 64]) { let s = 0; const n = 100000; for (let i = 0; i < n; i++) s += heldSpectrum(T, (i + .5) / n - .5) / n; near(s, 1, 1e-6); near(heldSpectrum(T, 0), T, 1e-9); }
  assert.equal(diceBand(5), null);
  for (const [K, seed] of [[8, 1], [10, 1], [12, 1]]) {
    const band = diceBand(K), th = theorySlope(f => diceSpectrum(K, f), ...band);
    near(th, -1, .06, `theory slope, K = ${K}`);
    const m = measuredSpectrum(diceSignal(1 << 17, K, seed), 1 << 13, 4);
    near(bandSlope(m, ...band), th, .05, `measured slope, K = ${K}`);
    const ratios = m.f.map((f, i) => m.p[i] / diceSpectrum(K, f)).filter((r, i) => m.f[i] * 8192 >= 16 && m.f[i] < .5);
    near(ratios.reduce((s, r) => s + r, 0) / ratios.length, 1, .06, `mean ratio, K = ${K}`);
  }
  near(variance(diceSignal(1 << 16, 1, 2)), DIE_VARIANCE, .05, 'one die');
  assert.equal(theorySlope(f => diceSpectrum(10, f), ...diceBand(10)).toFixed(2), '-1.03');
});

test('the derivation: f·S(f) is the same bump for every τ, and log-spaced bumps add up to about 1/(2 ln 2)', () => {
  for (const tau of [3, 50, 700]) for (const u of [.01, .3, 1, 4]) {
    const f = u / (2 * Math.PI * tau);
    near(bump(tau, f), 1 / (2 * Math.PI * Math.cosh(Math.log(u))), 1e-14);
  }
  near(bump(10, cornerFrequency(10)), 1 / (2 * Math.PI), 1e-15);
  const taus = spacing(30, 'log');           // τ from 2 to 2^30; f far from both ends
  for (const f of [1e-6, 3e-6, 1e-5]) near(taus.reduce((s, t) => s + bump(t, f), 0), plateau(2), .002, `f = ${f}`);
  assert.equal(plateau(2).toFixed(3), '0.721');
  // the figure: ten clocks, the band of log spacing. Log spacing is nearly flat there, linear spacing is not.
  const band = middleBand(spacing(10)), mid = Math.sqrt(band[0] * band[1]);
  assert.equal(bumpSum(spacing(10, 'log'), mid).toFixed(2), '0.69');
  assert.equal(bumpSum(spacing(10, 'linear'), mid).toFixed(2), '0.35');
  assert.ok(bumpSpread(spacing(10, 'log'), band) < 1.25 && bumpSpread(spacing(10, 'linear'), band) > 8);
});

test('the measurements of the figures, run a segment at a time, equal the whole measurements', () => {
  const finish = gen => { let r; do r = gen.next(); while (!r.done); return r.value; };
  const one = finish(measureProgram(createClockSum([32], 1).fill, ONE.segment, ONE.count));
  assert.deepEqual(one.p, measuredSpectrum(clockSignal(ONE.segment * ONE.count, 32, 1), ONE.segment).p);
  const taus = spacing(7, 'linear'), many = finish(measureProgram(createClockSum(taus, 2).fill, MANY.segment, 2));
  assert.deepEqual(many.p, measuredSpectrum(clockSum(MANY.segment * 2, taus, 2), MANY.segment).p);
  const dice = finish(measureProgram(diceProgram(9, 3).fill, DICE.segment, DICE.count));
  assert.deepEqual(dice.p, measuredSpectrum(diceSignal(DICE.segment * DICE.count, 9, 3), DICE.segment).p);
});

test('Voss\'s rule rerolls the dice whose bits change; each row is still held for 2^k steps', () => {
  const K = 5;
  for (let n = 1; n < 2000; n++) {
    const changed = [];
    for (let k = 0; k < K; k++) if (((n >> k) & 1) !== (((n - 1) >> k) & 1)) changed.push(k);
    assert.deepEqual(vossChangedRows(n, K), changed, `step ${n}`);
  }
  for (let k = 0; k < K; k++) {
    const steps = []; for (let n = 1; n < 300; n++) if (vossChangedRows(n, K).includes(k)) steps.push(n);
    assert.ok(steps.slice(1).every((n, i) => n - steps[i] === 2 ** k), `row ${k}`);
  }
});
