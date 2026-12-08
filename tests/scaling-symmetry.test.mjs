import test from 'node:test';
import assert from 'node:assert/strict';
import {LAMBDA, U_MAX, SPIRAL_C, PROFILE, log3, zoomOf, offInteger, isPowerOf3, spiralPoint, spiralTurn, spiralTurnDegrees, rayCrossings, spiralMismatch,
  cantorLeftEnds, reduceZoom, zoomedCantor, cantorMismatch, periodicPart, profile, profileCopy, profileMismatch, profileWorst, recoverPeriodic,
  complexExponents, complexPower, mismatch, mismatchCurve} from '../memory-lab/scaling/engine-symmetry.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);
// The distance from a point to a sorted list of points, by brute force.
const distanceTo = (p, list) => Math.min(...list.map(q => Math.abs(p - q)));

test('the constants: one turn of the spiral multiplies the radius by 3; the slider ends near 33.6', () => {
  near(Math.exp(2 * Math.PI * SPIRAL_C), 3, 1e-14); assert.equal(LAMBDA, 3);
  assert.equal(zoomOf(1), 3); assert.equal(zoomOf(2), 9); assert.equal(zoomOf(3), 27); near(zoomOf(U_MAX), 33.63, .01);
  for (const k of [0, 1, 2, 3]) assert.ok(isPowerOf3(3 ** k)); assert.ok(!isPowerOf3(2)); assert.ok(!isPowerOf3(3.001));
});

test('the spiral: the copy zoomed by b and turned by ln b / c lies on the spiral, for every b', () => {
  for (const b of [1.3, 2, Math.E, 3, 7.5, 30]) for (const theta of grid(-20, 0, 40)) {
    const [x, y] = spiralPoint(theta, {b, phi: spiralTurn(b)}), r = Math.hypot(x, y), angle = Math.atan2(y, x);
    // a point lies on r = e^(cθ) if its angle agrees with ln r / c up to a whole number of turns
    near(offInteger((Math.log(r) / SPIRAL_C - angle) / (2 * Math.PI)), 0, 1e-9, `b=${b} θ=${theta}`);
    assert.equal(spiralMismatch(b, {turned: true}), 0);
  }
});

test('the spiral zoomed only: an exact copy exactly for b = 3^k; the mismatch is 2·dist(log₃ b, Z)', () => {
  for (const k of [0, 1, 2, 3]) near(spiralMismatch(3 ** k), 0, 1e-12, `3^${k}`);
  near(spiralMismatch(Math.sqrt(3)), 1, 1e-12, 'half a turn off'); near(spiralMismatch(3 ** .25), .5, 1e-12); near(spiralMismatch(3 ** 1.9), .2, 1e-12);
  for (const u of grid(0, 3.2, 64)) { const m = spiralMismatch(zoomOf(u)); assert.ok(m >= 0 && m <= 1); near(m, 2 * offInteger(u), 1e-12); }
  // the turn in degrees: 360 · log₃ b, reduced
  near(spiralTurnDegrees(3 ** .8), 288, 1e-9); near(spiralTurnDegrees(9), 0, 1e-9); near(spiralTurnDegrees(3 ** 2.5), 180, 1e-9);
});

test('a ray meets the spiral at radii 3^k, and the copy at b·3^k', () => {
  const r = rayCrossings({rMin: .01}); assert.deepEqual(r.map(x => Math.round(Math.log(x) / Math.log(3) * 1e9) / 1e9), [-4, -3, -2, -1, 0]);
  const b = 2, c = rayCrossings({b, rMin: .01});
  c.forEach(x => near(offInteger(log3(x / b)), 0, 1e-12)); assert.ok(c.every(x => x >= .01 && x <= 1)); assert.equal(c.length, 4);
  // turned by ln b / c, the crossings of the copy are those of the spiral
  rayCrossings({b, phi: spiralTurn(b), rMin: .01}).forEach((x, k) => near(x, r[k], 1e-12));
});

test('the Cantor set: the ends of step n, and 3C ∩ [0, 1] = C', () => {
  assert.deepEqual([...cantorLeftEnds(1)], [0, 2 / 3]);
  const e2 = [...cantorLeftEnds(2)]; [0, 2 / 9, 6 / 9, 8 / 9].forEach((x, k) => near(e2[k], x, 1e-15));
  const e = cantorLeftEnds(8); assert.equal(e.length, 256);
  for (let k = 1; k < e.length; k++) assert.ok(e[k] - e[k - 1] >= 2 * 3 ** -8 - 1e-15, 'the intervals are sorted and do not touch');
  // zooming the intervals of step n by 3 gives the intervals of step n − 1
  const z = zoomedCantor(3, 6), c5 = cantorLeftEnds(5);
  assert.equal(z.length, c5.length); z.forEach(([a, b], k) => { near(a, c5[k], 1e-12); near(b - a, 3 ** -5, 1e-12); });
  assert.deepEqual(reduceZoom(27), {k: 3, rest: 1}); const r = reduceZoom(20); assert.equal(r.k, 2); near(r.rest, 20 / 9, 1e-12);
});

test('the Cantor mismatch: 0 exactly at the powers of 3, the same for b and 3b, positive between', () => {
  for (const k of [0, 1, 2, 3]) assert.equal(cantorMismatch(3 ** k).d, 0);
  for (const b of [1.1, 1.4, 1.7, 2, 2.5, 2.9]) for (const k of [1, 2]) near(cantorMismatch(b * 3 ** k).d, cantorMismatch(b).d, 1e-9, `b=${b} k=${k}`);
  for (const u of grid(.005, .995, 99)) assert.ok(cantorMismatch(zoomOf(u)).d > 0.005, `u=${u}`);
});

test('the Cantor mismatch: at least 1 − b/3 for 3/2 < b < 3, with the gap at the point 1; 1/3 at b = 2', () => {
  for (const b of grid(1.51, 2.99, 37)) {
    const m = cantorMismatch(b); assert.ok(m.d >= 1 - b / 3 - 1e-9, `b=${b}`);
    // numerically the bound is attained: the largest gap is from the point 1 of C to the end b/3 of the copy
    near(m.d, 1 - b / 3, 4 * 3 ** -12, `b=${b}`);
  }
  near(cantorMismatch(2).d, 1 / 3, 1e-12); const m = cantorMismatch(2); near(m.from, 1, 1e-12); near(m.to, 2 / 3, 1e-12); assert.equal(m.inCopy, false);
  // the jump at b = 3/2: about 1/4 at 3/2 and about 1/2 just above it
  near(cantorMismatch(1.5).d, .25, 1e-5); near(cantorMismatch(1.5001).d, .5, 1e-4);
});

test('the Cantor mismatch agrees with a brute-force Hausdorff distance and changes little with the step', () => {
  for (const b of [1.2, 1.45, 2.3]) {
    const A = [...cantorLeftEnds(7)].flatMap(a => [a, a + 3 ** -7]), B = A.filter(a => a * b <= 1).map(a => a * b);
    const brute = Math.max(Math.max(...A.map(a => distanceTo(a, B))), Math.max(...B.map(x => distanceTo(x, A))));
    near(cantorMismatch(b, 7).d, brute, 1e-12, `b=${b}`);
    near(cantorMismatch(b, 9).d, cantorMismatch(b, 13).d, 4 * 3 ** -9 + 4 * 3 ** -13, `b=${b}, steps 9 and 13`);
  }
});

test('the profile: f(3x) = 3^α f(x), and the periodic part recovered from f is P', () => {
  for (const x of [.001, .05, .3, .77, 1, 4.2]) near(profile(3 * x), 3 ** PROFILE.alpha * profile(x), 1e-12, `x=${x}`);
  for (const t of grid(-3, 2, 50)) { near(recoverPeriodic(profile, t), periodicPart(t), 1e-12); near(recoverPeriodic(profile, t + 1), recoverPeriodic(profile, t), 1e-12); }
  // the copy b^(−α) f(bx) is x^α P(t + s) with s = log₃ b
  for (const b of [1.7, 3, 10]) for (const x of [.02, .4, .9]) near(profileCopy(x, b), x ** PROFILE.alpha * periodicPart(log3(x) + log3(b)), 1e-12);
});

test('the profile mismatch is |sin(π log₃ b)|, the largest difference of the periodic parts over 2A', () => {
  for (const b of [1, 1.5, Math.sqrt(3), 2, 3, 5, 9, 20, 27]) {
    const s = log3(b); let best = 0;
    for (const t of grid(0, 1, 4000)) best = Math.max(best, Math.abs(periodicPart(t + s) - periodicPart(t)));
    near(profileMismatch(b), best / (2 * PROFILE.amp), 1e-5, `b=${b}`); near(profileMismatch(b), Math.abs(Math.sin(Math.PI * s)), 1e-15);
  }
  near(profileMismatch(Math.sqrt(3)), 1, 1e-12); for (const k of [0, 1, 2, 3]) near(profileMismatch(3 ** k), 0, 1e-12);
  // where the graphs differ most on [1/81, 1]: in the last period, because the factor x^α is largest there
  const w = profileWorst(2); assert.ok(w.x > 1 / 3 && w.d > 0); assert.equal(profileWorst(3).d < 1e-12, true);
});

test('complex exponents: x^α (1 + A cos(2π log₃ x)) is a sum of three powers of x', () => {
  const [minus, zero, plus] = complexExponents(.5, 3, 1);
  assert.deepEqual(zero, {re: .5, im: 0}); near(plus.im, 2 * Math.PI / Math.log(3), 1e-15); near(plus.im, 5.72, .005); assert.equal(minus.im, -plus.im);
  for (const x of [.01, .2, .5, 1, 3.3]) {
    const sum = complexPower(x, zero) + complexPower(x, plus, [PROFILE.amp / 2, 0]) + complexPower(x, minus, [PROFILE.amp / 2, 0]);
    near(sum, profile(x), 1e-12, `x=${x}`);
  }
});

test('the mismatch curves: zero at u = 0, 1, 2, 3, the right period, and one period computed for the Cantor set', () => {
  for (const kind of ['spiral', 'cantor', 'profile']) {
    const c = mismatchCurve(kind, {steps: 320});
    assert.equal(c.length, 321); for (const i of [0, 100, 200, 300]) near(c[i][1], 0, 1e-9, `${kind} at u=${c[i][0]}`);
    for (let i = 0; i + 100 < c.length; i++) near(c[i + 100][1], c[i][1], 1e-9, `${kind} repeats after a factor 3`);
    assert.ok(c.every(([, m]) => m >= 0 && m <= 1));
  }
  assert.ok(mismatchCurve('spiral', {turned: true}).every(([, m]) => m === 0));
  near(mismatch('cantor', 2), 1 / 3, 1e-12); near(mismatch('profile', 9), 0, 1e-12); near(mismatch('spiral', 2, {turned: true}), 0, 0);
});

test('any zoom factor λ: f(λx) = λ^α f(x), the case λ = 3 is the profile, and f is a sum of three powers', async () => {
  const {logPeriodic} = await import('../memory-lab/scaling/engine-symmetry.mjs');
  for (const x of [.01, .3, 1, 2.5]) near(logPeriodic(x), profile(x), 1e-12, `λ = 3, x=${x}`);
  for (const lambda of [1.5, 2, 5, 10]) {
    const p = {alpha: .5, amp: .3, lambda}, [minus, zero, plus] = complexExponents(.5, lambda, 1);
    for (const x of [.002, .07, .4, 1, 3]) {
      near(logPeriodic(lambda * x, p), lambda ** .5 * logPeriodic(x, p), 1e-12, `λ=${lambda} x=${x}`);
      near(complexPower(x, zero) + complexPower(x, plus, [.15, 0]) + complexPower(x, minus, [.15, 0]), logPeriodic(x, p), 1e-12);
    }
    // a zoom that is not a power of λ is not a symmetry
    assert.ok(Math.abs(logPeriodic(.4 * Math.sqrt(lambda), p) - lambda ** .25 * logPeriodic(.4, p)) > 1e-3);
  }
});
