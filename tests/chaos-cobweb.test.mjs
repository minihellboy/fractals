import test from 'node:test';
import assert from 'node:assert/strict';
import {STEPS, MAX_PERIOD, logistic, orbit, fixedPoints, cobwebPath, longRun, exactAtFour} from '../memory-lab/chaos/engine-cobweb.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const iterate = (r, x, p) => { for (let k = 0; k < p; k++) x = logistic(r, x); return x; };
// the derivative of f^p along a cycle: the product of f′(x) = r(1 − 2x)
const multiplier = (r, cycle) => cycle.reduce((m, x) => m * r * (1 - 2 * x), 1);

test('an orbit applies the rule again and again, and stays in [0, 1] for r in [0, 4]', () => {
  const xs = orbit(3.7, .2, 50);
  assert.equal(xs.length, 51); assert.equal(xs[0], .2);
  for (let k = 1; k <= 50; k++) assert.equal(xs[k], 3.7 * xs[k - 1] * (1 - xs[k - 1]));
  // the largest value of f is f(1/2) = r/4
  for (const r of [0, .7, 2, 3.3, 3.9, 4]) { assert.equal(logistic(r, .5), r / 4); for (let i = 0; i <= 100; i++) assert.ok(logistic(r, i / 100) <= r / 4 + 1e-15); }
  for (const r of [.5, 2.5, 3.5, 3.99, 4]) for (const x0 of [0, .01, .3, .5, .99, 1]) for (const x of orbit(r, x0, 500)) assert.ok(x >= 0 && x <= 1, `r=${r}, x0=${x0}`);
});

test('the fixed points are where the graph meets the diagonal: 0 and 1 − 1/r', () => {
  assert.deepEqual(fixedPoints(.8), [0]); assert.deepEqual(fixedPoints(1), [0]);
  for (const r of [1.5, 2, 2.8, 3.2, 4]) {
    const pts = fixedPoints(r); assert.equal(pts.length, 2); assert.equal(pts[1], 1 - 1 / r);
    for (const x of pts) near(logistic(r, x), x, 1e-15, `f(x) = x at r = ${r}`);
  }
  // rx(1 − x) − x = −rx(x − (1 − 1/r)): no other root
  for (let i = 0; i <= 1000; i++) { const x = i / 1000, r = 2.8, g = logistic(r, x) - x; near(g, -r * x * (x - (1 - 1 / r)), 1e-14); }
});

test('the cobweb goes up to the graph and across to the diagonal', () => {
  const xs = orbit(3.2, .1, 10), pts = cobwebPath(xs);
  assert.equal(pts.length, 21); assert.deepEqual(pts[0], [.1, 0]);
  for (let k = 1; k <= 10; k++) {
    const [a, b] = pts[2 * k - 1], [c, d] = pts[2 * k];
    assert.equal(a, pts[2 * k - 2][0], 'vertical move'); assert.equal(b, logistic(3.2, a), 'onto the graph');
    assert.equal(d, b, 'horizontal move'); assert.equal(c, d, 'onto the diagonal');
  }
  assert.equal(cobwebPath(xs, 3).length, 7);
});

test('for 0 ≤ r < 1 the orbit settles at 0, and for 1 < r < 3 at 1 − 1/r', () => {
  for (const r of [0, .3, .9]) { const res = longRun(r, .4); assert.equal(res.kind, 'settles'); near(res.cycle[0], 0, 1e-9); }
  for (const r of [1.2, 1.5, 2, 2.5, 2.8, 2.95]) for (const x0 of [.01, .1, .5, .9]) {
    const res = longRun(r, x0); assert.equal(res.kind, 'settles', `r=${r}`); assert.equal(res.period, 1); near(res.cycle[0], 1 - 1 / r, 1e-9, `r=${r}`);
  }
  // 2.8: 0.642857… = 9/14
  near(longRun(2.8, .1).cycle[0], 9 / 14, 1e-12);
});

test('r = 3.2 gives the cycle of period 2, x± = (r + 1 ± √((r + 1)(r − 3)))/(2r)', () => {
  for (const r of [3.1, 3.2, 3.3, 3.4]) {
    const res = longRun(r, .1), s = Math.sqrt((r + 1) * (r - 3));
    assert.equal(res.kind, 'cycle'); assert.equal(res.period, 2);
    near(res.cycle[0], (r + 1 - s) / (2 * r), 1e-9); near(res.cycle[1], (r + 1 + s) / (2 * r), 1e-9);
    // the multiplier of the 2-cycle is −r² + 2r + 4
    near(multiplier(r, res.cycle), -r * r + 2 * r + 4, 1e-7);
  }
  near(longRun(3.2, .1).cycle[0], .5130445095, 1e-9); near(longRun(3.2, .1).cycle[1], .7994554905, 1e-9);
});

test('r = 3.5 gives a cycle of period 4 and r = 3.83 a cycle of period 3; both attract', () => {
  const four = longRun(3.5, .1);
  assert.equal(four.kind, 'cycle'); assert.equal(four.period, 4);
  for (const x of four.cycle) { near(iterate(3.5, x, 4), x, 1e-9); assert.ok(Math.abs(iterate(3.5, x, 2) - x) > .01, 'not a cycle of period 2'); }
  assert.ok(Math.abs(multiplier(3.5, four.cycle)) < 1);
  const three = longRun(3.83, .1);
  assert.equal(three.kind, 'cycle'); assert.equal(three.period, 3);
  for (const x of three.cycle) { near(iterate(3.83, x, 3), x, 1e-9); assert.ok(Math.abs(logistic(3.83, x) - x) > .1); }
  assert.ok(Math.abs(multiplier(3.83, three.cycle)) < 1);
  // MathWorld: stable 3-cycles for 1 + 2√2 ≤ r ≤ 3.841499007543…
  assert.ok(3.83 > 1 + 2 * Math.SQRT2 && 3.83 < 3.841499007543);
  // the cycle is given smallest first, in the order of the orbit
  near(logistic(3.83, three.cycle[0]), three.cycle[1], 1e-9); near(logistic(3.83, three.cycle[1]), three.cycle[2], 1e-9);
});

test('at the presets, every starting value on a grid gives the same long-run behaviour, except a few starts with exact binary values', () => {
  for (const [r, kind, period] of [[2.8, 'settles', 1], [3.2, 'cycle', 2], [3.5, 'cycle', 4], [3.83, 'cycle', 3]]) {
    const odd = [];
    for (let i = 1; i < 400; i++) { const res = longRun(r, i / 400); if (res.kind !== kind || res.period !== period) odd.push(i / 400); }
    // At r = 3.2 the fixed point 1 − 1/r = 11/16 is a number with an exact binary form, and so is 5/16 with
    // f(5/16) = 3.2 · 5/16 · 11/16 = 11/16. These two starts stay on the repelling fixed point.
    assert.deepEqual(odd, r === 3.2 ? [.3125, .6875] : [], `r=${r}`);
    if (r === 3.2) assert.deepEqual(longRun(r, .3125), {kind: 'settles', period: 1, cycle: [.6875], from: 1});
  }
  const odd = [];
  for (let i = 1; i < 400; i++) { const res = longRun(4, i / 400); if (res.kind !== 'none') odd.push(i / 400); }
  // 1/2 → 1 → 0, and 1/4 → 3/4 → 3/4: f(3/4) = 4 · 3/4 · 1/4 = 3/4 exactly
  assert.deepEqual(odd, [.25, .5, .75]);
  assert.deepEqual(longRun(4, .75), {kind: 'settles', period: 1, cycle: [.75], from: 0});
  assert.equal(longRun(4, .751).kind, 'none');
  assert.deepEqual(longRun(4, .5).cycle, [0]);
});

test('the test is honest: slow approach and long periods are reported as no period', () => {
  // At r = 3 the orbit approaches 2/3 only like 1/√n, so 5,000 steps do not reach 9 decimals.
  assert.deepEqual(longRun(3, .1), {kind: 'none', steps: STEPS, maxPeriod: MAX_PERIOD});
  assert.equal(longRun(1, .1).kind, 'none');
  // a little away from r = 3 it settles, but late
  const late = longRun(2.99, .1); assert.equal(late.kind, 'settles'); assert.ok(late.from > 1000);
  // a cycle of period 3 that the test cannot see with periods up to 2
  assert.equal(longRun(3.83, .1, {maxPeriod: 2}).kind, 'none');
  // the step from which the values repeat
  const res = longRun(2.8, .1), xs = orbit(2.8, .1, STEPS);
  assert.ok(Math.abs(xs[res.from] - xs[res.from + 1]) <= 1e-9 && Math.abs(xs[res.from - 1] - xs[res.from]) > 1e-9);
});

test('at r = 4 the orbit is x_n = (1 − cos(2ⁿθ))/2 with θ = arccos(1 − 2x0)', () => {
  for (const x0 of [.1, .3, .62]) {
    const xs = orbit(4, x0, 30);
    // rounding errors in θ double at each step
    for (let n = 0; n <= 30; n++) near(xs[n], exactAtFour(x0, n), 1e-14 * 2 ** n, `x0=${x0}, n=${n}`);
  }
  // the identity behind it: 4 · (1 − cos t)/2 · (1 + cos t)/2 = (1 − cos 2t)/2
  for (const t of [.1, 1, 2.5]) near(4 * (1 - Math.cos(t)) / 2 * (1 + Math.cos(t)) / 2, (1 - Math.cos(2 * t)) / 2, 1e-15);
  // no period up to 64 is found for a typical start
  for (const x0 of [.1, .2, .3, .4]) assert.equal(longRun(4, x0).kind, 'none');
});
