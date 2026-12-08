import test from 'node:test';
import assert from 'node:assert/strict';
import {R_MIN, R_MAX, R_FLIP, R_FOUR, f, df, f2, df2, stability, fixedPoint, fixedSlope, fixedPoints, cycleMultiplier, twoCycle, fixedPointsOfTwo, orbit, longRun} from '../memory-lab/chaos/engine-split.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) < tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);
// the slope of g at x by a central difference
const numericSlope = (g, x, h = 1e-6) => (g(x + h) - g(x - h)) / (2 * h);

test('the constants: r = 3 and r = 1 + √6 ≈ 3.449490', () => {
  assert.equal(R_FLIP, 3); near(R_FOUR, 3.449489742783178, 1e-15); near(R_FOUR, 3.449490, 5e-7, 'MathWorld lists 3.449490');
  assert.ok(R_MIN < R_FLIP && R_FOUR < R_MAX);
});

test('f, f∘f and their slopes agree with direct computation', () => {
  for (const r of grid(2.6, 3.6, 10)) for (const x of grid(0, 1, 20)) {
    near(f(r, x), r * x - r * x * x, 1e-15); assert.equal(f2(r, x), f(r, f(r, x)));
    near(df(r, x), numericSlope(t => f(r, t), x), 1e-7, `f′ at r=${r}, x=${x}`);
    near(df2(r, x), numericSlope(t => f2(r, t), x), 1e-6, `(f∘f)′ at r=${r}, x=${x}`);
  }
});

test('the fixed points are 0 and x* = 1 − 1/r, with slopes r and 2 − r', () => {
  for (const r of grid(1.1, 4, 29)) {
    const [zero, star] = fixedPoints(r);
    assert.equal(zero.x, 0); assert.equal(zero.slope, r); assert.equal(zero.kind, 'repelling');
    assert.equal(star.x, fixedPoint(r)); near(f(r, star.x), star.x, 1e-15, `f(x*) = x* at r=${r}`);
    near(df(r, star.x), 2 - r, 1e-14); assert.equal(fixedSlope(r), 2 - r);
  }
});

test('x* attracts exactly for 1 < r < 3; at r = 3 the slope is −1', () => {
  for (const r of grid(1.01, 2.99, 99)) assert.equal(fixedPoints(r)[1].kind, 'attracting', `r=${r}`);
  for (const r of grid(3.01, 4, 99)) assert.equal(fixedPoints(r)[1].kind, 'repelling', `r=${r}`);
  assert.equal(fixedSlope(3), -1); assert.equal(fixedPoints(3)[1].kind, 'neutral');
  // between 2 and 3 the slope is negative: the error changes sign at every step
  const x = orbit(2.8, fixedPoint(2.8) + .01, 10);
  for (let k = 0; k < 10; k++) assert.ok((x[k] - fixedPoint(2.8)) * (x[k + 1] - fixedPoint(2.8)) < 0, `step ${k}`);
});

test('f∘f(x) − x = −x (rx − (r − 1)) (r²x² − r(r + 1)x + (r + 1))', () => {
  for (const r of grid(2.6, 4, 14)) for (const x of grid(-.5, 1.5, 40))
    near(f2(r, x) - x, -x * (r * x - (r - 1)) * (r * r * x * x - r * (r + 1) * x + (r + 1)), 1e-12, `r=${r}, x=${x}`);
});

test('the cycle of 2: x± = (r + 1 ± √((r + 1)(r − 3)))/(2r), born at r = 3', () => {
  assert.equal(twoCycle(3), null); assert.equal(twoCycle(2.9), null);
  for (const r of grid(3.001, 4, 40)) {
    const c = twoCycle(r);
    // the two points are exchanged by f, and neither is fixed by f
    near(f(r, c.lo), c.hi, 1e-13, `f(x₋) = x₊ at r=${r}`); near(f(r, c.hi), c.lo, 1e-13, `f(x₊) = x₋ at r=${r}`);
    assert.ok(c.lo < fixedPoint(r) && fixedPoint(r) < c.hi);
    // the sum and the product of the roots
    near(c.lo + c.hi, (r + 1) / r, 1e-14); near(c.lo * c.hi, (r + 1) / (r * r), 1e-14);
  }
  // as r falls to 3 both points close in on x* = 2/3
  const c = twoCycle(3 + 1e-10); near(c.lo, 2 / 3, 1e-4); near(c.hi, 2 / 3, 1e-4);
});

test('the multiplier f′(x₋) f′(x₊) = −r² + 2r + 4, and the cycle attracts for 3 < r < 1 + √6', () => {
  for (const r of grid(3.001, 4, 60)) {
    const c = twoCycle(r);
    near(df(r, c.lo) * df(r, c.hi), cycleMultiplier(r), 1e-12, `r=${r}`);
    // the slope of f∘f is the same at both points of the cycle
    near(df2(r, c.lo), c.multiplier, 1e-12); near(df2(r, c.hi), c.multiplier, 1e-12);
    assert.equal(c.kind, r < R_FOUR - 1e-6 ? 'attracting' : r > R_FOUR + 1e-6 ? 'repelling' : 'neutral', `r=${r}`);
  }
  near(cycleMultiplier(3), 1, 1e-15); near(cycleMultiplier(R_FOUR), -1, 1e-14); assert.equal(twoCycle(R_FOUR).kind, 'neutral');
  near(cycleMultiplier(1 + Math.sqrt(5)), 0, 1e-14, 'superstable at r = 1 + √5, where ½ is on the cycle');
  near(twoCycle(1 + Math.sqrt(5)).lo, .5, 1e-14);
});

test('the fixed points of f∘f and the slope of f∘f at each', () => {
  assert.deepEqual(fixedPointsOfTwo(2.8).map(p => p.name), ['0', 'x*']);
  for (const r of [2.8, 3.2, 3.5]) for (const p of fixedPointsOfTwo(r)) {
    near(f2(r, p.x), p.x, 1e-13, `${p.name} at r=${r}`); near(df2(r, p.x), p.slope, 1e-12, `${p.name} at r=${r}`);
  }
  // at x* the slope of f∘f is (2 − r)²: below 1, equal to 1 at r = 3, above 1 after
  const at = r => fixedPointsOfTwo(r)[1];
  near(at(2.8).slope, .64, 1e-14); assert.equal(at(3).slope, 1); near(at(3.2).slope, 1.44, 1e-14);
  assert.deepEqual(fixedPointsOfTwo(3.2).map(p => p.kind), ['repelling', 'repelling', 'attracting', 'attracting']);
  assert.deepEqual(fixedPointsOfTwo(3.5).map(p => p.kind), ['repelling', 'repelling', 'repelling', 'repelling']);
});

test('the long run of one orbit: a fixed point, a cycle of 2, of 4, of 8, and no short cycle at r = 3.6', () => {
  const p = r => longRun(r).period;
  for (const r of [2.6, 2.8, 2.95]) { const l = longRun(r); assert.equal(l.period, 1); near(l.values[0], fixedPoint(r), 1e-7); }
  for (const r of [3.05, 3.2, 3.4, 3.44]) { const l = longRun(r), c = twoCycle(r); assert.equal(l.period, 2, `r=${r}`); near(l.values[0], c.lo, 1e-7); near(l.values[1], c.hi, 1e-7); }
  // MathWorld: the cycle of 4 begins at 3.449490 and the cycle of 8 at 3.544090, the cycle of 16 at 3.564407
  for (const r of [3.46, 3.5, 3.54]) assert.equal(p(r), 4, `r=${r}`);
  for (const r of [3.547, 3.56]) assert.equal(p(r), 8, `r=${r}`);
  assert.equal(p(3.567), 16);
  const chaos = longRun(3.6); assert.equal(chaos.period, null); assert.equal(chaos.slow, false);
  // where a slope is −1 the orbit approaches very slowly, and the reading gives no period
  for (const r of [3, R_FOUR]) { const l = longRun(r); assert.equal(l.period, null, `r=${r}`); assert.equal(l.slow, true, `r=${r}`); }
});

test('the orbit starts at x₀ and follows f', () => {
  const x = orbit(3.2, .2, 50);
  assert.equal(x.length, 51); assert.equal(x[0], .2);
  for (let k = 0; k < 50; k++) assert.equal(x[k + 1], f(3.2, x[k]));
  assert.equal(stability(.5), 'attracting'); assert.equal(stability(-1.5), 'repelling'); assert.equal(stability(-1), 'neutral');
});
