import test from 'node:test';
import assert from 'node:assert/strict';
import {FORMS, shadow, shadowSizes, countRatio, entropy, entropyRatio, RUZSA, square, witness15, bestInSquare,
  BOUNDS, constantAt, cover, rowSet, ballAndStrip} from '../memory-lab/open/research/local-shadows/engine.mjs';

test('the six pairs of {0, 1, 3}: three shadows of 3 points, six differences', () => {
  assert.deepEqual(shadow(RUZSA, FORMS[0].f), [0, 1, 3]);
  assert.deepEqual(shadow(RUZSA, FORMS[1].f), [0, 1, 3]);
  assert.deepEqual(shadow(RUZSA, FORMS[2].f), [1, 3, 4]);
  assert.deepEqual(shadow(RUZSA, FORMS[3].f), [-3, -2, -1, 1, 2, 3]);
  assert.deepEqual(shadowSizes(RUZSA), {x: 3, y: 3, sum: 3, diff: 6, x2y: 6});
  assert.ok(Math.abs(countRatio(RUZSA) - Math.log(6) / Math.log(3)) < 1e-15);
  assert.equal(countRatio(RUZSA).toFixed(4), '1.6309');
  // with x + 2y as a fourth input the ratio drops to 1
  assert.equal(countRatio(RUZSA, ['x', 'y', 'sum', 'x2y']), 1);
  // the constants of Katz and Tao are not reached
  assert.ok(countRatio(RUZSA) < 11 / 6 && countRatio(RUZSA, ['x', 'y', 'sum', 'x2y']) < 7 / 4);
});

test('the lattice square has three shadows L, L, 2L − 1', () => {
  for (const L of [2, 3, 5, 8]) {
    const n = shadowSizes(square(L));
    assert.equal(n.x, L); assert.equal(n.y, L); assert.equal(n.sum, 2 * L - 1); assert.equal(n.diff, 2 * L - 1);
    assert.equal(square(L).length, L * L);
  }
});

test('the best subset of {0..3}² gives log 6 / log 3, as arithmetic_shadows.py reports', () => {
  const {best, set} = bestInSquare(4);
  assert.equal(best.toFixed(4), '1.6309');
  assert.deepEqual(new Set(set.map(String)), new Set(RUZSA.map(String)));
});

test('the 15-point law of Corollary 25a has entropy ratio 1.7789888414…', () => {
  const {points, weights} = witness15();
  assert.equal(points.length, 15);
  assert.ok(Math.abs(weights.reduce((a, b) => a + b, 0) - 1) < 1e-15);
  assert.ok(weights.every(w => w > 0));
  assert.deepEqual(shadowSizes(points), {x: 8, y: 8, sum: 2, diff: 15, x2y: 9});
  const r = entropyRatio(points, weights);
  assert.ok(r > 1.7789888414 && r < 1.7789888415, String(r));
  // the uniform weights on the same 15 points give only log 15 / log 8
  assert.ok(Math.abs(countRatio(points) - Math.log(15) / Math.log(8)) < 1e-15);
  // uniform weights: the entropy of a shadow is the log of its size when the shadow is injective
  const u = points.map(() => 1 / 15);
  assert.ok(Math.abs(entropy(points, u, FORMS[3].f) - Math.log(15)) < 1e-12);
});

test('the table of bounds', () => {
  const v = BOUNDS.map(b => b.value);
  assert.ok(v.every((x, i) => i === 0 || x > v[i - 1]), 'increasing');
  assert.equal(BOUNDS[0].value.toFixed(4), '1.6309');
  assert.equal(BOUNDS[4].value.toFixed(10), '1.8263483657');
  assert.ok(Math.abs(BOUNDS[5].value - 11 / 6) < 1e-15);
  assert.ok(BOUNDS[3].value > 1.77898884142069 && BOUNDS[3].value < 1.7789888414207);
});

test('λ(a) = min{λ, 2/a}: the corner lies between 1.0951 and 1.1242', () => {
  const lo = BOUNDS[3].value, hi = BOUNDS[4].value;
  assert.equal((2 / hi).toFixed(4), '1.0951');
  assert.equal((2 / lo).toFixed(4), '1.1242');
  assert.equal(constantAt(2, lo), 1);
  assert.equal(constantAt(1, lo), lo);
  assert.equal(constantAt(1.5, hi), 2 / 1.5);
});

test('ball and strip: one row in the ball, every row in the strip', () => {
  assert.equal(cover([0, 0.5, 1, 1.2], 0.6), 2);
  const pts = rowSet(), c = pts[2];
  const flat = ballAndStrip(pts, c, 0.07, 0, 0.004);
  assert.equal(flat.ball.length, 5); assert.equal(flat.nBall, 5);
  assert.equal(flat.nStrip, 27);
  const up = ballAndStrip(pts, c, 0.07, Math.PI / 2, 0.004);
  assert.equal(up.nBall, 1); assert.equal(up.nStrip, 1);
  // the ball part always casts at most as much as the strip
  for (let t = 0; t < Math.PI; t += 0.05) {
    const s = ballAndStrip(pts, c, 0.07, t, 0.004);
    assert.ok(s.ball.length <= s.strip.length);
  }
});
