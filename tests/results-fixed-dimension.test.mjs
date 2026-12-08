import test from 'node:test';
import assert from 'node:assert/strict';
import {knownBands, pairFloor, realizable, cantorByAddress, cantorGraph, shadow, digitSet, range,
  squareExample, approachingHalf} from '../memory-lab/open/research/fixed-dimension/engine.mjs';

const close = (x, y, tol = 1e-12) => assert.ok(Math.abs(x - y) <= tol, `${x} vs ${y}`);

test('the three known rules as bands of values', () => {
  assert.deepEqual(knownBands(1), {floor: 0, half: 0.5, wu: 1});
  assert.deepEqual(knownBands(0.6), {floor: 0, half: 0.3, wu: 0.6});
  const b = knownBands(1.5); close(b.floor, 0.5); close(b.half, 0.75); close(b.wu, 1);
  assert.deepEqual(knownBands(2), {floor: 1, half: 1, wu: 1});
  assert.deepEqual(pairFloor(1, 0.3), {allowed: true, others: 0.7});
  assert.equal(pairFloor(1.5, 0.4).allowed, false);
  assert.equal(pairFloor(1.5, 0.5).allowed, true);
});

test('three shadows of value 1/2 at dimension 1 are excluded by Theorem 9', () => {
  const r = realizable(1, [0.5, 0.5, 0.5]);
  assert.equal(r.ok, false); assert.equal(r.rule, 'three'); assert.equal(r.source, 'Theorem 9');
  const s = realizable(1, [0.5, 0.5, 0.6]);
  assert.equal(s.ok, true); assert.equal(s.build, 'tight'); assert.equal(s.source, 'Theorem 10');
  // Theorem 9 needs 0 < b: a Cantor set on a line has the shadows 0, a, a
  assert.equal(realizable(0.7, [0, 0.7, 0.7]).ok, true);
  // ... and c < 1: C_b × [0, 1] has the shadows b, 1, 1
  assert.equal(realizable(1.3, [0.3, 1, 1]).ok, true);
  // ... and a tight pair: the graph of Theorem 7 has the shadows b' < a, a, a
  assert.equal(realizable(0.7, [0.4, 0.7, 0.7]).ok, true);
});

test('the pair bound and the zero case', () => {
  // two perpendicular zero shadows and the value 1 elsewhere: only dimension 0
  assert.equal(realizable(1, [0, 0]).ok, false);
  assert.equal(realizable(1, [0, 0]).rule, 'pair');
  assert.equal(realizable(0, [0, 0]).ok, true);
  // Theorem 6: one zero, the other values have infimum b; exactly the dimensions [0, b]
  for (const a of [0, 0.3, 0.7]) assert.equal(realizable(a, [0, 0.7, 0.9]).ok, true);
  assert.equal(realizable(0.71, [0, 0.7, 0.9]).ok, false);
  assert.equal(realizable(0.7, [0, 0.7]).source, 'Theorem 6');
  // Theorem 7: one exceptional direction; realizable iff its value is at least a − 1
  assert.equal(realizable(1.4, [0.4]).ok, true);
  assert.equal(realizable(1.4, [0.39]).ok, false);
  assert.equal(realizable(0.8, [0.1]).ok, true);
  // dimension 2 forces the constant profile 1
  assert.equal(realizable(2, []).ok, true);
  assert.equal(realizable(2, [0.99]).ok, false);
  // two special directions, a in (0, 2): exactly b + c ≥ a (Theorem 10 with d = 1)
  assert.equal(realizable(0.8, [0.4, 0.4]).ok, true);
  assert.equal(realizable(0.8, [0.39, 0.4]).ok, false);
});

test('any finite number of directions: only the three smallest values decide', () => {
  assert.equal(realizable(1, [0.5, 0.5, 0.51, 0.51, 0.51, 0.51]).ok, true);
  assert.equal(realizable(1, [0.9, 0.5, 0.5, 0.5, 0.9, 0.9]).ok, false);
  assert.equal(realizable(1, [0.6, 0.6, 0.6, 0.6, 0.6, 0.6]).ok, true);
  assert.equal(realizable(1, [0.6, 0.6, 0.6, 0.6, 0.6, 0.6]).build, 'slack');
  assert.equal(realizable(1.2, [0.6, 0.6, 0.6, 0.6]).source, 'Theorem 9');
  assert.equal(realizable(1.2, [0.6, 0.6, 0.61, 0.6]).ok, false);
  assert.equal(realizable(1.2, [0.6, 0.61, 0.61, 0.61]).ok, true);
  assert.equal(realizable(1.2, [0.6, 0.61, 0.61, 0.61]).source, 'Theorem 17');
  // the order of the values does not matter
  assert.deepEqual(realizable(1, [0.7, 0.3, 1]).v, [0.3, 0.7, 1]);
  // each finite part of the example of Theorem 18 passes the test
  for (const a of [0.5, 1, 1.5]) for (const n of [1, 3, 6, 20]) {
    const v = approachingHalf(a, n);
    assert.equal(v.length, n);
    assert.ok(v.every(x => x > a / 2 && x < 1));
    assert.equal(realizable(a, v).ok, true);
  }
  close(approachingHalf(1, 2)[0], 0.5 + 0.5 / 2); close(approachingHalf(1, 2)[1], 0.5 + 0.5 / 3);
});

test('the Cantor sets C_s and the graph of Theorem 7', () => {
  const c = cantorByAddress(0.5, 3); // ratio 1/4
  assert.deepEqual(c.slice(0, 4).map(x => +x.toFixed(12)), [0, 0.046875, 0.1875, 0.234375]);
  close(c[7], 0.75 * (1 + 1 / 4 + 1 / 16));
  const one = cantorByAddress(1, 4); // C_1 is [0, 1]: the dyadic points
  assert.deepEqual(one, range(16).map(i => i / 16));
  const g = cantorGraph(0.8, 0.4, 6);
  assert.equal(g.length, 64);
  assert.deepEqual(shadow(g, 0).map(x => +x.toFixed(12)), cantorByAddress(0.4, 6).map(x => +x.toFixed(12)));
  assert.deepEqual(shadow(g, Math.PI / 2).map(x => +x.toFixed(12)), cantorByAddress(0.8, 6).map(x => +x.toFixed(12)));
  // g is Lipschitz with a constant (λ_b/λ_a)^n/(1 − 2λ_a) on level-n cylinders
  const la = 2 ** (-1 / 0.8), lb = 2 ** (-1 / 0.4);
  let worst = 0;
  for (let i = 0; i < 64; i++) for (let j = 0; j < 64; j++) if (i !== j)
    worst = Math.max(worst, Math.abs(g[i][0] - g[j][0]) / Math.abs(g[i][1] - g[j][1]));
  assert.ok(worst <= 1 / (1 - 2 * la) + 1e-12, `${worst}`);
  assert.ok(lb < la);
});

test('the square example A_L × A_L', () => {
  for (const L of [2, 3, 5, 8]) {
    const e = squareExample(L);
    close(e.axis, 0.5); close(e.set, 1);
    assert.equal(e.sumDigits, 2 * L - 1);
    assert.ok(e.sum > 0.5);
    const A = digitSet(range(L), L * L, 2), S = digitSet(range(2 * L - 1), L * L, 2);
    assert.equal(A.length, L ** 2);
    // A + A at level 2 is the digit set with the digits 0, …, 2L − 2: no carries
    const sums = new Set(); for (const x of A) for (const y of A) sums.add((x + y).toFixed(12));
    assert.deepEqual([...sums].sort(), [...new Set(S.map(x => x.toFixed(12)))].sort());
    assert.equal(sums.size, (2 * L - 1) ** 2);
  }
  close(squareExample(2).sum, Math.log(3) / Math.log(4));
  assert.equal(squareExample(2).sum.toFixed(3), '0.792');
  assert.equal(squareExample(3).sum.toFixed(3), '0.732');
  assert.equal(squareExample(8).sum.toFixed(3), '0.651');
  // the gain over 1/2 tends to 0, like a constant times 1/log L
  assert.ok(squareExample(1000).sum - 0.5 < 0.06);
});
