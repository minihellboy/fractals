import test from 'node:test';
import assert from 'node:assert/strict';
import {CERTIFIED, touching, difference, unfold, crossings, bounds, tiltClasses, cantorPoints}
  from '../memory-lab/open/research/deeper/engine.mjs';
import {transitionBounds} from '../memory-lab/open/research/contributions/engine.mjs';

test('the certified pair of columns changes order exactly four times', () => {
  const z = crossings(CERTIFIED, 40, 40000);
  assert.equal(z.length, 4);
  for (const [got, want] of z.map((v, i) => [v, [0.5798088, 1.9250329, 2.7583600, 3.7906441][i]]))
    assert.ok(Math.abs(got - want) < 1e-6, `${got} vs ${want}`);
  // signs -, +, -, +, - at the sample points of the exact certificate (t is 1000 times theirs)
  const signs = [0.1, 1.25, 2.3, 3.3, 4.5].map(t => Math.sign(difference(CERTIFIED, t)));
  assert.deepEqual(signs, [-1, 1, -1, 1, -1]);
});

test('at the touching point the difference vanishes to order four', () => {
  const par = touching(), c4 = par.alpha * (4 - 3 * par.alpha) / 32 / 24;
  assert.ok(c4 < 0);
  for (const t of [0.02, 0.05]) {
    const ratio = difference(par, t) / t ** 4;
    assert.ok(Math.abs(ratio / c4 - 1) < 0.1, `t=${t} ratio=${ratio} c4=${c4}`);
  }
});

test('unfolding puts four simple zeros at the chosen places', () => {
  for (const eps of [0.25, 0.5, 0.8, 1]) {
    const par = unfold(eps);
    assert.ok(par.alpha > Math.log(3) / Math.log(2) && par.d > 0 && par.p < par.q);
    const z = crossings(par, 30, 30000);
    assert.equal(z.length, 4, `eps=${eps}`);
    z.forEach((v, i) => assert.ok(Math.abs(v - (i + 1) * eps) < 1e-4 * eps, `eps=${eps} zero ${v}`));
  }
  assert.throws(() => unfold(0.01), RangeError);
});

test('bounds: 3N - 8 or 3N - 9 from six maps on, and the two engines agree', () => {
  for (const [n, lo, hi] of [[3, 2, 2], [4, 2, 2], [5, 6, 6], [6, 10, 10], [7, 12, 20], [8, 16, 26], [9, 18, 38], [40, 112, 1406]]) {
    assert.deepEqual(bounds(n), {lower: lo, upper: hi});
    const b = transitionBounds(n);
    assert.equal(b.lower, lo); assert.equal(b.upper, hi);
  }
  for (let n = 3; n <= 500; n++) assert.ok(bounds(n).lower <= bounds(n).upper);
});

test('at every tilt at most one point of a block is between the two regimes', () => {
  let seed = 7;
  const rnd = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
  for (let k = 0; k < 4000; k++) {
    const s = 0.05 + 0.95 * rnd(), n = 1 + Math.floor(6 * rnd());
    const tilt = Math.min(Math.PI / 2 - 1e-12, Math.max(1e-300, 10 ** (-300 * rnd() ** 3)));
    const r = tiltClasses(s, n, tilt, -200 * rnd());
    assert.ok(r.between <= 1, `s=${s} n=${n} tilt=${tilt}`);
    // the classes are ordered: lacunary points come first (largest heights), then the rest
    const firstNot = r.classes.findIndex(c => c !== 'lacunary');
    assert.ok(firstNot === -1 || r.classes.slice(firstNot).every(c => c !== 'lacunary'));
  }
  assert.equal(tiltClasses(0.5, 3, 0, 0).lacunary, 0);
  assert.equal(tiltClasses(0.5, 3, Math.PI / 2, 0).lacunary, 8);
  assert.equal(tiltClasses(0.5, 3, 0, 0).between + tiltClasses(0.5, 3, Math.PI / 2, 0).between, 0);
});

test('the finite Cantor set has 2^n points with gaps at least lambda^n', () => {
  for (const s of [0.2, 0.5, 0.8, 1]) for (const n of [1, 3, 6]) {
    const y = cantorPoints(s, n), lambda = 2 ** (-1 / s);
    assert.equal(y.length, 2 ** n);
    const gap = Math.min(...y.slice(1).map((v, i) => v - y[i]));
    assert.ok(gap >= lambda ** n * (1 - 1e-9));
    assert.ok(y[0] === 0 && y.at(-1) < 1);
  }
});
