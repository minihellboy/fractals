import test from 'node:test';
import assert from 'node:assert/strict';
import {columnPressure, twoColumns, lowestParts, expSum, scaledSum, signChanges, signChangeZeros, fromZeros,
  SIGN_EXAMPLES, derivativeNumerator, CERTIFIED_COLUMNS, gapsPoint, SIX_MAP_PIECES, pieceArea, totalArea, pieceAt}
  from '../memory-lab/open/research/four-crossings/engine.mjs';
import {CERTIFIED, touching, difference, unfold, crossings, bounds} from '../memory-lab/open/research/deeper/engine.mjs';

const close = (a, b, tol, msg) => assert.ok(Math.abs(a - b) <= tol, `${msg ?? ''} ${a} vs ${b}`);

test('a column pressure: value -log n / A at t = 0, increasing, concave; a homogeneous column gives a line', () => {
  close(columnPressure(0.6, [0.9, 1.2], 0), -Math.log(2) / 0.6, 1e-15);
  close(columnPressure(1.44, [2, 902, 1402], 0), -Math.log(3) / 1.44, 1e-15);
  const f = t => columnPressure(0.3, [0.32, 4.3], t);
  for (let t = 0.1; t < 3; t += 0.1) {
    assert.ok(f(t + 0.01) > f(t));
    assert.ok(f(t - 0.01) + f(t + 0.01) < 2 * f(t) + 1e-12, 'concave');
  }
  // equal heights: psi(t) = (B t - log 2) / A, a line
  for (const t of [0, 0.5, 2]) close(columnPressure(0.5, [0.7, 0.7], t), (0.7 * t - Math.log(2)) / 0.5, 1e-12);
});

test('first figure: two two-map columns, heights below widths, crossings 2 at b = 0.9, and 1 or 0 at the ends', () => {
  for (const c of twoColumns(0.9)) assert.ok(c.B.every(b => b > c.A));
  assert.throws(() => twoColumns(0.6), RangeError);
  const r = lowestParts(twoColumns(0.9), 0, 2.5);
  assert.equal(r.changes.length, 2);
  close(r.changes[0], 0.2726, 1e-3); close(r.changes[1], 1.7715, 1e-3);
  assert.deepEqual(r.parts.map(p => p.column), [0, 1, 0]);
  assert.equal(lowestParts(twoColumns(0.62), 0, 2.5).changes.length, 1);
  assert.equal(lowestParts(twoColumns(1.6), 0, 2.5).changes.length, 0);
  // the slider range of the figure never shows more than two crossings (the Lean theorem)
  for (let b = 0.62; b <= 1.6; b += 0.01) assert.ok(lowestParts(twoColumns(b), 0, 2.5).changes.length <= 2);
  // the plotted range: column 1 stays inside [-2.4, 3.6]
  for (let t = 0; t <= 2.5; t += 0.05) { const v = columnPressure(0.3, [0.32, 4.3], t); assert.ok(v > -2.4 && v < 3.6); }
});

test('Descartes examples: four changes and four zeros; four changes and no zero; one change and one zero', () => {
  const terms = c => c.map((v, i) => [i, v]);
  assert.deepEqual(SIGN_EXAMPLES.four, [1, -5.78, 9.83, -5.78, 1]);
  assert.equal(signChanges(terms(SIGN_EXAMPLES.four)), 4);
  const z = signChangeZeros(terms(SIGN_EXAMPLES.four));
  assert.equal(z.length, 4);
  [-1.2, -0.4, 0.4, 1.2].forEach((t, i) => close(z[i], t, 0.01));
  assert.equal(signChanges(terms(SIGN_EXAMPLES.none)), 4);
  assert.equal(signChangeZeros(terms(SIGN_EXAMPLES.none)).length, 0);
  for (let t = -6; t <= 6; t += 0.01) assert.ok(expSum(terms(SIGN_EXAMPLES.none), t) > 0);  // (x² − x + 1)² > 0
  assert.equal(signChanges(terms(SIGN_EXAMPLES.one)), 1);
  assert.equal(signChangeZeros(terms(SIGN_EXAMPLES.one)).length, 1);
  // fromZeros: the sum vanishes at the chosen points
  for (const t of [-1, 0.3, 2]) close(expSum(fromZeros([-1, 0.3, 2]).map((v, i) => [i, v]), t), 0, 1e-12);
  // zero coefficients are left out of the count; the scaled sum stays in [-1, 1]
  assert.equal(signChanges([[0, 1], [1, 0], [2, -1]]), 1);
  for (let t = -6; t <= 6; t += 0.5) assert.ok(Math.abs(scaledSum(terms([3, -7, 2, 9, -1]), t)) <= 1);
});

test('the rule holds on random sums with slider-sized coefficients (sign-change zeros found on [-9, 9])', () => {
  let seed = 7;
  const rand = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (let k = 0; k < 400; k++) {
    const c = Array.from({length: 5}, () => Math.round((rand() * 20 - 10) * 20) / 20);
    const terms = c.map((v, i) => [i, v]);
    assert.ok(signChangeZeros(terms, -9, 9).length <= signChanges(terms), String(c));
  }
});

test('the certified pair: E times 50/9 has the coefficients -2, -4502, 7998, -7002, 3498, 998 and three sign changes', () => {
  const E = derivativeNumerator(...CERTIFIED_COLUMNS);
  assert.deepEqual(E.map(([r]) => r), [3, 903, 1003, 1403, 1903, 2403]);
  [-2, -4502, 7998, -7002, 3498, 998].forEach((v, i) => close(E[i][1] * 50 / 9, v, 1e-9));
  assert.equal(signChanges(E), 3);
  close(CERTIFIED_COLUMNS[1].A / CERTIFIED_COLUMNS[0].A, 8 / 5, 1e-15);
});

test('the certified pair: signs -, +, -, +, - at the sample points, psi_1 < 0 at the last, normal form agrees', () => {
  const [c1, c2] = CERTIFIED_COLUMNS, d = t => columnPressure(c1.A, c1.B, t) - columnPressure(c2.A, c2.B, t);
  const want = [-1, 1, -1, 1, -1];
  assert.deepEqual([1 / 10000, 1 / 800, 23 / 10000, 33 / 10000, 45 / 10000].map(t => Math.sign(d(t))), want);
  // the points of the Lean file: t = -log x
  assert.deepEqual([9999 / 10000, 799 / 800, 9977 / 10000, 9967 / 10000, 1991 / 2000].map(x => Math.sign(d(-Math.log(x)))), want);
  const x = 1991 / 2000; assert.ok(x + x ** 1001 > 1 && columnPressure(c1.A, c1.B, 45 / 10000) < 0);
  // the normal form of the deeper engine is the same pair, with t multiplied by 1000
  assert.deepEqual(CERTIFIED, {alpha: 8 / 5, d: 0.0004, p: 0.9, q: 1.4});
  for (let t = 0.0002; t < 0.006; t += 0.0001) assert.equal(Math.sign(difference(CERTIFIED, 1000 * t)), Math.sign(d(t)), `t = ${t}`);
  const z = crossings(CERTIFIED, 5, 4000);
  assert.equal(z.length, 4);
  [0.580, 1.925, 2.758, 3.791].forEach((v, i) => close(z[i], v, 5e-4));
});

test('the touching point: alpha = log 3 / log 2, q = 2p, p² = 3 alpha / 8, d = alpha/2 - p; order four', () => {
  const par = touching(), {alpha, d, p, q} = par;
  close(alpha, Math.log(3) / Math.log(2), 1e-15);
  close(q, 2 * p, 1e-15); close(p * p, 3 * alpha / 8, 1e-15); close(d, alpha / 2 - p, 1e-15);
  close(difference(par, 0), 0, 1e-15);   // F(0) = log 3 - alpha log 2
  // cumulants of the uniform law on {0, p, q}: variance alpha / 4, third cumulant 0
  const mean = (p + q) / 3, m = k => ((0 - mean) ** k + (p - mean) ** k + (q - mean) ** k) / 3;
  close(m(2), alpha / 4, 1e-14); close(m(3), 0, 1e-14);
  close(m(4) - 3 * m(2) ** 2 + alpha / 8, alpha * (4 - 3 * alpha) / 32, 1e-14);   // F''''(0) = kappa_4 + alpha/8
  assert.ok(alpha * (4 - 3 * alpha) / 32 !== 0);
  const c4 = alpha * (4 - 3 * alpha) / 32 / 24;
  close(difference(par, 0.02) / 0.02 ** 4 / c4, 1, 0.1);
});

test('the unfolding slider (spacing 0.2 to 1) always shows four crossings', () => {
  for (let k = 20; k <= 100; k += 10) {
    const eps = k / 100, z = crossings(unfold(eps), 5.6 * eps, 4000);
    assert.equal(z.length, 4, `eps = ${eps}`);
    z.forEach((v, i) => close(v, (i + 1) * eps, 1e-3 * eps + 1e-6));
  }
});

test('the pieces of the verifier: 120 + 2, exact total area 1, small sector, the two marked points', () => {
  assert.equal(SIX_MAP_PIECES.length, 122);
  assert.equal(SIX_MAP_PIECES.filter(([k]) => k === 'V').length, 120);
  assert.equal(SIX_MAP_PIECES.filter(([k]) => k === 'P').length, 2);
  assert.deepEqual(totalArea(), [1n, 1n]);
  for (const [, rays] of SIX_MAP_PIECES) assert.ok(pieceArea(rays)[0] > 0n);
  // pressure pieces: 20 p <= b <= p + h <= b + p at every corner (the sector 0 < p < b/20, b < q < b + p)
  for (const [kind, rays] of SIX_MAP_PIECES) if (kind === 'P')
    for (const [b, p, h] of rays) assert.ok(20 * p <= b && b <= p + h && p + h <= b + p);
  const cert = gapsPoint(1, 0.9, 1.4);
  close(cert[0] + cert[1] + cert[2], 1, 1e-15);
  assert.equal(SIX_MAP_PIECES[pieceAt(cert)][0], 'V');
  const T = touching();
  assert.equal(SIX_MAP_PIECES[pieceAt(gapsPoint(1, T.p, T.q))][0], 'V');
  // the rectangle of Proposition 19 lies inside the triangle and away from the small sector
  for (const [p, q] of [[0.796, 1.496], [0.804, 1.504]]) assert.ok(pieceAt(gapsPoint(1, p, q)) >= 0);
});

test('the table of bounds: f(6) = 10, 12 <= f(7) <= 20, 16 <= f(8) <= 26, 18 <= f(9) <= 38', () => {
  assert.deepEqual([6, 7, 8, 9].map(n => [bounds(n).lower, bounds(n).upper]), [[10, 10], [12, 20], [16, 26], [18, 38]]);
  // f(6) <= max(10, 2 + 2Z) with Z = 4
  assert.equal(Math.max(10, 2 + 2 * 4), 10);
  // the earlier general bound N² − 5N + 8 at N = 6 is 14
  assert.equal(6 * 6 - 5 * 6 + 8, 14);
});
