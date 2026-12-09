// The mathematics behind the page "The Assouad spectrum at one point" (memory-lab/open/research/pointwise-spectrum/).
import test from 'node:test';
import assert from 'node:assert/strict';
import {firstMerged, combRows, combCount, combSpectrum, combSeries, fitSlope, dust, dustCells, lowerEnvelope, upperEnvelope,
  EXAMPLES, checkRules, thirdRule, dyadic, familiesSpectrum, hiddenGrid, hiddenExponent, hiddenBest} from '../memory-lab/open/research/pointwise-spectrum/engine.mjs';

// The rows of the comb by direct search: every line 1/n in [lo, hi], and the bottom line.
function rowsBySearch(lo, hi, u) {
  const inv = 2 ** u, rows = new Set();
  if (lo <= 0 && hi >= 0) rows.add(0);
  for (let n = 1; n <= 4 * inv; n++) if (1 / n >= lo && 1 / n <= hi) rows.add(Math.floor(inv / n));
  return rows.size;
}

test('the rows of the comb agree with a direct search', () => {
  for (const u of [3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
    for (const [lo, hi] of [[-1, 1], [-.25, .25], [0, .1], [-.01, .01], [.05, .3], [.2, .21], [1 / 7 - .02, 1 / 7 + .02], [.3, 2]])
      assert.equal(combRows(lo, hi, u).rows, rowsBySearch(lo, hi, u), `u = ${u}, [${lo}, ${hi}]`);
});

test('the first merged line is the least n with n (n + 1) ≥ 2^u', () => {
  for (let u = 1; u <= 50; u++) { const n = firstMerged(u); assert.ok(n * (n + 1) >= 2 ** u && (n === 1 || (n - 1) * n < 2 ** u), `u = ${u}`); }
  assert.equal(firstMerged(8), 16);
});

test('the example of the text: θ = 0.25 and cells of side 1/256', () => {
  const c = combCount({theta: .25, u: 8});
  assert.equal(c.R, .25);
  assert.deepEqual(c.lines, [4, 15]);         // twelve separate lines
  assert.deepEqual(c.band, [0, 16]);
  assert.equal(c.rows, 29);
  assert.equal(c.cols, 129);
});

test('the slope of the count is the spectrum of the comb', () => {
  for (const theta of [.1, .25, .4, .6, .8]) {
    const {slope} = fitSlope(combSeries(theta).filter(p => p.u >= 30));
    assert.ok(Math.abs(slope - combSpectrum(theta)) < .05, `θ = ${theta}: slope ${slope}, spectrum ${combSpectrum(theta)}`);
  }
  assert.equal(combSpectrum(.5), 2);
  assert.ok(Math.abs(combSpectrum(.25) - 5 / 3) < 1e-12);
});

test('a point on another line sees one line in the end', () => {
  // on the line 1/4 and with θ = 0.25 the window holds one line from u = 17 on: the count is the number of columns
  for (const u of [18, 24, 40]) { const c = combCount({theta: .25, u, n0: 4}); assert.equal(c.rows, 1); assert.equal(c.N, c.cols); }
  const {slope} = fitSlope(combSeries(.25, {n0: 4}).filter(p => p.u >= 20));
  assert.ok(Math.abs(slope - 1) < .01, `slope ${slope}`);
  // while the window reaches the bottom line, the count is close to the count at the bottom
  assert.ok(combCount({theta: .25, u: 6, n0: 4}).rows >= combCount({theta: .25, u: 6}).rows);
});

test('the dust obeys the two counting rules', () => {
  const levels = 6, cells = dust(levels);
  assert.ok(cells.length > 300 && cells.length < 900, `${cells.length} squares`);
  // rule 1: a smaller window holds no more cells
  let last = Infinity;
  for (let m = 8; m >= 1; m--) { const n = dustCells(cells, levels, 4, {R: m / 16}).size; assert.ok(n <= last); last = n; }
  // rule 2: half the cell size gives at most four times the count, and at least the same count
  for (let level = 1; level < levels; level++) {
    const a = dustCells(cells, levels, level).size, b = dustCells(cells, levels, level + 1).size;
    assert.ok(b >= a && b <= 4 * a, `level ${level}: ${a} → ${b}`);
  }
});

test('the example functions obey the two rules', () => {
  for (const [key, {phi}] of Object.entries(EXAMPLES)) for (const d of [1, 2, 3]) {
    const r = checkRules(phi(d), d);
    assert.deepEqual(r, {range: true, rule1: true, rule2: true}, `${key}, d = ${d}`);
  }
  assert.equal(checkRules(t => 2 * t, 2).rule1 && checkRules(t => 2 * t, 2).rule2, false);   // rule 1 fails near θ = 1
  assert.equal(checkRules(t => t < .5 ? 2 : 0, 2).rule2, false);                              // a jump down breaks rule 2
});

test('the third rule separates the examples', () => {
  assert.equal(thirdRule(EXAMPLES.flat.phi(2)).ok, true);
  assert.equal(thirdRule(EXAMPLES.comb.phi(2)).ok, true);
  for (const key of ['line', 'drop', 'wave']) { const r = thirdRule(EXAMPLES[key].phi(2)); assert.equal(r.ok, false, key); assert.ok(r.gap > .02, `${key}: gap ${r.gap}`); }
  // for d (1 - θ) the pair η = θ² shows it: Φ(θ²) ≤ Φ(θ) fails
  const phi = EXAMPLES.line.phi(2), theta = .5, eta = .25;
  assert.ok((1 - eta) * phi(eta) > (theta - eta) * phi(eta / theta) + (1 - theta) * phi(theta));
});

test('the two envelopes are the least and the greatest function through a point', () => {
  const d = 2;
  for (const [t0, v] of [[.5, 1], [.3, 1.7], [.8, .4], [.5, 2], [.5, 0], [.15, 2]]) {
    const lo = t => lowerEnvelope(d, t0, v, t), hi = t => upperEnvelope(d, t0, v, t);
    assert.ok(Math.abs(lo(t0) - v) < 1e-12 && Math.abs(hi(t0) - v) < 1e-12);
    assert.deepEqual(checkRules(lo, d), {range: true, rule1: true, rule2: true}, `lower, ${t0}, ${v}`);
    assert.deepEqual(checkRules(hi, d), {range: true, rule1: true, rule2: true}, `upper, ${t0}, ${v}`);
    for (let i = 1; i < 100; i++) assert.ok(lo(i / 100) <= hi(i / 100) + 1e-12);
    // every example function with this value at t0 lies between them
    for (const {phi} of Object.values(EXAMPLES)) {
      const f = phi(d), w = f(t0);
      for (let i = 1; i < 100; i++) { const t = i / 100; assert.ok(lowerEnvelope(d, t0, w, t) <= f(t) + 1e-9 && f(t) <= upperEnvelope(d, t0, w, t) + 1e-9); }
    }
  }
  // the values d and 0 persist to the right
  assert.equal(lowerEnvelope(d, .5, 2, .9), 2);
  assert.equal(upperEnvelope(d, .5, 0, .9), 0);
});

test('the families of grids approach the target from below', () => {
  assert.deepEqual([0, 1, 2, 3, 4, 5, 6].map(dyadic), [1 / 2, 1 / 4, 3 / 4, 1 / 8, 3 / 8, 5 / 8, 7 / 8]);
  for (const {phi} of Object.values(EXAMPLES)) {
    const f = phi(2);
    let gap1 = 0, gap63 = 0;
    for (let i = 5; i <= 95; i++) {
      const t = i / 100;
      assert.ok(familiesSpectrum(2, f, 63, t) <= f(t) + 1e-9);
      assert.ok(familiesSpectrum(2, f, 63, t) >= familiesSpectrum(2, f, 7, t) - 1e-12);
      gap1 = Math.max(gap1, f(t) - familiesSpectrum(2, f, 1, t)); gap63 = Math.max(gap63, f(t) - familiesSpectrum(2, f, 63, t));
    }
    assert.ok(gap63 < .12 && gap63 < gap1 / 4, `gaps ${gap1}, ${gap63}`);
  }
});

test('the hidden set: every point loses its crowding, the best centre does not', () => {
  assert.deepEqual(hiddenGrid(3), {k: 3, E: 11, T: 55});
  const theta = .5;
  // at the corner of grid 3 the exponent is close to 2 when the cells are as small as the spacing, and 0 much later
  assert.ok(hiddenExponent({theta, u: 55, centre: 3}) > 1.95);
  assert.equal(hiddenExponent({theta, u: 200, centre: 3}), 0);
  // at the point 0 it goes to 0
  assert.ok(hiddenExponent({theta, u: 60, centre: 'zero'}) < .2);
  assert.ok(hiddenExponent({theta, u: 400, centre: 'zero'}) < .05);
  // a window inside grid 3 is full while the cells are larger than the spacing: from u = E/θ = 22 to u = T = 55
  for (const u of [24, 40, 55]) assert.ok(hiddenExponent({theta, u, centre: 3}) > 1.95, `u = ${u}`);
  // the best centre stays at 2: each grid takes over from the one before
  for (const k of [2, 3, 4, 5, 6]) assert.ok(hiddenBest({theta, u: hiddenGrid(k).T}) > 1.95, `grid ${k}`);
  for (let u = 30; u <= 450; u += 7) assert.ok(hiddenBest({theta, u}) > 1.9, `u = ${u}`);
  // for a small θ the first grids do not reach 2, the later ones do
  assert.ok(hiddenBest({theta: .2, u: hiddenGrid(1).T}) < 1.9);
  assert.ok(hiddenBest({theta: .2, u: hiddenGrid(4).T}) > 1.95);
});
