// The mathematics behind the page "The spectrum at one point: five further results"
// (memory-lab/open/research/pointwise-further/).
import test from 'node:test';
import assert from 'node:assert/strict';
import {SETS, crossing, classicalRate, linesRate, lineRows, bestError, measuredRate, cuspCount, cuspGrowth, bernoulli, levelDim,
  TARGETS, block, blocks, carpet, columnMean, carpetSpectrum, carpetWhole, columnLevel, pieceCount, pieceCountSearch, CARPET, carpetCells}
  from '../memory-lab/open/research/pointwise-further/engine.mjs';

const near = (a, b, tol, text) => assert.ok(Math.abs(a - b) <= tol, `${text}: ${a} against ${b}`);

test('step 1: the crossing gives the classical exponents and the two formulas for the segments', () => {
  for (const alpha of [.1, .25, .5, 1, 2, 3]) {
    near(crossing(alpha, SETS.plane.G).rate, classicalRate(2, alpha), 1e-9, `plane, α = ${alpha}`);
    near(crossing(alpha, SETS.segment.G).rate, classicalRate(1, alpha), 1e-9, `segment, α = ${alpha}`);
    near(crossing(alpha, SETS.lines1.G).rate, linesRate(1, alpha), 1e-9, `heights 1/n, α = ${alpha}`);
    near(crossing(alpha, SETS.lines2.G).rate, linesRate(2, alpha), 1e-9, `heights 1/n², α = ${alpha}`);
  }
  near(linesRate(2, 1), 8 / 9, 1e-12, 'the value of the text');
  near(linesRate(1, 2), 1.2, 1e-12, 'the value of the text');
  assert.ok(linesRate(2, 1) < classicalRate(2, 1) && linesRate(2, 1) > classicalRate(1, 1));
});

test('step 1: 1/Λ = 1/(2α) + 1/(dimension at the crossing), and the exponent is at most that of the plane', () => {
  for (const key of Object.keys(SETS)) for (const alpha of [.2, .5, 1, 2.5]) {
    const c = crossing(alpha, SETS[key].G);
    near(1 / c.rate, 1 / (2 * alpha) + 1 / c.dim, 1e-7, `${key}, α = ${alpha}`);
    assert.ok(c.rate <= classicalRate(2, alpha) + 1e-9);
  }
  near(crossing(1, SETS.lines1.G).theta, .5, 1e-9, 'the corner of the profile is at θ = 1/2 for α = 1');
});

test('step 1: the exact errors on the grid show the predicted exponents', () => {
  near(measuredRate('lines1', .5), linesRate(1, .5), .02, 'heights 1/n, α = 0.5');
  near(measuredRate('lines1', 1), linesRate(1, 1), .02, 'heights 1/n, α = 1');
  near(measuredRate('lines2', .5), linesRate(2, .5), .02, 'heights 1/n², α = 0.5');
  near(measuredRate('lines2', 1), linesRate(2, 1), .04, 'heights 1/n², α = 1');
  near(measuredRate('segment', 1), 2 / 3, .01, 'one segment, α = 1');
  near(measuredRate('plane', 1), 1, .02, 'the plane, α = 1');
  assert.deepEqual([...lineRows(3, 1)], [0, 1, 2, 3, 4, 8]);
  const e = bestError(10, 1, lineRows(10, 1));
  assert.ok(e.window > 2 ** -10 && e.window < .5 && e.error > 0);
});

test('step 2: the count of the cusp agrees with a direct search and grows like the window to the power 1 + a', () => {
  for (const [u, v, a] of [[5, 1, 2], [6, 2, 1.5], [7, 0, 3], [4, 0, 1]]) {
    let n = 0; const H = 2 ** (u - v);
    for (let i = 0; i <= H; i++) for (let j = 0; j <= H; j++) if (j / 2 ** u <= (i / 2 ** u) ** a + 1e-12) n++;
    assert.equal(cuspCount(u, v, a).N, n, `u = ${u}, v = ${v}, a = ${a}`);
  }
  for (const a of [1.5, 2, 3]) near(cuspGrowth(16, 2, a), 1 + a, .05, `growth for a = ${a}`);
  near(cuspCount(14, 2, 2).estimate, 3, .05, 'the estimate from the distances, a = 2');
  assert.ok(cuspCount(14, 2, 2).estimate > 2, 'more than the dimension of the plane');
});

test('step 3: the level sets move on a straight line between the two known cases', () => {
  const B = bernoulli(.8);
  near(B.f(B.mean), 1, 1e-12, 'the classical spectrum is 1 at the mean');
  assert.equal(B.f(B.gmin), 0); assert.equal(B.f(B.gmax), 0);
  for (const theta of [0, .3, .5, .9, 1]) {
    near(levelDim(B, theta, B.gmax), theta, 1e-12, `the top level has the dimension θ = ${theta}`);
    near(levelDim(B, theta, B.mean), 1, 1e-12, 'continuous at the mean');
    for (const a of [B.gmin + .1, B.mean - .2, B.mean + .3, B.gmax - .05])
      near(levelDim(B, theta, a), theta * levelDim(B, 1, a) + (1 - theta) * levelDim(B, 0, a), 1e-12, 'straight line in θ');
  }
  near(levelDim(B, .5, 1.7219), .5 + .5 * .8813, 2e-4, 'the value of the simulation in the note');
  assert.equal(levelDim(B, 1, B.mean + .4), 1, 'θ = 1: full dimension above the mean');
});

test('step 4: a block has at most the points that its value allows', () => {
  for (const n of [2, 3, 4, 5]) for (const v of [0, .5, 1, 1.5, 1.99, 2]) {
    const b = block(v, n);
    assert.ok(b.value <= v + 1e-9 && b.value > v - 1 / n - 1e-9, `the value k/n is just below ${v}`);
    assert.ok(b.side ** 2 >= 2 ** b.k && b.side ** 2 <= 2 ** (b.k + 2) && b.side <= 2 ** n);
  }
  assert.deepEqual(block(2, 4), {k: 8, n: 4, value: 2, side: 16});
  assert.deepEqual(block(1, 4), {k: 4, n: 4, value: 1, side: 4});
  for (const key of Object.keys(TARGETS)) for (const level of [1, 2, 3, 4]) {
    const list = blocks(TARGETS[key].psi, level);
    assert.equal(list.length, 2 ** (level + 1));
    for (const b of list) assert.ok(b.value <= TARGETS[key].psi(b.x) + 1e-9 && (b.side - 1) / 2 ** b.n < 1);
  }
});

test('step 5: the numbers of the carpet and the two forms of the spectrum', () => {
  const c = CARPET;
  assert.deepEqual([c.C, c.N, c.M, c.Cmax], [[2, 1], 3, 2, 2]);
  near(c.gamma, Math.log(2) / Math.log(3), 1e-12, 'γ');
  near(c.box, 1.3691, 1e-4, 'box dimension'); near(c.assouad, 1.6309, 1e-4, 'Assouad dimension');
  for (const theta of [.01, .2, .4, .6, c.gamma, .7, .95]) near(carpetSpectrum(c, c.top, theta), carpetWhole(c, theta), 1e-12, `the largest mean gives the spectrum of the carpet, θ = ${theta}`);
  near(carpetSpectrum(c, .3, 1e-9), c.box, 1e-6, 'θ → 0 gives the box dimension at every point');
  near(carpetSpectrum(c, .3, c.gamma - 1e-9), carpetSpectrum(c, .3, c.gamma), 1e-6, 'continuous at γ');
  const typical = columnMean(c, [2 / 3, 1 / 3]);
  near(c.logmM + typical, 1.4206, 1e-4, 'the value at a typical point for θ ≥ γ');
  assert.ok(c.logmM + typical < c.assouad && c.logmM + typical > c.box);
  near(carpetSpectrum(c, 0, .8), 1, 1e-12, 'the value at the corner of the first page');
  const cells = carpetCells(c, 4);
  assert.equal(cells.length, 81);
  near(cells.reduce((s, r) => s + r[2] * r[3], 0), (3 / 6) ** 4, 1e-12, 'the area of the level 4');
});

test('step 5: at the points that are typical for equal chances the bound of the first page is reached', () => {
  // first page, step 6 (b): the points with spectrum at least g at the parameter θ have dimension at most (s0 − (1 − θ) g) / θ
  for (const c of [CARPET, carpet(3, 5, [[0, 0], [0, 2], [0, 4], [1, 1], [2, 3], [2, 0]])]) {
    const weights = c.C.map(k => k / c.N), mean = columnMean(c, weights);
    const entropy = -weights.filter(w => w > 0).reduce((s, w) => s + w * Math.log(w), 0);
    const measure = Math.log(c.N) / Math.log(c.n) + (1 / c.gamma - 1) * entropy / Math.log(c.n);     // the dimension of the measure
    for (const theta of [.1, .3, c.gamma]) near((c.box - (1 - theta) * carpetSpectrum(c, mean, theta)) / theta, measure, 1e-9, `m = ${c.m}, θ = ${theta}`);
  }
});

test('step 5: the product formula for the pieces agrees with a search', () => {
  const B = carpet(2, 3, [[0, 0], [0, 1], [1, 0]]), W = carpet(3, 5, [[0, 0], [0, 2], [0, 4], [1, 1], [2, 3], [2, 0]]);
  for (const c of [CARPET, B, W]) for (const cols of [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [c.m - 1, 0, c.m - 1, c.m - 1, 0, 0, c.m - 1, 0, 0, c.m - 1, 0, 0], [0, c.m - 1, 0, 0, c.m - 1, c.m - 1, 0, c.m - 1, 0, 0, c.m - 1, 0]])
    for (const [l, l2] of [[1, 2], [1, 3], [2, 3], [2, 5], [3, 4], [3, 6], [1, 6]]) {
      if (columnLevel(c, l2) > cols.length) continue;
      assert.equal(pieceCount(c, cols, l, l2), pieceCountSearch(c, cols, l, l2), `m = ${c.m}, l = ${l}, l2 = ${l2}, columns ${cols.slice(0, 6)}`);
    }
  assert.equal(pieceCount(B, [0, ...Array(11).fill(1)], 6, 16), 746496, 'the number of the note');
  assert.equal(pieceCount(B, [1, ...Array(11).fill(0)], 6, 16), 11943936, 'the number of the note for the neighbour');
});
