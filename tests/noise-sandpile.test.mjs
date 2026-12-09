import test from 'node:test';
import assert from 'node:assert/strict';
import {seededRandom} from '../memory-lab/noise/engine.mjs';
import {SIDE, LIMIT, makePile, grains, isStable, addGrain, createRelaxer, dropRandom, criticalPile, createRun, avalancheRun, logHistogram, fitSizes, FIT,
  createPointPile, pointPile, pileRadius, dropUntil, toppleSignal, signalSpectrum} from '../memory-lab/noise/engine-sandpile.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);

// The graph Laplacian on the grid with grains lost at the edge: final = start + grains added − 4u + Σ_neighbours u.
function laplacianHolds(L, start, added, u, final) {
  for (let i = 0; i < L * L; i++) {
    const x = i % L, y = (i - x) / L;
    let v = start[i] + added[i] - 4 * u[i];
    if (x > 0) v += u[i - 1]; if (x < L - 1) v += u[i + 1]; if (y > 0) v += u[i - L]; if (y < L - 1) v += u[i + L];
    if (v !== final[i]) return false;
  }
  return true;
}
const boundaryLoss = (L, u) => { let s = 0; for (let i = 0; i < L * L; i++) { const x = i % L, y = (i - x) / L; s += u[i] * ((x === 0) + (x === L - 1) + (y === 0) + (y === L - 1)); } return s; };

test('the worked example of Dhar (1999), section 2, shifted to heights 0 … 3', () => {
  // Dhar writes heights 1 … 4 and topples above 4; subtract 1 from every height to get the rule of this page.
  const start = [4, 2, 4, 3, 2, 3, 4, 4, 4, 1, 2, 2, 3, 1, 3, 4].map(v => v - 1);
  const end = [4, 3, 2, 1, 2, 4, 3, 2, 4, 1, 3, 3, 3, 1, 3, 4].map(v => v - 1);
  const pile = makePile(4, start), a = addGrain(pile, 1 * 4 + 2, true);
  assert.deepEqual([...pile.h], end);
  // his four pictures show topplings at (1,2), (0,2), (1,3) and (0,3): four topplings, one per cell
  assert.equal(a.size, 4); assert.equal(a.area, 4);
  assert.deepEqual(a.cells.slice().sort((p, q) => p - q), [2, 3, 6, 7]);
  // grains: 1 added; (0,2) loses 1 over the top, (1,3) 1 over the right, (0,3) 2 over the top and right corner
  assert.equal(a.lost, 4);
  assert.equal(grains(pile), start.reduce((s, v) => s + v, 0) + 1 - 4);
});

test('a single toppling, and the empty avalanche', () => {
  const pile = makePile(3, [0, 0, 0, 0, 3, 0, 0, 0, 0]), a = addGrain(pile, 4);
  assert.deepEqual([...pile.h], [0, 1, 0, 1, 0, 1, 0, 1, 0]); assert.equal(a.size, 1); assert.equal(a.lost, 0);
  const b = addGrain(pile, 0);
  assert.deepEqual([b.size, b.area, b.lost], [0, 0, 0]);
  // a corner cell sends 2 of its 4 grains off the grid
  const c = makePile(3, [3, 0, 0, 0, 0, 0, 0, 0, 0]), d = addGrain(c, 0);
  assert.deepEqual([...c.h], [0, 1, 0, 1, 0, 0, 0, 0, 0]); assert.equal(d.lost, 2);
});

test('conservation: grains dropped = grains on the grid + grains lost, at every step of a seeded run', () => {
  const pile = makePile(16), random = seededRandom(5);
  for (let k = 0; k < 4000; k++) {
    dropRandom(pile, 1, random);
    assert.equal(grains(pile) + pile.lost, pile.dropped, `after ${k + 1} grains`);
    assert.ok(isStable(pile));
  }
  const {pile: big} = criticalPile(SIDE, 1);
  assert.equal(big.dropped, 3 * SIDE * SIDE);
  assert.equal(grains(big) + big.lost, big.dropped);
  near(grains(big) / SIDE ** 2, 2.1, .05, 'the mean height of the critical pile');
});

test('the abelian property: queue, stack and random orders give the same grid and the same topplings per cell', () => {
  const cases = [];
  // the figure: a critical 32 × 32 pile with 16, 64 or 256 extra grains on the centre
  for (const seed of [1, 2, 3]) for (const extra of [16, 64, 256]) {
    const {pile} = criticalPile(32, seed), h = Int32Array.from(pile.h); h[16 * 32 + 16] += extra;
    cases.push([32, h]);
  }
  // random unstable piles: heights 0 … 9 everywhere
  for (const seed of [11, 12, 13]) { const r = seededRandom(seed), h = new Int32Array(20 * 20).map(() => Math.floor(r() * 10)); cases.push([20, h]); }
  for (const [L, h] of cases) {
    const queue = makePile(L, h), rq = createRelaxer(queue, 'queue').run();
    const stack = makePile(L, h), rs = createRelaxer(stack, 'stack').run();
    assert.ok(isStable(queue) && isStable(stack));
    assert.ok(same(queue.h, stack.h), 'same final grid'); assert.ok(same(rq.counts, rs.counts), 'same topplings per cell');
    assert.equal(rq.topplings, rs.topplings); assert.equal(queue.lost, stack.lost);
    for (const seed of [1, 2, 3, 4, 5]) {
      const other = makePile(L, h), ro = createRelaxer(other, 'random', seededRandom(seed)).run();
      assert.ok(same(other.h, queue.h) && same(ro.counts, rq.counts), `random order ${seed}`);
    }
    // the counts are the odometer u: final = start − 4u + Σ_neighbours u, and the lost grains leave over the edge
    assert.ok(laplacianHolds(L, h, new Int32Array(L * L), rq.counts, queue.h));
    assert.equal(queue.lost, boundaryLoss(L, rq.counts));
    assert.equal(grains(queue) + queue.lost, h.reduce((s, v) => s + v, 0));
  }
  // the numbers of the text: 16 grains on the centre of the pile of seed 1
  const {pile} = criticalPile(32, 1), h = Int32Array.from(pile.h); h[16 * 32 + 16] += 16;
  assert.equal(createRelaxer(makePile(32, h), 'queue').run().topplings, 1833);
});

test('addGrain counts every toppling, and the queue and the relaxer agree', () => {
  const {pile, random} = criticalPile(24, 7);
  for (let k = 0; k < 300; k++) {
    const i = Math.floor(random() * 24 * 24), before = Int32Array.from(pile.h), lost0 = pile.lost;
    const a = addGrain(pile, i, true);
    const other = makePile(24, before); other.h[i]++;
    const r = createRelaxer(other, 'stack').run();
    assert.ok(same(other.h, pile.h)); assert.equal(r.topplings, a.size); assert.equal(a.cells.length, a.size);
    assert.equal(new Set(a.cells).size, a.area); assert.equal(pile.lost - lost0, a.lost);
    const added = new Int32Array(24 * 24); added[i] = 1;
    assert.ok(laplacianHolds(24, before, added, r.counts, pile.h));
  }
});

test('avalanche sizes on the 64 × 64 grid: the fitted slopes quoted in the text (seed 1, 100,000 grains)', () => {
  const run = avalancheRun(SIDE, 1);
  assert.equal(run.sizes.length, 100000);
  const hs = logHistogram(run.sizes), ha = logHistogram(run.areas);
  // the densities are probabilities per size: summed over the integers of each bin, they add up to 1
  for (const h of [hs, ha]) {
    const widths = h.ns.map((c, k) => c / h.ys[k] / h.total);
    near(h.ys.reduce((s, y, k) => s + y * widths[k], 0), 1, 1e-9);
  }
  assert.equal(hs.total, run.sizes.filter(s => s > 0).length);
  assert.equal(hs.total, 43743);
  const fs = fitSizes(hs), fa = fitSizes(ha);
  assert.equal(fs.slope.toFixed(2), '-1.07'); assert.equal(fa.slope.toFixed(2), '-1.06');
  assert.ok(fs.bins >= 12, 'the fit uses two decades of bins');
  assert.equal(Math.max(...run.sizes), 14988);
  // other seeds give the same slope within 0.01
  for (const seed of [2, 3, 4]) near(fitSizes(logHistogram(avalancheRun(SIDE, seed).sizes)).slope, -1.07, .01, `seed ${seed}`);
  // the run is resumable: two halves give the same sizes
  const half = createRun(SIDE, 1).more(50000).more(50000);
  assert.ok(same(half.sizes, run.sizes));
  assert.deepEqual(FIT, {lo: 10, hi: 1000});
});

test('dropUntil gives the first avalanche of at least 300 topplings of the seeded run', () => {
  const run = avalancheRun(SIDE, 1, 2000), k = run.sizes.findIndex(s => s >= 300);
  const {pile, random} = criticalPile(SIDE, 1), a = dropUntil(pile, random, 300);
  assert.equal(a.grains, k + 1); assert.equal(a.size, run.sizes[k]); assert.equal(a.cells.length, a.size);
});

test('the pile from one point: exact topplings, no grain lost, the symmetry of the square, and the doubling', () => {
  const expected = {10: 20384, 12: 312768, 14: 4900462, 16: 77107818};
  let last = null;
  for (const k of [10, 12, 14, 16]) {
    const p = pointPile(2 ** k);
    assert.equal(p.topplings, expected[k], `topplings for 2^${k}`); assert.equal(p.lost, 0); assert.equal(grains(p), 2 ** k);
    assert.ok(p.h.every(v => v < LIMIT));
    const {L, h} = p, at = (x, y) => h[y * L + x];
    for (let y = 0; y < L; y++) for (let x = 0; x < L; x++) {
      const v = at(x, y);
      assert.ok(v === at(L - 1 - x, y) && v === at(x, L - 1 - y) && v === at(y, x), `symmetry at ${x}, ${y}`);
    }
    if (last) assert.ok(p.topplings / last.topplings > 15 && p.topplings / last.topplings < 16, 'four times the grains, 15 to 16 times the topplings');
    last = p;
  }
  assert.deepEqual([10, 12, 14, 16].map(k => pileRadius(pointPile(2 ** k))), [12, 24, 47, 94]);
  // one toppling at a time gives the same pile (the abelian property), on the same grid
  const one = pointPile(1024), slow = makePile(one.L); slow.h[one.R * one.L + one.R] = 1024;
  const r = createRelaxer(slow, 'queue').run();
  assert.ok(same(slow.h, one.h)); assert.equal(r.topplings, one.topplings);
  // the pile of 2n grains from the stable pile of n grains plus n more grains
  const cap = 2 ** 14, small = createPointPile(2 ** 12, cap); small.relax();
  const grown = createPointPile(3 * 2 ** 12, cap, small); grown.relax();
  const fresh = pointPile(2 ** 14, cap);
  assert.ok(same(grown.h, fresh.h)); assert.equal(grown.topplings, fresh.topplings); assert.equal(grown.n, 2 ** 14);
  // relaxing in slices changes nothing
  const sliced = createPointPile(2 ** 12); while (!sliced.relax(500));
  assert.ok(same(sliced.h, pointPile(2 ** 12).h));
});
test('the toppling signal joins the same avalanches as the grain-by-grain run, and its spectrum falls like f^−1.67', () => {
  const n = 1 << 16, V = toppleSignal(SIDE, 1, n);
  assert.ok(V.every(v => v >= 1 && Number.isInteger(v)));
  // the total of V is the total size of the first avalanches of the same seeded run (the last one cut off)
  const run = avalancheRun(SIDE, 1, 20000), total = V.reduce((s, v) => s + v, 0);
  const sizes = Array.from(run.sizes).filter(s => s > 0), T = V.totals, last = T.length - 1;
  assert.equal(T.length, V.avalanches);
  assert.deepEqual(T.slice(0, last), sizes.slice(0, last), 'every finished avalanche has the size of the grain-by-grain run');
  assert.ok(T[last] >= 1 && T[last] <= sizes[last], 'the last one is cut off, not longer');
  assert.equal(T.reduce((s, v) => s + v, 0), total);
  const sp = signalSpectrum(V);
  assert.equal(sp.slope.toFixed(2), '-1.67');
  for (const [L, seed] of [[32, 1], [64, 2], [64, 3], [128, 1], [128, 2]]) {
    const s = signalSpectrum(toppleSignal(L, seed, n)).slope;
    assert.ok(s > -1.75 && s < -1.55, `L = ${L}, seed ${seed}: slope ${s} between −1.75 and −1.55`);
  }
});
