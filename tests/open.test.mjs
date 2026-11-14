import test from 'node:test';
import assert from 'node:assert/strict';
import {WAVES, sampleGraph, closeUp, columnRanges, stabbing, meanCrossings, crossingProfile, sliceGrowth, growthRate, sliceColumns, fattestWindow, squaresInWindow, allTaller, windowGrowth, holderExponent, graphBoxDimension, typicalSlice, graphSpectrum, holderSpectrumBound, heightDensity, largestShare, sliceGrid} from '../memory-lab/open/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) < tol, `${what} ${x} is not within ${tol} of ${y}`);
const GOLDEN = (1 + Math.sqrt(5)) / 2;

test('the samples are the values of the infinite sum', () => {
  for (const [wave, a, b, depth] of [['cos', .7, 3, 6], ['tent', .6, 2, 10], ['cos', .5, 4, 5], ['tent', GOLDEN / 8, 8, 4]]) {
    const n = b ** depth, samples = sampleGraph({wave, a, b, depth});
    assert.equal(samples.length, n);
    for (const k of [0, 1, 7, Math.floor(n / 3), n - 1]) {
      // the sum itself, with b^j·k reduced modulo n in whole numbers
      let direct = 0, r = k;
      for (let j = 0; j < 300; j++) { direct += a ** j * WAVES[wave](r / n); r = r * b % n; }
      near(samples[k], direct, 1e-9, `${wave} at ${k}/${n}:`);
    }
  }
  near(WAVES.tent(.3), .3, 1e-15); near(WAVES.tent(.8), .2, 1e-15); near(WAVES.tent(2.25), .25, 1e-15); near(WAVES.cos(.5), -1, 1e-15);
});

test('exponents: a = b^−α, box dimension 2 − α, an average slice 1 − α', () => {
  near(holderExponent(.5, 4), .5, 1e-12); near(graphBoxDimension(.5, 4), 1.5, 1e-12); near(typicalSlice(.5, 4), .5, 1e-12);
  near(graphBoxDimension(GOLDEN / 8, 8), 1 + Math.log(GOLDEN) / Math.log(8), 1e-12);
  assert.equal(graphBoxDimension(.4, 2), 1, 'no roughness when a·b ≤ 1');
});

test('the largest number of intervals with a common point', () => {
  assert.deepEqual(stabbing(Float64Array.of(0, 1, 2), Float64Array.of(2, 3, 4)), {count: 3, at: 2});
  assert.equal(stabbing(Float64Array.of(0, 2, 4), Float64Array.of(1, 3, 5)).count, 1);
  assert.equal(stabbing(Float64Array.of(0, 0, 0, 5), Float64Array.of(1, 1, 1, 6)).count, 3);
  assert.equal(stabbing(Float64Array.of(0, 1), Float64Array.of(1, 2)).count, 2, 'intervals that touch meet');
  assert.deepEqual(sliceColumns(Float64Array.of(0, 1, 2), Float64Array.of(2, 3, 4), 1.5), [0, 1]);
});

test('columns: ranges include both ends, and a run of columns agrees with the whole', () => {
  const values = closeUp(sampleGraph({wave: 'tent', a: .7, b: 2, depth: 10}));
  assert.equal(values.length, 1025); assert.equal(values[1024], values[0], 'the function has period 1');
  const all = columnRanges(values, 2, 4), part = columnRanges(values, 2, 4, 5, 3);
  assert.equal(all.lo.length, 16);
  for (let j = 0; j < 3; j++) { assert.equal(part.lo[j], all.lo[5 + j]); assert.equal(part.hi[j], all.hi[5 + j]); }
  for (let j = 0; j + 1 < 16; j++) assert.ok(all.hi[j] >= all.lo[j + 1] && all.lo[j] <= all.hi[j + 1], 'neighbouring columns share a point of the graph');
  assert.throws(() => columnRanges(values, 2, 11), RangeError);
  const tilted = closeUp(sampleGraph({wave: 'tent', a: .7, b: 2, depth: 6}), {tilt: 2});
  near(tilted[64] - tilted[0], 2, 1e-12, 'a tilt of 2 raises the right end by 2:');
});

test('a smooth wave: no line meets more than a few columns, at any level', () => {
  const values = closeUp(sampleGraph({wave: 'cos', a: 0, b: 2, depth: 14}));
  for (let level = 3; level <= 9; level++) {
    const {lo, hi} = columnRanges(values, 2, level), {count} = stabbing(lo, hi);
    assert.ok(count >= 2 && count <= 4, `level ${level}: ${count}`);
  }
});

test('the profile of counts adds up to the total height of the columns', () => {
  const values = closeUp(sampleGraph({wave: 'cos', a: .7, b: 2, depth: 14})), {lo, hi} = columnRanges(values, 2, 8);
  let total = 0, min = Infinity, max = -Infinity;
  for (let j = 0; j < lo.length; j++) { total += hi[j] - lo[j]; min = Math.min(min, lo[j]); max = Math.max(max, hi[j]); }
  const bins = 4000, profile = crossingProfile(lo, hi, bins, [min, max]);
  near(profile.reduce((s, c) => s + c, 0) * (max - min) / bins / total, 1, .02, 'sum of the profile against the total height:');
  near(meanCrossings(lo, hi), total / (max - min), 1e-12);
  assert.ok(Math.max(...profile) <= stabbing(lo, hi).count);
});

test("Yu's example: the fattest slice outgrows the average slice, as his theorem demands", () => {
  const a = GOLDEN / 8, rows = sliceGrowth({wave: 'tent', a, b: 8, depth: 6, spare: 2});
  assert.deepEqual(rows.map(r => r.fattest), [4, 10, 32, 88]);
  near(typicalSlice(a, 8), .2314, 1e-4);
  assert.ok(growthRate(rows, 'fattest', 1, 3) > 1 / 3, `fattest slice grows like ${growthRate(rows, 'fattest', 1, 3)}`);
  near(growthRate(rows, 'mean', 1, 3), typicalSlice(a, 8), .03, 'average slice:');
  assert.ok(rows[3].fattest / rows[3].mean > 6);
});

test('the Weierstrass function with b = 2: the average slice grows like 1 − α and the fattest stays a few times larger', () => {
  const rows = sliceGrowth({wave: 'cos', a: .7, b: 2, depth: 17, spare: 6});
  near(growthRate(rows, 'mean', 5, 10), typicalSlice(.7, 2), .02, 'average slice:');
  for (const r of rows.slice(6)) assert.ok(r.fattest / r.mean > 2.2 && r.fattest / r.mean < 4.5, `level ${r.level}: ratio ${r.fattest / r.mean}`);
  // The chapter prints counts from 2^25 samples. Fewer samples miss some of the height of a column,
  // so they can only count fewer columns: the counts here stay below those and within a tenth of them.
  [44, 62, 96, 148, 216].forEach((printed, i) => { const seen = rows[6 + i].fattest; assert.ok(seen <= printed && seen >= .9 * printed, `level ${7 + i}: ${seen} against ${printed}`); });
});

test('lines of opposite tilt meet the same number of columns: both waves are even about ½', () => {
  for (const wave of ['cos', 'tent']) {
    const samples = sampleGraph({wave, a: .7, b: 2, depth: 13});
    for (const tilt of [.5, 2]) for (const level of [5, 8]) {
      const up = columnRanges(closeUp(samples, {tilt}), 2, level), down = columnRanges(closeUp(samples, {tilt: -tilt}), 2, level);
      assert.equal(stabbing(up.lo, up.hi).count, stabbing(down.lo, down.hi).count);
    }
  }
});

test('windows: the fattest window never holds more than its columns, and the whole graph is one window', () => {
  const values = closeUp(sampleGraph({wave: 'cos', a: .7, b: 2, depth: 15})), {lo, hi} = columnRanges(values, 2, 9);
  assert.deepEqual(fattestWindow(lo, hi, 512).count, stabbing(lo, hi).count);
  let last = Infinity;
  for (const width of [256, 64, 16, 4]) {
    const w = fattestWindow(lo, hi, width);
    assert.ok(w.count <= width && w.count <= last && w.count >= 2); last = w.count;
    assert.equal(sliceColumns(lo.subarray(w.window * width, (w.window + 1) * width), hi.subarray(w.window * width, (w.window + 1) * width), w.at).length, w.count, 'the line that is reported meets that many columns');
  }
});

test('step 2 of the proof: with tall mesh columns, squares = (R/r) × columns met, up to a factor between ½ and 4', () => {
  let checked = 0, short = 0;
  for (const [wave, a, b, depth, top] of [['cos', .7, 2, 16, 11], ['tent', .8, 2, 16, 11], ['cos', .5, 3, 10, 7], ['tent', .6, 4, 8, 5]]) {
    const values = closeUp(sampleGraph({wave, a, b, depth}));
    for (let n = 2; n <= top; n++) {
      const {lo, hi} = columnRanges(values, b, n);
      for (let m = 0; m < n; m++) {
        const width = b ** (n - m), R = b ** -m, r = b ** -n, w = fattestWindow(lo, hi, width), first = w.window * width;
        const quotient = squaresInWindow(lo, hi, first, width, w.at - R / 2, R, r) / (width * w.count);
        if (!allTaller(lo, hi, first, width, R)) { short++; continue; }
        assert.ok(quotient >= .5 && quotient <= 4, `${wave} a=${a} b=${b}, window ${m}, mesh ${n}: quotient ${quotient}`);
        checked++;
      }
    }
  }
  assert.ok(checked > 40, `${checked} pairs with tall mesh columns`); assert.ok(short > 20, 'and pairs where the mesh is too fine for the bound');
});

test('the table of windows marks the pairs with n ≤ m / α and carries the average for the whole graph', () => {
  const rows = windowGrowth({wave: 'cos', a: .7, b: 2, depth: 13, spare: 4}), alpha = holderExponent(.7, 2);
  assert.equal(rows.length, 9 * 10 / 2);
  for (const r of rows) { assert.equal(r.admissible, r.n <= r.m / alpha); assert.equal(r.ratio, 2 ** (r.n - r.m)); assert.equal(r.mean === undefined, r.m > 0); }
  const whole = rows.filter(r => r.m === 0), slices = sliceGrowth({wave: 'cos', a: .7, b: 2, depth: 13, spare: 4});
  assert.deepEqual(whole.map(r => r.count), slices.map(r => r.fattest));
  assert.ok(rows.some(r => r.admissible && r.n - r.m >= 4));
});

test('step 3 of the proof: with a mesh finer than the tall one, squares = (R/r*) × columns met × (r*/r)^(2 − α), up to a constant', () => {
  let pairs = 0, low = Infinity, high = 0;
  for (const [wave, a, b, depth, top] of [['cos', .7, 2, 18, 12], ['tent', .8, 2, 18, 12], ['cos', .5, 3, 11, 8], ['tent', .6, 4, 9, 6]]) {
    const values = closeUp(sampleGraph({wave, a, b, depth})), alpha = holderExponent(a, b), ranges = [null];
    for (let n = 1; n <= top; n++) ranges.push(columnRanges(values, b, n));
    for (let m = 1; m < top - 2; m++) {
      // the finest mesh whose columns, in its own fattest window, are all taller than the window is wide
      const R = b ** -m; let star = 0, fat = null;
      for (let n = m + 1; n <= top; n++) { const w = fattestWindow(ranges[n].lo, ranges[n].hi, b ** (n - m)); if (allTaller(ranges[n].lo, ranges[n].hi, w.window * b ** (n - m), b ** (n - m), R)) { star = n; fat = w; } }
      if (!star) continue;
      for (let n = star + 1; n <= top; n++) {
        const width = b ** (n - m), squares = squaresInWindow(ranges[n].lo, ranges[n].hi, fat.window * width, width, fat.at - R / 2, R, b ** -n);
        const quotient = squares / (b ** (star - m) * fat.count * b ** ((n - star) * (2 - alpha)));
        low = Math.min(low, quotient); high = Math.max(high, quotient); pairs++;
      }
    }
  }
  assert.ok(pairs >= 30, `${pairs} pairs`); assert.ok(low > .3 && high < 1.6, `quotient between ${low} and ${high}`);
});

test('the spectrum: box dimension at θ = 0, the Assouad dimension from θ = α on, and the known bound when A = 2', () => {
  for (const [alpha, A] of [[.5146, 1.689], [.7686, 4 / 3], [.3, 2], [.6, 1.4]]) {
    const D = 2 - alpha;
    near(graphSpectrum(1e-9, alpha, A), D, 1e-6); near(graphSpectrum(alpha, alpha, A), A, 1e-12); assert.equal(graphSpectrum(.99, alpha, A), A);
    near(graphSpectrum(alpha - 1e-9, alpha, A), A, 1e-6, 'no jump at the corner:');
    let last = D; for (let t = .01; t < 1; t += .01) { const v = graphSpectrum(t, alpha, A); assert.ok(v >= last - 1e-12 && v <= A + 1e-12 && v <= holderSpectrumBound(t, alpha) + 1e-12); last = v; }
  }
  // A = 2: the bound of Chrontsios Garitsis and Tyson, which is also the spectrum of a typical Hölder graph (Feng and Fraser)
  for (const [theta, alpha] of [[.2, .5], [.1, .3], [.45, .7]]) { near(graphSpectrum(theta, alpha, 2), (2 - alpha - theta) / (1 - theta), 1e-12); near(holderSpectrumBound(theta, alpha), 2 - (alpha - theta) / (1 - theta), 1e-12); }
  assert.equal(holderSpectrumBound(.6, .5), 2);
  // A = D: no corner at all
  for (const theta of [.1, .4, .9]) near(graphSpectrum(theta, .4, 1.6), 1.6, 1e-12);
});

test('the density of heights: flat for a tent, mean 1 always, and a settled root mean square for the Takagi function', () => {
  const tent = heightDensity(closeUp(sampleGraph({wave: 'tent', a: 0, b: 2, depth: 14})), 64);
  near(tent.sup, 1, .02); near(tent.l2, 1, 1e-3); near(tent.min, 0, 1e-12); near(tent.max, .5, 1e-3);
  // a single cosine spends most of its time near its top and bottom: the density there grows without bound as the bins shrink
  const wave = closeUp(sampleGraph({wave: 'cos', a: 0, b: 2, depth: 16}));
  assert.ok(heightDensity(wave, 1024).sup > 2 * heightDensity(wave, 64).sup);
  const takagi = closeUp(sampleGraph({wave: 'tent', a: .7, b: 2, depth: 18}));
  for (const bins of [32, 256, 2048]) near(heightDensity(takagi, bins).density.reduce((s, d) => s + d, 0) / bins, 1, 1e-9, 'the mean of a density is 1:');
  near(heightDensity(takagi, 1024).l2 / heightDensity(takagi, 128).l2, 1, .02, 'the root mean square has settled:');
  near(heightDensity(takagi, 256).l2, 1.47, .03);
  assert.ok(heightDensity(closeUp(sampleGraph({wave: 'tent', a: .7, b: 2, depth: 18}), {tilt: .3}), 256).l2 > 1.4);
});

test('the two counts agree: the columns that a line meets against the time spent near one height', () => {
  const a = .7, values = closeUp(sampleGraph({wave: 'cos', a, b: 2, depth: 17})); let low = Infinity, high = 0;
  for (let n = 4; n <= 10; n++) {
    const {lo, hi} = columnRanges(values, 2, n), quotient = stabbing(lo, hi).count / (2 ** n * largestShare(values, a ** n));
    low = Math.min(low, quotient); high = Math.max(high, quotient);
  }
  assert.ok(low > 2 && high < 5 && high / low < 1.5, `quotient between ${low} and ${high}`);
  near(largestShare(Float64Array.of(0, .1, .2, .3, .4, .5, .6, .7, 0), .1), 3 / 8, 1e-12);
});

test('a count on a grid: the bound falls with the steps, settles, and lies between the box dimension and 2 − α/2', () => {
  const a = .7, grid = sliceGrid({a, tiltCells: 200, heightCells: 400}), ratios = [];
  near(grid.tiltMax, 2.5, 1e-12); near(grid.zmin, -1.25, 1e-3, 'lowest height: the left end at the largest tilt,');
  assert.ok(grid.cells > 40000 && grid.cells < 80000, `${grid.cells} cells in use`);
  for (let n = 0; n < 12; n++) ratios.push(grid.step());
  assert.equal(grid.steps, 12);
  for (let n = 1; n < ratios.length; n++) assert.ok(ratios[n] <= ratios[n - 1] + 1e-12, 'the largest factor of a step never rises');
  grid.settle();
  near(grid.ratio, 1.5277, 2e-3); near(grid.dimension, 1.611, 2e-3);
  const alpha = holderExponent(a, 2);
  assert.ok(grid.dimension > 2 - alpha && grid.dimension < 2 - alpha / 2, 'between the box dimension and 2 − α/2');
  // the table is scaled to the largest entry 1 and is the same for a tilt and its negative
  let top = 0, uneven = 0; const {table, offset, jlo, jhi, tiltCells: kt} = grid;
  for (const v of table) top = Math.max(top, v);
  near(top, 1, 1e-12);
  for (let i = 0; i < kt / 2; i++) { const mirror = kt - 1 - i; assert.equal(jlo[i], jlo[mirror]); assert.equal(jhi[i], jhi[mirror]); for (let j = jlo[i]; j <= jhi[i]; j++) uneven = Math.max(uneven, Math.abs(table[offset[i] + j - jlo[i]] - table[offset[mirror] + j - jlo[mirror]])); }
  assert.ok(uneven < 1e-9, `the table is symmetric in the tilt (largest difference ${uneven})`);
});

test('a count on a grid: finer grids give lower bounds, and every bound stays above the truth', () => {
  const coarse = sliceGrid({a: .7, tiltCells: 100, heightCells: 200}).settle(), fine = sliceGrid({a: .7, tiltCells: 400, heightCells: 800}).settle();
  assert.ok(coarse.dimension > fine.dimension + .04, `${coarse.dimension} against ${fine.dimension}`);
  assert.ok(fine.dimension > 2 - holderExponent(.7, 2));
  // near a = 1 the bound is close to the box dimension already on a small grid
  const smooth = sliceGrid({a: .9, tiltCells: 200, heightCells: 400}).settle();
  near(smooth.dimension, 2 - holderExponent(.9, 2), .03, 'a = 0.9:');
  // Yu's example: the Assouad dimension is at least 4/3, so the rate is at least 8^(1/3) = 2 and no grid may give less
  const yu = [[100, 200], [200, 400]].map(([tiltCells, heightCells]) => sliceGrid({a: GOLDEN / 8, b: 8, tiltCells, heightCells}).settle().bound);
  assert.ok(yu[0] > yu[1] && yu[1] > 2, `rates ${yu}`);
});

test('a count on a grid: the table bounds the count of every level that a direct search finds', () => {
  const a = .7, grid = sliceGrid({a, tiltCells: 400, heightCells: 800}), counts = [];
  for (let n = 1; n <= 10; n++) { grid.step(); counts.push(grid.count); }
  assert.deepEqual(counts.slice(0, 3), [2, 4, 8]);
  // the fattest lines of the function plus a tilt, found on samples, for several tilts
  for (const tilt of [0, .2, -.7, 1.3, 2.4]) {
    const rows = sliceGrowth({wave: 'tent', a, b: 2, tilt, depth: 16, spare: 5});
    for (let n = 1; n <= 10; n++) assert.ok(rows[n - 1].fattest <= counts[n - 1], `tilt ${tilt}, level ${n}: found ${rows[n - 1].fattest}, the grid allows ${counts[n - 1]}`);
  }
  // and the bound is not far above: within a third at level 10
  const best = Math.max(...[0, .1, .2, .3].map(tilt => sliceGrowth({wave: 'tent', a, b: 2, tilt, depth: 16, spare: 5})[9].fattest));
  assert.ok(counts[9] < 1.4 * best, `level 10: the grid allows ${counts[9]}, a search finds ${best}`);
});

test('the cosine on a grid: the rules that compute/slicecert.c uses agree with the definitions', () => {
  // A column of level m and number i of the Weierstrass function, stretched to [0, 1]:
  //   g(u) = F(u) + sum over l ≤ m of a^(−l) [cos 2π(x_l + u/b^l) − cos 2π x_l],  x_l = (i mod b^l) / b^l,
  // with F(u) = f(u) − f(0). The program keeps the last L digits of i and the slope τ at 0 of the terms l > L.
  // For part e of the column it uses: the new slope γ(τ + t) up to γ K₂ e/b, and the new height
  // (z + κ τ + D) / a up to E / a, where the heights are measured from τ/2. All points are whole numbers
  // over a power of b, so that this test adds no error of its own.
  const TWO_PI = 2 * Math.PI; let seed = 12345;
  const random = () => (seed = (seed * 1103515245 + 12345) % 2147483648) / 2147483648;
  for (const [a, b, L, m, d] of [[.7, 2, 6, 28, 20], [.7, 2, 10, 28, 20], [.6, 2, 8, 28, 20], [.9, 5, 5, 12, 8], [.5, 3, 6, 16, 12]]) {
    const g = 1 / (a * b), K2 = TWO_PI ** 2 * (a * b * b) ** -L / (a * b * b - 1);
    const fine = (K, D) => { let s = 0, w = 1, n = b ** D, r = K % n; for (let j = 0; j < D; j++) { s += w * (Math.cos(TWO_PI * r / n) - 1); w *= a; r = (r * b) % n; } return s; };
    const terms = (i, u, from, to) => { let s = 0; for (let l = from; l <= to; l++) { const x = (i % b ** l) / b ** l; s += a ** -l * (Math.cos(TWO_PI * (x + u / b ** l)) - Math.cos(TWO_PI * x)); } return s; };
    const slope = (i, level) => { let s = 0; for (let l = L + 1; l <= level; l++) s -= TWO_PI * g ** l * Math.sin(TWO_PI * (i % b ** l) / b ** l); return s; };
    const column = (i, level, K, D) => fine(K, D) + terms(i, K / b ** D, 1, level);
    for (let n = 0; n < 300; n++) {
      const k = Math.floor(random() * b ** d), i = Math.floor(random() * b ** m), e = Math.floor(random() * b), child = b * i + e, K = e * b ** d + k, eb = e / b;
      const tau = slope(i, m), tauChild = slope(child, m + 1), z = column(i, m, K, d + 1) - tau / 2, zChild = column(child, m + 1, k, d) - tauChild / 2;
      near(column(i, m, K, d + 1), column(i, m, e, 1) + a * column(child, m + 1, k, d), 1e-8, 'a column and its part:');
      const t = -TWO_PI * g ** L * Math.sin(TWO_PI * ((i % b ** L) / b ** L + eb / b ** L));
      const D = -(Math.cos(TWO_PI * eb) - 1) - terms(i, eb, 1, L) - t / (2 * b), E = K2 * eb * eb / 2 + K2 * eb / (2 * b), kappa = .5 - eb - 1 / (2 * b);
      assert.ok(Math.abs(tauChild - g * (tau + t)) <= g * K2 * eb + 1e-12, `a = ${a}, b = ${b}: the slope of part ${e}`);
      assert.ok(Math.abs(a * zChild - (z + kappa * tau + D)) <= E + 1e-8, `a = ${a}, b = ${b}: the height in part ${e}`);
    }
  }
});
