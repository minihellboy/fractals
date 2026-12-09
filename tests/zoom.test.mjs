import test from 'node:test';
import assert from 'node:assert/strict';
import {coverCount, sequenceCover, sequenceGap, sequenceIndex, sequenceDimensions, sequenceSpectrum, sequenceTransition, measuredSequenceSpectrum, carpet, carpetDimensions, carpetSpectrum, conformalAssouad, runWindow, runSet, rasterCarpet, rasterCantor, rasterProduct, squareLevel, countApproximateSquares, approximateSquareFormula, rasterOverlap, overlapShare, nearCoincidences, similarityDimension, KOCH_EXPONENT, kochPoint, snowflakeRatio, heisenbergProduct, lift, pathLength, verticalDistance, heisenbergBalls, expCover, subexpIndex, subexpGap, subexpCover, sequenceFusion, hausdorffDistance, dyadicCrowding, frostmanCheck, rasterPlanarLift, biHolderFactor, cantorPoint, cantorExponent, cantorDimension, cantorSamples, snowflakeApex, heisenbergBallProfile} from '../memory-lab/zoom/engine.mjs';
import {boxCounts, boxDimension} from '../memory-lab/work/engine.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol) => assert.ok(Math.abs(x - y) < tol, `${x} is not within ${tol} of ${y}`);
const mcmullen = carpet(2, 3, [[0, 0], [0, 2], [1, 1]]);
const local = grid => boxDimension(boxCounts(grid, 512), {from: 8, to: 128});

test('covering a set on the line: the count for the sequence agrees with a direct count', () => {
  assert.equal(coverCount([0, .1, .2, .9], .25), 2); assert.equal(coverCount([0, 1, 2, 3], .5), 4); assert.equal(coverCount([], 1), 0);
  for (const [p, lo, hi, r] of [[1, .01, 1, .003], [2, .001, .5, .0007], [.5, .05, .9, .01], [1, .2, .21, .001], [3, .0001, 1, .02]]) {
    const points = []; for (let n = 1; ; n++) { const y = n ** -p; if (y < lo) break; if (y <= hi) points.push(y); }
    assert.equal(sequenceCover(p, lo, hi, r), coverCount(points, r));
  }
  assert.equal(sequenceIndex(1, .26), 4); assert.equal(sequenceIndex(2, .25), 2); near(sequenceGap(1, .25), 1 / 4 - 1 / 5, 1e-12);
});
test('the sequence 1/n^p has box dimension 1/(1 + p)', () => {
  for (const p of [.5, 1, 2, 3]) {
    const N = r => sequenceCover(p, 0, 1, r);
    near(Math.log(N(1e-8) / N(1e-5)) / Math.log(1e3), 1 / (1 + p), .01);
    assert.equal(sequenceDimensions(p).box, 1 / (1 + p));
  }
});
test('a window at 0 is covered like a full segment: the two-scale exponent tends to 1 for every p', () => {
  for (const p of [.5, 1, 2, 3]) {
    let last = 0;
    for (const j of [6, 10, 14]) {
      const R = 2 ** (-j * p), r = sequenceGap(p, R), N = sequenceCover(p, 0, R, r);
      // no interval is wasted by more than half: a full segment of length R needs R/r of them
      assert.ok(N <= R / r + 1 && N >= R / (2 * r), `${N} against ${R / r}`);
      const exponent = Math.log(N) / Math.log(R / r); assert.ok(exponent > last - .02); last = exponent;
    }
    assert.ok(last > .97, `exponent ${last} for p = ${p}`); assert.ok(last > 1 / (1 + p) + .2);
  }
});
test('the Assouad spectrum of the sequence: measured on the set against the formula of Fraser and Yu', () => {
  for (const p of [.5, 1, 2]) {
    for (const theta of [.1, .2, .3, .5, .6, .8]) near(measuredSequenceSpectrum(p, theta), sequenceSpectrum(p, theta), .045);
    const kink = sequenceTransition(p); near(sequenceSpectrum(p, kink), 1, 1e-12); assert.ok(sequenceSpectrum(p, kink - .05) < 1); assert.equal(sequenceSpectrum(p, kink + .05), 1);
    near(sequenceSpectrum(p, 1e-9), 1 / (1 + p), 1e-6);
    // Fraser and Stuart use the same formula for the sequence n^(−1/q) near a parabolic point: min{1, q / ((1 + q)(1 − θ))}
    for (const q of [1, 2, 5]) for (const theta of [.2, .5, .8]) near(sequenceSpectrum(1 / q, theta), Math.min(1, q / ((1 + q) * (1 - theta))), 1e-12);
    // the general bounds: box ≤ spectrum ≤ min(box / (1 − θ), Assouad)
    for (const theta of [.05, .35, .65, .95]) { const s = sequenceSpectrum(p, theta), box = 1 / (1 + p); assert.ok(s >= box && s <= Math.min(box / (1 - theta), 1) + 1e-12); }
  }
});
test('the four dimensions of McMullen\'s carpet', () => {
  const d = carpetDimensions(mcmullen);
  near(d.lower, 1, 1e-12); near(d.hausdorff, Math.log2(1 + 2 ** (Math.log(2) / Math.log(3))), 1e-12); near(d.hausdorff, 1.34968, 1e-5);
  near(d.box, 1 + Math.log(1.5) / Math.log(3), 1e-12); near(d.assouad, 1 + Math.log(2) / Math.log(3), 1e-12); near(d.transition, Math.log(2) / Math.log(3), 1e-12);
  assert.deepEqual([mcmullen.N, mcmullen.M, mcmullen.max, mcmullen.min], [3, 2, 2, 1]);
  assert.throws(() => carpet(3, 2, [[0, 0]]));
});
test('carpets: lower ≤ Hausdorff ≤ box ≤ Assouad, with equality exactly when every used column holds the same number of cells', () => {
  const random = seededRandom(7);
  for (let trial = 0; trial < 200; trial++) {
    const [m, n] = [[2, 3], [2, 4], [3, 4], [3, 5]][trial % 4], cells = [];
    for (let i = 0; i < m; i++) for (let j = 0; j < n; j++) if (random() < .5) cells.push([i, j]);
    if (!cells.length) cells.push([0, 0]);
    const c = carpet(m, n, cells), d = carpetDimensions(c), uniform = c.max === c.min;
    assert.ok(d.lower <= d.hausdorff + 1e-12 && d.hausdorff <= d.box + 1e-12 && d.box <= d.assouad + 1e-12, JSON.stringify(d));
    if (uniform) near(d.assouad - d.lower, 0, 1e-12); else assert.ok(d.hausdorff < d.box - 1e-9 && d.lower < d.hausdorff - 1e-9 && d.box < d.assouad - 1e-9);
  }
  // a square grid gives a self-similar set, where all four agree with Moran's equation
  const gasket = carpetDimensions(carpet(2, 2, [[0, 0], [1, 0], [0, 1]])); for (const v of [gasket.lower, gasket.hausdorff, gasket.box, gasket.assouad]) near(v, Math.log2(3), 1e-12);
});
test('the Assouad spectrum of a carpet runs from the box dimension to the Assouad dimension and turns at log m / log n', () => {
  for (const c of [mcmullen, carpet(3, 4, [[0, 0], [0, 1], [0, 3], [1, 2], [2, 0], [2, 3]]), carpet(2, 4, [[0, 0], [0, 1], [0, 3], [1, 2]])]) {
    const d = carpetDimensions(c);
    near(carpetSpectrum(c, 1e-9), d.box, 1e-6); near(carpetSpectrum(c, d.transition), d.assouad, 1e-12); near(carpetSpectrum(c, d.transition - 1e-7), d.assouad, 1e-5); assert.equal(carpetSpectrum(c, .99), d.assouad);
    let last = 0; for (let theta = .02; theta < 1; theta += .02) { const s = carpetSpectrum(c, theta); assert.ok(s >= last - 1e-12 && s >= d.box - 1e-12 && s <= Math.min(d.box / (1 - theta), d.assouad) + 1e-12); last = s; }
  }
});
test('counting approximate squares one by one gives the product formula, and the formula gives the spectrum', () => {
  const other = carpet(3, 4, [[0, 0], [0, 1], [0, 3], [1, 2], [2, 0], [2, 3]]);
  for (const [K, k] of [[1, 2], [1, 3], [1, 4], [2, 4], [2, 5], [1, 5]]) assert.equal(countApproximateSquares(mcmullen, K, k), approximateSquareFormula(mcmullen, K, k));
  for (const [K, k] of [[1, 2], [1, 3], [2, 4]]) assert.equal(countApproximateSquares(other, K, k), approximateSquareFormula(other, K, k));
  assert.equal(squareLevel(mcmullen, 1), 2); assert.equal(squareLevel(mcmullen, 4), 7);
  // large window R = n^−K, small mesh r = n^−k, so θ = K/k and the exponent is log(count) / log(R/r)
  for (const c of [mcmullen, other]) for (const [K, k] of [[40, 120], [60, 120], [100, 120], [150, 180]]) {
    const exponent = Math.log(approximateSquareFormula(c, K, k)) / ((k - K) * Math.log(c.n));
    near(exponent, carpetSpectrum(c, K / k), .03);
  }
});
test('pictures of a carpet: self-similar patterns repeat under the microscope, self-affine ones do not', () => {
  const gasket = carpet(2, 2, [[0, 0], [1, 0], [0, 1]]), whole = rasterCarpet(gasket, 0, 0, 1, 256);
  assert.deepEqual(rasterCarpet(gasket, 0, 0, 1 / 8, 256), whole); assert.deepEqual(rasterCarpet(gasket, .5, 0, 1 / 16, 256), whole);
  near(boxDimension(boxCounts(rasterCarpet(gasket, 0, 0, 1, 512), 512)), Math.log2(3), .03);
  near(boxDimension(boxCounts(rasterCarpet(mcmullen, 0, 0, 1, 512), 512)), carpetDimensions(mcmullen).box, .08);
  // at the thickest place the local exponent climbs to the Assouad dimension, at the thinnest it falls to the lower dimension
  const d = carpetDimensions(mcmullen), thick = z => local(rasterCarpet(mcmullen, 0, 0, 3 ** -z, 512)), thin = z => local(rasterCarpet(mcmullen, 1 - 3 ** -z, .5 - 3 ** -z / 2, 3 ** -z, 512));
  assert.ok(thick(2) < thick(5) && thick(5) < thick(8)); assert.ok(thin(2) > thin(4) && thin(4) > thin(6));
  near(thick(8), d.assouad, .08); near(thin(8), d.lower, .08);
  assert.equal(rasterCarpet(carpet(2, 3, []), 0, 0, 1, 64).reduce((a, b) => a + b, 0), 0);
});
test('Cantor sets and products for the tangent pictures', () => {
  assert.equal(rasterCantor(3, [0, 2], 729).reduce((a, b) => a + b, 0), 64); assert.equal(rasterCantor(2, [0, 1], 64).reduce((a, b) => a + b, 0), 64);
  const across = rasterCantor(2, [0, 1], 81), up = rasterCantor(3, [0, 2], 81), product = rasterProduct(across, up);
  assert.equal(product.reduce((a, b) => a + b, 0), 81 * 16); assert.equal(product[80 * 81], 1); assert.equal(product[40 * 81], 0);
});
test('overlaps: with independent ratios the set fills its window under magnification, with dependent ratios it repeats', () => {
  const free = [1 / 3, 1 / 4, 1 / 4], tied = [1 / 4, 1 / 8, 1 / 4], at = j => j * Math.LN10;
  assert.ok(overlapShare(...free, at(0)) < .3); assert.ok(overlapShare(...free, at(5)) > overlapShare(...free, at(2)));
  assert.ok(overlapShare(...free, at(20)) > .95); assert.equal(overlapShare(...free, at(100)), 1); assert.equal(overlapShare(...free, at(1000)), 1);
  for (const j of [0, 3, 10, 30, 100, 300, 1000]) assert.ok(overlapShare(...tied, at(j)) < .2, `share at 10^-${j}`);
  // with ratios 1/4 and 1/8 every scale is a power of 2: the view at t and at t/2 is the same picture
  const a = rasterOverlap(...tied, at(7), 512), b = rasterOverlap(...tied, at(7) + Math.LN2, 512); let differ = 0; for (let k = 0; k < 512; k++) differ += a[k] !== b[k];
  assert.ok(differ <= 2, `${differ} pixels differ`);
  // the window at zoom 1 is the set itself: it has a gap between the two small pieces and the head
  const whole = rasterOverlap(...free, 0, 600); assert.equal(whole[0], 1); assert.equal(whole[599], 1); assert.equal(whole[300], 0);
});
test('weak separation fails exactly when the two ratios are independent', () => {
  const free = nearCoincidences(1 / 3, 1 / 4, 400), tied = nearCoincidences(1 / 4, 1 / 8, 400);
  assert.ok(free.length >= 6); assert.equal(free.exact, undefined);
  for (let k = 1; k < free.length; k++) assert.ok(Math.abs(Math.log(free[k].ratio)) < Math.abs(Math.log(free[k - 1].ratio)));
  assert.ok(Math.abs(free.at(-1).ratio - 1) < .01); near(free[2].ratio, 256 / 243, 1e-9); assert.deepEqual([free[2].a, free[2].b], [5, 4]);
  assert.deepEqual(tied.exact, {a: 3, b: 2}); assert.equal(tied.length, 1); near(tied[0].ratio, 2, 1e-9);
  const s = similarityDimension([1 / 3, 1 / 4, 1 / 4]); near(3 ** -s + 2 * 4 ** -s, 1, 1e-9); assert.ok(s < 1);
  near(similarityDimension([1 / 2, 1 / 2]), 1, 1e-9);
});
test('the Koch curve is a snowflake of the line: distance in the plane ≍ |s − t|^(log 3 / log 4)', () => {
  assert.deepEqual(kochPoint(0), [0, 0]); assert.deepEqual(kochPoint(1), [1, 0]);
  near(kochPoint(.5)[0], .5, 1e-9); near(kochPoint(.5)[1], Math.sqrt(3) / 6, 1e-9); near(kochPoint(.25)[0], 1 / 3, 1e-9);
  for (let k = 1; k <= 8; k++) near(Math.hypot(...kochPoint(4 ** -k)), 3 ** -k, 1e-9);
  near(snowflakeRatio(.3, .7), snowflakeRatio(.3 / 4, .7 / 4), 1e-9); near(snowflakeRatio(.1, .2), snowflakeRatio(.1 / 64, .2 / 64), 1e-9);
  const points = Array.from({length: 1025}, (_, k) => kochPoint(k / 1024)); let lo = Infinity, hi = 0;
  for (let i = 0; i <= 1024; i++) for (let j = i + 1; j <= 1024; j++) { const r = Math.hypot(points[i][0] - points[j][0], points[i][1] - points[j][1]) / ((j - i) / 1024) ** KOCH_EXPONENT; lo = Math.min(lo, r); hi = Math.max(hi, r); }
  assert.ok(lo > .48 && hi < 1.02, `ratios from ${lo} to ${hi}`);
  // without the exponent there is no such bound: the ordinary ratio grows without limit at small scales
  assert.ok(Math.hypot(...kochPoint(4 ** -8)) / 4 ** -8 > 9);
});
test('the Heisenberg group: height is swept area, and balls grow like the fourth power of the radius', () => {
  const p = [1, 2, 3], q = [-2, .5, 1], r = [.3, -1, 4];
  assert.deepEqual(heisenbergProduct(heisenbergProduct(p, q), r), heisenbergProduct(p, heisenbergProduct(q, r)));
  assert.deepEqual(heisenbergProduct(p, [-1, -2, -3]), [0, 0, 0]);
  // the two generators do not commute: going round a unit square gains height 1
  const square = [[1, 0, 0], [0, 1, 0], [-1, 0, 0], [0, -1, 0]].reduce(heisenbergProduct, [0, 0, 0]); assert.deepEqual(square, [0, 0, 1]);
  const circle = (rho, turns = 1) => Array.from({length: 720 * turns + 1}, (_, k) => [rho * (Math.cos(k * Math.PI / 360) - 1), rho * Math.sin(k * Math.PI / 360)]);
  for (const rho of [.5, 1, 2]) { near(lift(circle(rho)).at(-1), Math.PI * rho * rho, 1e-3 * rho * rho); near(verticalDistance(Math.PI * rho * rho), pathLength(circle(rho)), 1e-3 * rho); }
  near(lift(circle(1, 3)).at(-1), 3 * Math.PI, 1e-3);
  const eight = Array.from({length: 721}, (_, k) => [Math.sin(k * Math.PI / 360), Math.sin(k * Math.PI / 180)]); near(lift(eight).at(-1), 0, 1e-9);
  // the lift is the product of the horizontal steps
  const path = [[0, 0], [1, 0], [1.5, 2], [-1, 1], [0, -2]]; let point = [0, 0, 0]; for (let k = 1; k < path.length; k++) point = heisenbergProduct(point, [path[k][0] - path[k - 1][0], path[k][1] - path[k - 1][1], 0]);
  near(point[2], lift(path).at(-1), 1e-12);
  const balls = heisenbergBalls(24); assert.deepEqual(balls.slice(0, 5), [1, 5, 17, 53, 135]);
  near(Math.log2(balls[24] / balls[12]), 4, .02); assert.ok(Math.log2(balls[12] / balls[6]) < Math.log2(balls[24] / balls[12]));
});

test('conformal Assouad dimension of a carpet: 0 for dust, the Assouad dimension when a column is full or every column is used (Mackay 2011)', () => {
  const dust = carpet(3, 4, [[0, 0], [0, 1], [0, 3], [1, 2]]), full = carpet(3, 4, [[0, 0], [0, 1], [0, 2], [0, 3], [1, 2]]);
  assert.deepEqual(conformalAssouad(dust), {value: 0, reason: 'dust'});
  assert.deepEqual(conformalAssouad(full), {value: carpetDimensions(full).assouad, reason: 'column'});
  assert.deepEqual(conformalAssouad(mcmullen), {value: carpetDimensions(mcmullen).assouad, reason: 'shadow'});
  assert.equal(conformalAssouad(carpet(2, 3, [[1, 1]])).value, 0, 'one cell is a point');
  near(conformalAssouad(carpet(2, 3, [[0, 0], [0, 1], [0, 2]])).value, 1, 1e-12, 'a full column alone is a segment');
  assert.equal(conformalAssouad(carpet(2, 2, [[0, 0], [1, 0], [0, 1]])), null, 'the theorem is for m < n');
});

test('the runs of Le Donne and Rajala: windows at 0 keep a gap of about half, windows on the runs fill up', () => {
  for (let k = 1; k <= 30; k++) {
    const fixed = runWindow('fixed', k), roam = runWindow('roam', k);
    assert.equal(roam.points.length, k + 1); near(roam.gap, 1 / k, 1e-12);
    assert.ok(fixed.points.every(x => x >= 0 && x < 1)); assert.ok(fixed.gap >= .25 && fixed.gap <= .5 + 1e-12);
    if (k >= 10) near(fixed.gap, .5, 1e-2);
    // the window really is a window of the set: scaled back, its points are points of the set
    const set = new Set(runSet(Math.min(k + 3, 40)).map(x => x.toPrecision(12)));
    for (const x of roam.points) assert.ok(set.has((roam.lo + x * roam.width).toPrecision(12)));
  }
  const whole = runSet(5); assert.equal(whole.length, 1 + 2 + 3 + 4 + 5 + 6); assert.equal(whole[0], 0); assert.equal(whole.at(-1), .75);
});

test('exponential and sub-exponential sequences: 2^-n grows logarithmically, exp(-sqrt(n)) has dim_qA = 0 yet dim_A = 1', () => {
  // 2^-n needs ~ log2(1/r) intervals (dim_B = dim_A = 0)
  for (const k of [8, 16, 24]) {
    const n = expCover(0, 1, 2 ** -k);
    assert.ok(n >= k - 1 && n <= k + 3, `expCover at 2^-${k} gave ${n}`);
  }
  // sub-exponential: gap at R = exp(-sqrt(n)) shrinks like R/(2 sqrt(n)), so local covering approaches slope 1
  const R = Math.exp(-Math.sqrt(400)), gap = subexpGap(R);
  near(subexpIndex(R), 400, 1);
  const N = subexpCover(0, R, gap);
  assert.ok(N >= R / (2 * gap) && N <= R / gap + 2, `subexpCover ${N} vs ${R / gap}`);
  // yet whole-set count grows only like (log(1/r))^2, giving box & spectrum dim 0
  assert.ok(subexpCover(0, 1, 1e-6) < 250);
  near(sequenceFusion(1, .01), .1, 1e-12);
});

test('Hausdorff distance captures both directed distances and their asymmetry', () => {
  const A = [[0, 0], [1, 0], [5, 0]], B = [[0, 0], [1, 0]];
  const res = hausdorffDistance(A, B);
  near(res.dAB, 4, 1e-12); near(res.dBA, 0, 1e-12); near(res.dH, 4, 1e-12);
  const sym = hausdorffDistance(B, A);
  near(sym.dH, res.dH, 1e-12);
});

test('dyadic crowding is submultiplicative and Frostman re-centering finds and resolves heavy subsquares', () => {
  const grid = rasterCarpet(mcmullen, 0, 0, 1, 64);
  const crowd = dyadicCrowding(grid, 64);
  assert.equal(crowd.length, 6);
  for (let i = 0; i < crowd.length; i++) for (let j = 0; j < crowd.length; j++) {
    const sum = crowd[i].n + crowd[j].n;
    if (sum <= crowd.length) assert.ok(crowd[sum - 1].Dn <= crowd[i].Dn * crowd[j].Dn, `D_${sum} ≤ D_${i + 1}·D_${j + 1}`);
  }
  // At s = 1.35 on the whole carpet, there is an over-heavy subsquare; zooming into the dense corner (0, 0) balances it
  const first = frostmanCheck(grid, 64, 1.35);
  assert.equal(first.balanced, false);
  assert.ok(first.worst.mass > first.worst.limit);
  const corner = rasterCarpet(mcmullen, 0, 0, 3 ** -6, 64);
  const deep = frostmanCheck(corner, 64, 1.35);
  assert.equal(deep.balanced, true, 'deep thick corner is Frostman-balanced at s = 1.35');
});

test('separated planar lift projects onto the overlapping 1D set', () => {
  const grid = rasterPlanarLift(1 / 3, 1 / 4, 1 / 4, 128);
  const shadow = new Uint8Array(128);
  for (let y = 0; y < 128; y++) for (let x = 0; x < 128; x++) if (grid[y * 128 + x]) shadow[x] = 1;
  const direct = rasterOverlap(1 / 3, 1 / 4, 1 / 4, 0, 128);
  let agree = 0;
  for (let x = 0; x < 128; x++) if (shadow[x] === direct[x]) agree++;
  assert.ok(agree >= 120, `planar shadow agreed on ${agree}/128 columns`);
});

test('bi-Hölder factor, Cantor bending, snowflake apex, and exact Heisenberg ball profile', () => {
  near(biHolderFactor(1, 1, .8), 1, 1e-12);
  near(biHolderFactor(.5, .5, .9), 2, 1e-12); // snowflake cancels (1 - θ)
  assert.ok(biHolderFactor(.7, 1.3, .95) > 10); // general bi-Hölder explodes as θ → 1
  near(cantorDimension(1 / 3), Math.log(2) / Math.log(3), 1e-12);
  near(cantorExponent(1 / 3), 1, 1e-12);
  near(cantorPoint(1 / 3, [1, 0, 1]), 2 / 3 + 2 / 27, 1e-12);
  assert.equal(cantorSamples(1 / 3, 5).length, 32);
  near(snowflakeApex(1).height, 0, 1e-12);
  near(snowflakeApex(KOCH_EXPONENT).leg, Math.sqrt(3) / 3, 1e-12);
  // Heisenberg ball profile: equator r = ρ, z = 0; poles r = 0, z = ±ρ²/(4π) matching verticalDistance
  const prof = heisenbergBallProfile(1.2, 80);
  const mid = prof[40], top = prof[80], bot = prof[0];
  near(mid.r, 1.2, 1e-12); near(mid.z, 0, 1e-12);
  near(top.r, 0, 1e-9); near(top.z, 1.2 * 1.2 / (4 * Math.PI), 1e-12);
  near(verticalDistance(top.z), 1.2, 1e-12);
  near(bot.z, -top.z, 1e-12);
});
