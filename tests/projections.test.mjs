import test from 'node:test';
import assert from 'node:assert/strict';
import {slope, seededRandom, selfSimilar, central, digitSet, separated, pieces, depthFor, unionLength, shadow, shadowCounts, exponent, resonantSlopes, shadowLengths, favardLengths, lineHits, randomLine, lineAt, piecesOnLine, sliceCounts, crowdedLine, perronTree, treeArea, treeBound, bestOverlap, needle, exceptionalBounds, furstenbergBound, elementaryFurstenbergBound} from '../memory-lab/projections/engine.mjs';
const near = (x, y, tol) => assert.ok(Math.abs(x - y) < tol, `${x} is not within ${tol} of ${y}`);
const rad = d => d * Math.PI / 180, dir = t => [Math.cos(t), Math.sin(t)];
const C3 = central(1 / 3), C4 = central(1 / 4), C5 = central(1 / 5), C8 = central(1 / 8), D4 = digitSet(4, [0, 1, 3]);

test('Cantor sets on the line: pieces, lengths and dimensions', () => {
  assert.deepEqual([...pieces(C4, 2)], [0, 3 / 16, 3 / 4, 15 / 16]);
  assert.deepEqual([...pieces(digitSet(4, [0, 3]), 3)], [...pieces(C4, 3)]);
  assert.deepEqual([...pieces(D4, 1)], [0, 1 / 4, 3 / 4]);
  for (const set of [C3, C4, C5, C8, D4]) { assert.ok(separated(set)); near(set.length, 1, 1e-12); const p = pieces(set, 5); for (let i = 1; i < p.length; i++) assert.ok(p[i] > p[i - 1]); }
  assert.ok(!separated(selfSimilar(.6, [0, .4])));
  near(C4.dim, .5, 1e-12); near(C3.dim, Math.log(2) / Math.log(3), 1e-12); near(D4.dim, Math.log(3) / Math.log(4), 1e-12);
  assert.equal(depthFor(C4, 1, 4 ** -3), 3); assert.equal(depthFor(C4, .5, 4 ** -3), 3); assert.equal(depthFor(C4, 0, 1e-9), 0); assert.equal(depthFor(C4, 4, 4 ** -3), 4);
  near(slope([0, 1, 2], [1, 3, 5]), 2, 1e-12);
});

test('four-corner set of ratio 1/4: the special directions have the shadows that the digits predict', () => {
  const scales = {ratio: 1 / 4, from: 2, to: 6};
  // along a side the 4^k squares fall on 2^k intervals
  assert.deepEqual(shadowCounts(C4, C4, 1, 0, scales).map(c => c.count), [4, 8, 16, 32, 64]);
  // x + y uses the digits 0, 3, 6: three pieces at each level
  near(exponent(shadowCounts(C4, C4, ...dir(rad(45)), scales)), Math.log(3) / Math.log(4), .01);
  near(exponent(shadowCounts(C4, C4, ...dir(Math.atan(1 / 4)), scales)), Math.log(3) / Math.log(4), .01);
  // x + y/2 uses the digits 0, 3/2, 3, 9/2: they tile, and the shadow is the whole interval of length 3/√5
  for (const t of [Math.atan(.5), Math.atan(2), Math.PI - Math.atan(.5)]) {
    const counts = shadowCounts(C4, C4, ...dir(t), scales);
    for (const c of counts) assert.ok(Math.abs(c.count - 3 / Math.sqrt(5) / c.rho) <= 2, `${c.count} cells at mesh ${c.rho}`);
    near(exponent(counts), 1, .01);
  }
});

test('Marstrand: a typical direction gives min(s, 1), the side gives s/2', () => {
  for (const r of [.15, .2]) {
    const K = central(r), s = Math.log(4) / Math.log(1 / r), scales = {ratio: r, from: 2, to: 6};
    for (const t of [.3, .55, 1.05, 2.2]) near(exponent(shadowCounts(K, K, ...dir(t), scales)), s, .06);
    near(exponent(shadowCounts(K, K, 1, 0, scales)), s / 2, .03);
    near(exponent(shadowCounts(K, K, ...dir(rad(45)), scales)), Math.log(3) / Math.log(1 / r), .03);
  }
  // dimension above 1: a typical shadow is as large as a line allows, the shadow along a side is not
  const K = central(.35), scales = {ratio: .35, from: 2, to: 6};
  for (const t of [.3, .55, 1.05, 2.2]) assert.ok(exponent(shadowCounts(K, K, ...dir(t), scales)) > .95);
  near(exponent(shadowCounts(K, K, 0, 1, scales)), Math.log(2) / Math.log(1 / .35), .05);
  // every listed resonant slope makes two pieces of level 2 share a shadow
  for (const r of [.2, .3]) for (const slopeValue of resonantSlopes(r)) {
    const {starts} = shadow(central(r), central(r), Math.atan(slopeValue), 2); let twins = 0;
    for (let i = 1; i < starts.length; i++) if (starts[i] - starts[i - 1] < 1e-12) twins++;
    assert.ok(twins >= 1, `slope ${slopeValue} at r = ${r}`);
  }
});

test('shadow lengths: two independent computations agree, in every octant', () => {
  assert.equal(unionLength(Float64Array.of(0, 1, 1.5, 4), 1), 3.5);
  const random = seededRandom(7);
  for (const r of [1 / 4, .3, .18]) for (let trial = 0; trial < 12; trial++) {
    const theta = Math.PI * random(), n = 1 + Math.floor(5 * random()), K = central(r), {starts, width} = shadow(K, K, theta, n);
    near(unionLength(starts, width), shadowLengths(r, n, theta)[n], 1e-9);
  }
  // exact values for ratio 1/4: 2^(-n) along a side, the full 3/√5 at slope 1/2 for every stage
  shadowLengths(1 / 4, 6, 0).forEach((length, n) => near(length, 2 ** -n, 1e-12));
  for (const t of [Math.atan(.5), Math.atan(2), Math.PI / 2 + Math.atan(2)]) shadowLengths(1 / 4, 7, t).forEach(length => near(length, 3 / Math.sqrt(5), 1e-9));
  // other rational slopes keep a part of the shadow: at slope 1/8 exactly two thirds of the shadow of the square, from stage 1 on
  shadowLengths(1 / 4, 8, Math.atan(1 / 8)).forEach((length, n) => near(length, (n ? 2 / 3 : 1) * 9 / Math.sqrt(65), 1e-9));
  // at slope 2/3 the length settles at a positive value; at slope 1, where three of four pieces survive, it falls by 3/4 per stage
  const settling = shadowLengths(1 / 4, 10, Math.atan(2 / 3)), falling = shadowLengths(1 / 4, 10, Math.atan(1));
  assert.ok(settling[10] > .8 && settling[10] / settling[9] > .98); near(falling[10] / falling[9], 3 / 4, 1e-9);
});

test('Favard length of the four-corner set: exact for stages 0 and 1, and falling slowly', () => {
  const fav = favardLengths(1 / 4, 6, 4000);
  near(fav[0], 4 / Math.PI, 1e-6);
  // stage 1 in closed form: the shadow is c/2 + 2s for tan θ ≤ 1/2 and 3c/2 from there to 45°
  near(fav[1], 4 / Math.PI * (2 + 3 * Math.SQRT2 / 4 - Math.sqrt(5)), 1e-6);
  const coarse = favardLengths(1 / 4, 6, 2000);
  for (let n = 0; n <= 6; n++) near(fav[n], coarse[n], 2e-4);
  // it decreases, but more slowly than 1/n: n · Fav(K_n) grows (Bateman and Volberg prove at least c·log n/n)
  for (let n = 1; n <= 6; n++) { assert.ok(fav[n] < fav[n - 1]); if (n > 1) assert.ok(n * fav[n] > (n - 1) * fav[n - 1]); }
  // and no faster than the stage-1 value times n^(-1) allows, nor slower than a constant
  assert.ok(fav[6] > fav[1] / 6 && fav[6] < fav[1]);
});

test("Buffon's needle: a random line hits stage n with probability π·Fav/4", () => {
  // the vertical line through the centre misses stage 1; the diagonal meets every stage
  assert.ok(lineHits(1 / 4, 0, 1, 0, .5)); assert.ok(!lineHits(1 / 4, 1, 1, 0, .5));
  const d = Math.SQRT1_2; for (let n = 0; n <= 8; n++) assert.ok(lineHits(1 / 4, n, d, -d, 0));
  const random = seededRandom(3), n = 3, throws = 20000; let hits = 0;
  for (let i = 0; i < throws; i++) {
    const line = randomLine(random);
    assert.ok(lineHits(1 / 4, 0, line.nx, line.ny, line.p));
    let previous = true;
    for (let k = 1; k <= 5; k++) { const now = lineHits(1 / 4, k, line.nx, line.ny, line.p); assert.ok(previous || !now, 'stages are nested'); previous = now; }
    if (lineHits(1 / 4, n, line.nx, line.ny, line.p)) hits++;
  }
  const exact = Math.PI * favardLengths(1 / 4, n, 3000)[n] / 4;
  near(hits / throws, exact, 3.5 * Math.sqrt(exact * (1 - exact) / throws));
});

test('sums of Cantor sets: resonance with equal ratios, none with ratios 1/5 and 1/8', () => {
  const scales = {ratio: .5, from: 5, to: 18}, predicted = C5.dim + C8.dim;
  near(predicted, Math.log(2) / Math.log(5) + 1 / 3, 1e-12);
  // Peres and Shmerkin: every direction except the two coordinate ones gives dim A + dim B
  for (const degrees of [10, 25, 45, 60, 80, 100, 135, 170]) near(exponent(shadowCounts(C5, C8, ...dir(rad(degrees)), scales)), predicted, .04);
  near(exponent(shadowCounts(C5, C8, 1, 0, scales)), C5.dim, .02);
  near(exponent(shadowCounts(C5, C8, 0, 1, scales)), C8.dim, .04);
  // equal ratios: x + y uses the digits 0, 4, 8 in base 5, so the sum has dimension log 3 / log 5 < 2 log 2 / log 5
  near(exponent(shadowCounts(C5, C5, ...dir(rad(45)), {ratio: 1 / 5, from: 2, to: 6})), Math.log(3) / Math.log(5), .02);
  near(exponent(shadowCounts(C5, C5, ...dir(Math.atan(1 / 5)), {ratio: 1 / 5, from: 2, to: 6})), Math.log(3) / Math.log(5), .02);
  for (const degrees of [20, 30, 65]) near(exponent(shadowCounts(C5, C5, ...dir(rad(degrees)), scales)), 2 * C5.dim, .04);
});

test('slices: the diagonal of C × C is a copy of C; with bases 3 and 4 no line does better than the bound', () => {
  const d = Math.SQRT1_2;
  for (let k = 1; k <= 9; k++) assert.equal(piecesOnLine(C3, C3, d, -d, 0, 3 ** -k), 2 ** k);
  const line = lineAt(rad(45), 0); near(line.nx * .5 + line.ny * .5, line.p, 1e-12); near(line.nx, -d, 1e-12);
  const scales = {ratio: 1 / 3, from: 2, to: 14}, deep = counts => exponent(counts.filter(c => c.k >= 6));
  for (const degrees of [45, 135]) near(deep(sliceCounts(C3, C3, rad(degrees), 0, scales).counts), Math.log(2) / Math.log(3), .02);
  // that is far above dim C + dim C − 1, which is what a typical line gives
  assert.ok(Math.log(2) / Math.log(3) > 2 * C3.dim - 1 + .3);
  assert.equal(sliceCounts(C3, C4, rad(30), .1, scales).pieces, 0);
  // Shmerkin and Wu: for bases 3 and 4 every line stays below dim A + dim B − 1 (here up to the error of a finite depth)
  const bound = C3.dim + D4.dim - 1;
  for (const [degrees, offset] of [[45, 0], [30, .1], [60, -.2], [20, 0], [52, .05], [135, 0], [73, .332]]) {
    const {counts, pieces: met} = sliceCounts(C3, D4, rad(degrees), offset, scales);
    assert.ok(met > 0); assert.ok(deep(counts) < bound + .03, `${degrees}°, ${offset}: ${deep(counts)}`);
    for (let i = 1; i < counts.length; i++) assert.ok(counts[i].count >= counts[i - 1].count);
  }
  const crowded = crowdedLine(C3, D4, 3 ** -7, {offsets: 121});
  assert.ok(deep(sliceCounts(C3, D4, rad(crowded.degrees), crowded.offset, scales).counts) < bound + .05);
  const resonant = crowdedLine(C3, C3, 3 ** -6, {offsets: 121});
  assert.equal(resonant.count, 64); assert.ok([45, 135].includes(resonant.degrees)); near(resonant.offset, 0, 1e-12);
});

test('the Perron tree keeps every direction and loses area', () => {
  near(treeArea(perronTree(0, .8)), 1, 1e-9);
  // one cut: the union of the two halves has area 3α² − 4α + 2, least at α = 2/3
  for (const alpha of [.55, 2 / 3, .8, .95]) near(treeArea(perronTree(1, alpha), 2000), 3 * alpha ** 2 - 4 * alpha + 2, 1e-6);
  const first = bestOverlap(1); near(first.alpha, 2 / 3, 1e-3); near(first.area, 2 / 3, 1e-5);
  for (let k = 1; k <= 8; k++) for (const alpha of [.55, .65, .75, .85, .95]) {
    const tree = perronTree(k, alpha), area = treeArea(tree);
    assert.ok(area <= treeBound(k, alpha) + 1e-9, `k = ${k}, α = ${alpha}: ${area} > ${treeBound(k, alpha)}`);
    // sliding keeps the direction of every side, and the pile is as wide as its last core
    for (let i = 0; i < tree.N; i++) near(tree.apex[i] - tree.left[i], 1 - i * 2 / tree.N, 1e-12);
    near(Math.max(...tree.left) + 2 / tree.N, 2 * alpha ** k, 1e-12); near(Math.min(...tree.left), 0, 1e-12);
  }
  let last = 1; for (let k = 1; k <= 8; k++) { const best = bestOverlap(k, 300); assert.ok(best.area < last); last = best.area; }
  assert.ok(last < .23 && last > .2);
  // a needle of length at least 1 in every direction of the quarter turn, inside its thin triangle
  const tree = perronTree(6, .82);
  for (let degrees = 45; degrees <= 135; degrees += 2.5) {
    const stick = needle(tree, rad(degrees));
    near(Math.atan2(stick.to[1] - stick.from[1], stick.to[0] - stick.from[0]), rad(degrees), 1e-9);
    assert.ok(stick.length >= 1 - 1e-12); near(Math.hypot(stick.to[0] - stick.from[0], stick.to[1] - stick.from[1]), stick.length, 1e-9);
    assert.ok(stick.from[0] >= tree.left[stick.index] - 1e-9 && stick.from[0] <= tree.left[stick.index] + 2 / tree.N + 1e-9); near(stick.to[0], tree.apex[stick.index], 1e-12);
  }
});

test('bounds for exceptional directions and for Furstenberg sets fit together', () => {
  for (let s = .1; s <= 2; s += .1) for (let u = 0; u <= Math.min(s, 1) + 1e-9; u += .05) {
    const b = exceptionalBounds(s, u);
    assert.ok(b.sharp <= b.kaufman + 1e-12); if (b.falconer !== null) assert.ok(b.sharp <= b.falconer + 1e-12);
  }
  near(exceptionalBounds(.8, .4).sharp, 0, 1e-12);      // Bourgain: no dimension left at u = s/2
  near(exceptionalBounds(.8, .8).sharp, .8, 1e-12);     // Kaufman's bound is met at u = s
  near(exceptionalBounds(1.5, 1).sharp, .5, 1e-12);     // Falconer's bound 2 − s is met at u = 1
  near(exceptionalBounds(1.5, 1).falconer, .5, 1e-12); assert.equal(exceptionalBounds(.8, .5).falconer, null);
  for (let s = .1; s <= 1; s += .1) for (let t = 0; t <= 2; t += .05) {
    const b = furstenbergBound(s, t);
    near(b, t <= s ? s + t : t <= 2 - s ? (3 * s + t) / 2 : s + 1, 1e-9);
    assert.ok(b >= elementaryFurstenbergBound(s, t) - 1e-9); assert.ok(b <= 2 + 1e-9);
    if (t <= s || t > 2 - 1e-9) near(b, elementaryFurstenbergBound(s, t), 1e-9);
  }
  // full segments in a one-parameter family of directions: a Kakeya set in the plane has dimension 2
  assert.equal(furstenbergBound(1, 1), 2);
});
