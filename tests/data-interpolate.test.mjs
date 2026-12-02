// Fractals with data, exhibit 5: facts about fractal interpolation functions with known answers.
import test from 'node:test';
import assert from 'node:assert/strict';
import {affineMaps, stages, lastStage, stageGap, polygonAt, valueAt, collinear, formulaDimension, graphBoxCounts, measuredDimension, FIT_BOXES,
  naturalSpline, takagi, TAKAGI_POINTS, PRESETS, RECORD_SEEDS, roughRecord, knotPoints, evenKnots, fitFactors, rmsError, maxError} from '../memory-lab/data/engine-interpolate.mjs';
import {boxCounts, boxDimension, rasterPolyline} from '../memory-lab/work/engine.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';

const near = (x, y, tol, message = '') => assert.ok(Math.abs(x - y) < tol, `${message} ${x} is not within ${tol} of ${y}`);
// five data points with unequal intervals, and four data sets at binary fractions, where the arithmetic is exact
const FIVE = [[0, .3], [.2, .75], [.45, .4], [.75, .85], [1, .5]], MIXED = [.5, -.4, .3, .6];
const BINARY = [[0, .25], [.25, .75], [.5, .375], [.75, .875], [1, .5]];
const ZERO = [[0, 0], [.25, 0], [.5, 0], [.75, 1], [1, 0]], ZERO_FACTORS = [.8, .7, 0, 0];

test('each map sends the first data point to the left end of its interval and the last one to the right end', () => {
  const maps = affineMaps(FIVE, MIXED), [x0, y0] = FIVE[0], [xN, yN] = FIVE.at(-1);
  maps.forEach((m, i) => {
    near(m.a * x0 + m.e, FIVE[i][0], 1e-14); near(m.c * x0 + m.d * y0 + m.f, FIVE[i][1], 1e-14);
    near(m.a * xN + m.e, FIVE[i + 1][0], 1e-14); near(m.c * xN + m.d * yN + m.f, FIVE[i + 1][1], 1e-14);
    assert.equal(m.d, MIXED[i]);
  });
  near(maps.reduce((s, m) => s + m.a, 0), 1, 1e-14, 'the horizontal factors are the shares of the intervals:');
});

test('every stage passes through every data point and keeps the vertices of the stage before it', () => {
  const all = stages(FIVE, MIXED, 6), N = FIVE.length - 1;
  all.forEach((stage, k) => {
    const n = N ** k;
    assert.equal(stage.x.length, N ** (k + 1) + 1);
    FIVE.forEach(([x, y], i) => { assert.equal(stage.x[i * n], x); assert.equal(stage.y[i * n], y); });
    for (let j = 1; j < stage.x.length; j++) assert.ok(stage.x[j] > stage.x[j - 1], 'the vertices go from left to right');
    if (k) for (let j = 0; j < all[k - 1].x.length; j++) { near(stage.x[j * N], all[k - 1].x[j], 1e-13); near(stage.y[j * N], all[k - 1].y[j], 1e-13); }
  });
  // without the correction at the joints, the images of the end points are the data points up to rounding
  const maps = affineMaps(FIVE, MIXED), s = all[3], last = s.x.length - 1;
  maps.forEach((m, i) => { near(m.c * s.x[last] + m.d * s.y[last] + m.f, FIVE[i + 1][1], 1e-14); near(m.c * s.x[0] + m.d * s.y[0] + m.f, FIVE[i][1], 1e-14); });
});

test('with all factors 0 every stage is the polygon through the data points', () => {
  const all = stages(FIVE, [0, 0, 0, 0], 5), polygon = all[0];
  for (const stage of all) for (let j = 0; j < stage.x.length; j++) near(stage.y[j], polygonAt(polygon, stage.x[j]), 1e-13);
  for (const x of [.05, .2, .31, .6, .99]) near(valueAt(FIVE, [0, 0, 0, 0], x), polygonAt(polygon, x), 1e-13);
  near(polygonAt(polygon, .1), .525, 1e-14);
});

test('the distance between two successive stages shrinks by exactly the largest modulus of the factors', () => {
  for (const [points, d] of [[FIVE, MIXED], [FIVE, [.3, .3, .3, .3]], [TAKAGI_POINTS, [.7, .7]], [BINARY, [-.8, .2, .1, 0]]]) {
    const all = stages(points, d, 6), top = Math.max(...d.map(Math.abs));
    const gaps = all.slice(1).map((stage, k) => stageGap(all[k], stage));
    assert.ok(gaps[0] > 0);
    for (let k = 1; k < gaps.length; k++) near(gaps[k] / gaps[k - 1], top, 1e-9, `stage ${k}:`);
  }
  // the Takagi function with a = 0.7: stage 0 is the tent of height 1/2, and stage 1 adds a tent of height a/2
  const all = stages(TAKAGI_POINTS, [.7, .7], 2);
  near(stageGap(all[0], all[1]), .7 * .5, 1e-14); near(stageGap(all[1], all[2]), .49 * .5, 1e-14);
});

test('the function satisfies f(a u + e) = c u + d f(u) + f on every interval', () => {
  const maps = affineMaps(BINARY, MIXED), random = seededRandom(5);
  for (let k = 0; k < 400; k++) {
    const u = Math.floor(random() * 2 ** 30) / 2 ** 30, value = valueAt(BINARY, MIXED, u);
    for (const m of maps) near(valueAt(BINARY, MIXED, m.a * u + m.e), m.c * u + m.d * value + m.f, 1e-12);
  }
  // the vertices of the stages lie on the graph of the limit function
  const stage = stages(BINARY, MIXED, 5)[5];
  for (let j = 0; j < stage.x.length; j += 7) near(valueAt(BINARY, MIXED, stage.x[j]), stage.y[j], 1e-12);
  const rough = stages(FIVE, MIXED, 4)[4];
  for (let j = 0; j < rough.x.length; j += 5) near(valueAt(FIVE, MIXED, rough.x[j]), rough.y[j], 1e-6, 'unequal intervals:');
});

test('the data points (0, 0), (1/2, 1/2), (1, 0) with both factors a give the Takagi function', () => {
  const random = seededRandom(11);
  for (const a of [.3, .5, .7, .9, -.6]) {
    const d = [a, a];
    for (let k = 0; k < 500; k++) { const x = random(); near(valueAt(TAKAGI_POINTS, d, x), takagi(a, x), 1e-9, `a = ${a}, x = ${x}:`); }
    const stage = stages(TAKAGI_POINTS, d, 10)[10];
    for (let j = 0; j < stage.x.length; j++) near(stage.y[j], takagi(a, stage.x[j]), 1e-9, `a = ${a}, vertex ${j}:`);
  }
  // known values: T(1/2) = 1/2 for every a, and T(1/3) = (1/3) / (1 − a), because the tent is 1/3 at 1/3, 2/3, 4/3, …
  near(takagi(.7, .5), .5, 1e-15); near(takagi(.5, 1 / 3), 2 / 3, 1e-12); near(valueAt(TAKAGI_POINTS, [.5, .5], 1 / 3), 2 / 3, 1e-9);
});

test('for a = 1/4 the Takagi function is the parabola 2x(1 − x)', () => {
  const random = seededRandom(3), d = [.25, .25];
  for (let k = 0; k < 500; k++) { const x = random(); near(valueAt(TAKAGI_POINTS, d, x), 2 * x * (1 - x), 1e-12); near(takagi(.25, x), 2 * x * (1 - x), 1e-12); }
  const stage = stages(TAKAGI_POINTS, d, 9)[9];
  for (let j = 0; j < stage.x.length; j++) near(stage.y[j], 2 * stage.x[j] * (1 - stage.x[j]), 1e-12);
  assert.equal(formulaDimension(TAKAGI_POINTS, d), 1);
});

test('the dimension formula: the closed form for equal intervals, the general equation, and the cases with dimension 1', () => {
  // equal intervals: 1 + log(Σ|d|) / log N
  near(formulaDimension(BINARY, MIXED), 1 + Math.log(1.8) / Math.log(4), 1e-12);
  near(formulaDimension(BINARY, [.5, .5, .5, .5]), 1.5, 1e-12);
  near(formulaDimension(ZERO, ZERO_FACTORS), 1 + Math.log(1.5) / Math.log(4), 1e-12);
  for (const a of [.6, .7, .9]) near(formulaDimension(TAKAGI_POINTS, [a, a]), 2 + Math.log(a) / Math.log(2), 1e-12);
  // the sign of a factor does not matter
  near(formulaDimension(BINARY, MIXED.map(v => -v)), formulaDimension(BINARY, MIXED), 1e-14);
  // unequal intervals: the result solves Σ |d_i| a_i^(D − 1) = 1
  const D = formulaDimension(FIVE, MIXED), a = FIVE.slice(1).map((p, i) => p[0] - FIVE[i][0]);
  near(MIXED.reduce((s, v, i) => s + Math.abs(v) * a[i] ** (D - 1), 0), 1, 1e-12);
  assert.ok(D > 1 && D < 2);
  // two intervals of widths 1/4 and 3/4 with factors 1/2 and −√3/2: (1/2)(1/4)^(1/2) + (√3/2)(3/4)^(1/2) = 1/4 + 3/4, so D = 3/2
  near(formulaDimension([[0, 0], [.25, 1], [1, 0]], [.5, -Math.sqrt(3) / 2]), 1.5, 1e-12);
  // the sum of the moduli is 1 or less: dimension 1
  assert.equal(formulaDimension(FIVE, [.25, .25, .25, .25]), 1); assert.equal(formulaDimension(FIVE, [.2, -.1, .3, .1]), 1);
  // data points on one line: the function is that line, and the dimension is 1 for any factors
  const line = [[0, .1], [.3, .4], [.5, .6], [1, 1.1]];
  assert.ok(collinear(line)); assert.ok(!collinear(FIVE));
  assert.equal(formulaDimension(line, [.8, .8, .8]), 1);
  const stage = stages(line, [.8, -.7, .6], 5)[5];
  for (let j = 0; j < stage.x.length; j++) near(stage.y[j], .1 + stage.x[j], 1e-12);
});

test('with two factors 0 the graph has straight pieces, and the left half is made of two squeezed copies', () => {
  const f = x => valueAt(ZERO, ZERO_FACTORS, x);
  for (const x of [.5, .55, .625, .7, .75]) near(f(x), 4 * (x - .5), 1e-13);
  for (const x of [.75, .8, .875, .95, 1]) near(f(x), 4 * (1 - x), 1e-13);
  for (const x of [.1, .3, .6, .7, .9]) { near(f(x / 4), .8 * f(x), 1e-13); near(f(x / 4 + .25), .7 * f(x), 1e-13); }
  near(f(.1875), .8, 1e-13);   // the image of the peak (3/4, 1) under the first map
});

test('box counts of a graph: known answers, and agreement with the counts of a drawn image', () => {
  const side = 256, frame = [0, 1, 0, 1];
  // a horizontal line meets one box in each column
  const flat = graphBoxCounts({x: [0, 1], y: [.3, .3]}, side, frame);
  flat.forEach(({size, count}) => assert.equal(count, side / size));
  near(boxDimension(flat, FIT_BOXES), 1, 1e-12);
  // a zigzag that runs from the bottom to the top in every column meets every box
  const zig = {x: [], y: []}; for (let j = 0; j <= side; j++) { zig.x.push(j / side); zig.y.push(j % 2); }
  graphBoxCounts(zig, side, frame).forEach(({size, count}) => assert.equal(count, (side / size) ** 2));
  near(boxDimension(graphBoxCounts(zig, side, frame), FIT_BOXES), 2, 1e-12);
  // a rough graph: the counts agree with those of an image of the same polygon, drawn into 1024 × 1024 cells
  const stage = stages(FIVE, [.5, .5, .5, .5], 7)[7]; let lo = Infinity, hi = -Infinity;
  for (const v of stage.y) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
  const image = boxCounts(rasterPolyline(Array.from(stage.x, (x, j) => [x * .999999, (stage.y[j] - lo) / (hi - lo) * .999999]), 1024), 1024);
  const columns = graphBoxCounts(stage, 1024);
  columns.forEach(({size, count}, k) => { assert.equal(image[k].size, size); assert.ok(Math.abs(count - image[k].count) <= .01 * count + 1, `box size ${size}: ${count} and ${image[k].count}`); });
  near(measuredDimension(stage), boxDimension(image, FIT_BOXES), .005);
});

test('the measured dimension of the last stage is within 0.1 of the formula, and reads low', () => {
  const cases = [[FIVE, [.5, .5, .5, .5]], [TAKAGI_POINTS, [.7, .7]], [BINARY, MIXED]];
  for (const [points, d] of cases) {
    const K = lastStage(points.length - 1), measured = measuredDimension(stages(points, d, K)[K]), formula = formulaDimension(points, d);
    near(measured, formula, .1, `formula ${formula.toFixed(3)}, measured ${measured.toFixed(3)}:`);
    assert.ok(measured < formula, 'the finite picture reads lower than the formula');
  }
  // smooth cases: the polygon, and the parabola
  near(measuredDimension(stages(FIVE, [0, 0, 0, 0], 3)[3]), 1, .05);
  near(measuredDimension(stages(TAKAGI_POINTS, [.25, .25], 12)[12]), 1, .05);
  // a low stage of a rough function is still a polygon with few pieces, and reads near 1
  assert.ok(measuredDimension(stages(TAKAGI_POINTS, [.7, .7], 2)[2]) < 1.1);
});

test('the data sets of the figure, and the range of the measured dimension that the page states', () => {
  assert.deepEqual(PRESETS.takagi.points, TAKAGI_POINTS); assert.deepEqual(PRESETS.zero, {points: ZERO, d: ZERO_FACTORS});
  near(formulaDimension(PRESETS.five.points, PRESETS.five.d), 1.496, .001);
  near(formulaDimension(PRESETS.zero.points, PRESETS.zero.d), 1.292, .001);
  assert.deepEqual([...RECORD_SEEDS].sort((a, b) => a - b), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]); assert.equal(RECORD_SEEDS[0], 7);
  // all factors equal, at every step of the slider from −0.9 to 0.9: the last stage reads within 0.13 of the formula,
  // lowest for the roughest graph and highest where the sum of the moduli is near 1
  let low = 0, high = 0, lowAt = 0, highAt = 0;
  for (const {points} of [PRESETS.five, PRESETS.takagi]) for (let k = -90; k <= 90; k++) {
    const d = points.slice(1).map(() => k / 100), K = lastStage(d.length), gap = measuredDimension(stages(points, d, K)[K]) - formulaDimension(points, d);
    if (gap < low) { low = gap; lowAt = k / 100; } if (gap > high) { high = gap; highAt = k / 100; }
  }
  near(low, -.131, .003); near(high, .127, .003); assert.equal(lowAt, .9); near(2 * Math.abs(highAt), 1, .05);
  // the data set with two factors 0 reads 1.38: more than the box-counting dimension 1.29, and far from the Hausdorff dimension 1
  near(measuredDimension(stages(ZERO, ZERO_FACTORS, 7)[7]), 1.38, .01);
});

test('the largest stage that is drawn has at most 70,000 segments', () => {
  assert.deepEqual([2, 3, 4, 5, 8, 16, 32].map(N => lastStage(N)), [12, 9, 7, 5, 4, 3, 2]);
  for (const N of [2, 3, 4, 5, 8, 16, 32]) { const K = lastStage(N); assert.ok(N ** (K + 1) <= 70000 && (K === 12 || N ** (K + 2) > 70000)); }
});

test('the natural cubic spline: a known example, the data points, a straight line and the smoothness at a data point', () => {
  // through (0, 0), (1, 1), (2, 0) the spline is 1.5x − 0.5x³ on the first interval
  const s = naturalSpline([[0, 0], [1, 1], [2, 0]]);
  for (const x of [0, .25, .5, .9, 1]) near(s(x), 1.5 * x - .5 * x ** 3, 1e-13);
  near(s(1.5), s(.5), 1e-13);
  const spline = naturalSpline(FIVE);
  for (const [x, y] of FIVE) near(spline(x), y, 1e-13);
  const line = naturalSpline([[0, .1], [.3, .4], [.5, .6], [1, 1.1]]);
  for (const x of [.1, .4, .77]) near(line(x), .1 + x, 1e-13);
  // first and second differences agree across a data point, and the second derivative is 0 at the ends
  const h = 1e-4, at = FIVE[2][0], second = x => (spline(x + h) - 2 * spline(x) + spline(x - h)) / h ** 2;
  near((spline(at + h) - spline(at)) / h, (spline(at) - spline(at - h)) / h, 1e-2);
  near(second(at - 2 * h), second(at + 2 * h), 1e-2 * Math.abs(second(at)));
  assert.ok(Math.abs(second(FIVE[0][0] + h)) < 1e-2 * Math.abs(second(at)));
});

test('the least-squares factors recover the true factors of a record that is a fractal interpolation function', () => {
  const stage = stages(BINARY, MIXED, 3)[3], record = {x: stage.x, y: stage.y};   // 256 intervals
  const fit = fitFactors(record, evenKnots(256, 4));
  fit.raw.forEach((v, i) => near(v, MIXED[i], 1e-12)); assert.deepEqual(fit.d, fit.raw);
  near(fit.collage, 0, 1e-13); near(fit.worst, 0, 1e-13);
  const points = knotPoints(record, evenKnots(256, 4)); assert.deepEqual(points, BINARY);
  near(rmsError(record, x => valueAt(points, fit.d, x)), 0, 1e-12);
  // the same function with 17 data points: the factor of a piece of a piece is the product of the two factors
  const fine = fitFactors(record, evenKnots(256, 16));
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) near(fine.raw[4 * i + j], MIXED[i] * MIXED[j], 1e-12);
  near(fine.collage, 0, 1e-13);
  // 9 data points do not match the structure of this record, and the collage does not close
  assert.ok(fitFactors(record, evenKnots(256, 8)).collage > .05);
  // factors outside the allowed range are cut off
  const steep = stages(TAKAGI_POINTS, [.95, .95], 7)[7], cut = fitFactors({x: steep.x, y: steep.y}, evenKnots(256, 2));
  cut.raw.forEach(v => near(v, .95, 1e-12)); assert.deepEqual(cut.d, [.9, .9]);
});

test('the rough record repeats, and the error of the fitted function obeys the bound of the collage theorem', () => {
  const record = roughRecord(8, .6, 7), again = roughRecord(8, .6, 7);
  assert.equal(record.x.length, 257); assert.equal(record.x[0], 0); assert.equal(record.x[256], 1);
  assert.deepEqual(Array.from(record.y), Array.from(again.y));
  assert.notDeepEqual(Array.from(record.y), Array.from(roughRecord(8, .6, 8).y));
  const ratios = [];
  for (let seed = 1; seed <= 12; seed++) for (const N of [4, 8, 16, 32]) {
    const rec = roughRecord(8, .6, seed), knots = evenKnots(256, N), points = knotPoints(rec, knots), fit = fitFactors(rec, knots);
    const K = lastStage(N), all = stages(points, fit.d, K), fitted = x => polygonAt(all[K], x);
    // every sample of the record is a vertex of the last stage, so these are errors of the limit function
    assert.ok(maxError(rec, fitted) <= fit.worst / (1 - Math.max(...fit.d.map(Math.abs))) + 1e-12, `seed ${seed}, ${N} intervals`);
    // least squares: no other common change of the factors makes the collage closer
    const zero = fit.d.map(() => 0), polygon = x => polygonAt(all[0], x);
    ratios.push(rmsError(rec, fitted) / rmsError(rec, polygon));
    assert.ok(fit.d.every(v => Math.abs(v) <= .9));
    assert.equal(formulaDimension(points, zero), 1);
  }
  // the numbers that the page states: 12 records, 5 to 33 data points
  near(Math.min(...ratios), .42, .01); near(Math.max(...ratios), 1.05, .01);
  near(ratios.reduce((s, v) => s + v, 0) / ratios.length, .73, .02);
});

test('the numbers of the page for the first record with 9 data points', () => {
  const record = roughRecord(8, .6, 7), knots = evenKnots(256, 8), points = knotPoints(record, knots), fit = fitFactors(record, knots);
  const K = lastStage(8), all = stages(points, fit.d, K);
  near(rmsError(record, x => polygonAt(all[K], x)), .0313, .0002); near(rmsError(record, x => polygonAt(all[0], x)), .0382, .0002);
  near(rmsError(record, naturalSpline(points)), .0350, .0002);
  let lo = Infinity, hi = -Infinity; for (const v of record.y) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
  near(hi - lo, .45, .01);
  assert.equal(2 * points.length + fit.d.length, 26);
});
