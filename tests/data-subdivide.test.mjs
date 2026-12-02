import test from 'node:test';
import assert from 'node:assert/strict';
import {W_STAR, cutCorners, fourPoint, refine, subdivide, perimeter, largestTurn, record, fourPointLengths, sideFactor, splinePoint, distanceTo, hausdorff, windowMatrices, windowAt, applyMatrix, windows, pieceOf, hullTriangle, affineThrough, applyMap, compose, planeMaps, images, chaosGame, sideNorm, chaosWindow, takagiMaps, takagi, boxCounts, boxSlope} from '../memory-lab/data/engine-subdivide.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';

const near = (x, y, tol) => assert.ok(Math.abs(x - y) <= tol, `${x} is not within ${tol} of ${y}`);
const CORNER = {kind: 'corner'}, four = w => ({kind: 'four', w});
const POLYGON = [[.2, .74], [.27, .24], [.52, .44], [.8, .2], [.84, .7], [.5, .86]];
// the control polygon that the figure shows at the start (a copy of START in fig-subdivide.mjs)
const START = [[.2, .51], [.3, .22], [.52, .33], [.74, .21], [.81, .5], [.64, .72], [.35, .73]];
const randomPolygon = (n, seed) => { const random = seededRandom(seed); return Array.from({length: n}, () => [random(), random()]); };
// How far the point p is from the parabola of the window A, B, C, by its equation. With M and N the midpoints of AB and BC,
// a point of the arc is M + (2t − t²)(B − M) + t²(N − B). So its two coordinates a, b along B − M and N − B satisfy (a + b)² = 4b.
const offArc = ([A, B, C], p) => {
  const M = [(A[0] + B[0]) / 2, (A[1] + B[1]) / 2], u = [B[0] - M[0], B[1] - M[1]], v = [(C[0] - B[0]) / 2, (C[1] - B[1]) / 2], det = u[0] * v[1] - u[1] * v[0];
  const x = p[0] - M[0], y = p[1] - M[1], a = (x * v[1] - y * v[0]) / det, b = (u[0] * y - u[1] * x) / det;
  return b < -1e-9 || b > 1 + 1e-9 ? Infinity : Math.abs((a + b) ** 2 - 4 * b);
};
const mul = (A, B) => A.map(row => B[0].map((_, j) => row.reduce((s, v, k) => s + v * B[k][j], 0)));

test('one step of each scheme follows its rule', () => {
  const P = [[0, 0], [4, 0], [4, 4], [0, 4]];
  assert.deepEqual(cutCorners(P), [[1, 0], [3, 0], [4, 1], [4, 3], [3, 4], [1, 4], [0, 3], [0, 1]]);
  // new point between P_i and P_{i+1}: (1/2 + w)(P_i + P_{i+1}) − w(P_{i−1} + P_{i+2}); with w = 0 it is the midpoint
  assert.deepEqual(fourPoint(P, 0), [[0, 0], [2, 0], [4, 0], [4, 2], [4, 4], [2, 4], [0, 4], [0, 2]]);
  const Q = fourPoint(P, 1 / 16); assert.deepEqual(Q[1], [2, -.5]); assert.deepEqual(Q[3], [4.5, 2]);
  assert.equal(subdivide(POLYGON, CORNER, 5).length, 6 * 32); assert.equal(subdivide(POLYGON, four(.1), 7).length, 6 * 128);
  assert.deepEqual(refine(P, CORNER), cutCorners(P)); assert.deepEqual(refine(P, four(.1)), fourPoint(P, .1));
});

test('corner cutting converges to the quadratic B-spline of the polygon', () => {
  for (const P of [POLYGON, randomPolygon(7, 3)]) {
    const n = P.length, longest = Q => Math.max(...Q.map((p, i) => Math.hypot(Q[(i + 1) % Q.length][0] - p[0], Q[(i + 1) % Q.length][1] - p[1])));
    let Q = P;
    for (let step = 0; step <= 9; step++) {
      // Each side of each polygon touches the curve at its midpoint. The midpoint of side j after `step` steps
      // is the point of arc m + 1 at the parameter r / 2^step, where j = 2^step · m + r. The curve is evaluated directly.
      const size = 2 ** step;
      Q.forEach((a, j) => { const b = Q[(j + 1) % Q.length], m = Math.floor(j / size), on = splinePoint(P, (m + 1) % n, (j - m * size) / size); near((a[0] + b[0]) / 2, on[0], 1e-13); near((a[1] + b[1]) / 2, on[1], 1e-13); });
      // no side is longer than the longest side before it, so the points of the polygon come as close to these midpoints as you like
      const next = cutCorners(Q); assert.ok(longest(next) <= longest(Q) * (1 + 1e-12)); Q = next;
    }
    assert.ok(longest(Q) < longest(P) / 400, `longest side after 10 steps: ${longest(Q)}`);
    // after 6 steps every point of the polygon is close to the curve
    const curve = []; for (let i = 0; i < n; i++) for (let k = 0; k < 3000; k++) curve.push(splinePoint(P, i, k / 3000));
    assert.ok(Math.max(...subdivide(P, CORNER, 6).map(p => distanceTo(p, curve))) < 4e-4);
  }
  // arcs join with one tangent: the end of arc i and the start of arc i + 1 are one point, and the side through it gives the direction of both
  const s0 = splinePoint(POLYGON, 2, 1), s1 = splinePoint(POLYGON, 3, 0); near(s0[0], s1[0], 1e-15); near(s0[1], s1[1], 1e-15);
  const before = splinePoint(POLYGON, 2, 1 - 1e-6), after = splinePoint(POLYGON, 3, 1e-6), side = [POLYGON[3][0] - POLYGON[2][0], POLYGON[3][1] - POLYGON[2][1]];
  for (const [p, q] of [[before, s0], [s1, after]]) near((q[0] - p[0]) * side[1] - (q[1] - p[1]) * side[0], 0, 1e-11);
});

test('the four-point scheme keeps the old points and, with w = 1/16, reproduces a cubic polynomial', () => {
  const P = randomPolygon(9, 11), Q = subdivide(P, four(.21), 6);
  P.forEach((p, i) => assert.deepEqual(Q[64 * i], p));
  // samples of a cubic at the whole numbers 0 … 19; the closed polygon is wrong only near its two ends
  const cubic = t => .02 * t ** 3 - .5 * t * t + 3 * t - 1, samples = Array.from({length: 20}, (_, i) => [i, cubic(i)]);
  const fine = subdivide(samples, four(1 / 16), 6); let worst = 0, checked = 0;
  fine.forEach(([x, y], j) => { const t = j / 64; if (t < 3 || t > 16) return; checked++; worst = Math.max(worst, Math.abs(x - t), Math.abs(y - cubic(t))); });
  assert.ok(checked > 800 && worst < 1e-10, `largest error ${worst} at ${checked} points`);
  // another w does not reproduce the cubic
  const other = subdivide(samples, four(.1), 6); let off = 0; other.forEach(([x, y], j) => { const t = j / 64; if (t >= 3 && t <= 16) off = Math.max(off, Math.abs(y - cubic(t))); });
  assert.ok(off > 1e-3);
  // every w reproduces straight lines
  const line = Array.from({length: 12}, (_, i) => [i, 2 * i + 1]), L = subdivide(line, four(.27), 5);
  L.forEach(([x, y], j) => { const t = j / 32; if (t >= 3 && t <= 8) { near(x, t, 1e-12); near(y, 2 * t + 1, 1e-12); } });
});

test('both schemes commute with an affine map of the plane', () => {
  const T = {m: [1.3, -.4, .7, .9], t: [.2, -1.1]}, P = randomPolygon(6, 5);
  for (const scheme of [CORNER, four(1 / 16), four(.28)]) {
    const first = subdivide(P.map(p => applyMap(T, p)), scheme, 6), second = subdivide(P, scheme, 6).map(p => applyMap(T, p));
    first.forEach((p, i) => { near(p[0], second[i][0], 1e-12); near(p[1], second[i][1], 1e-12); });
  }
});

test('the end of the smooth range is the real root of 32w³ + 4w − 1', () => {
  near(32 * W_STAR ** 3 + 4 * W_STAR - 1, 0, 1e-14); near(W_STAR, .19273, 5e-6);
  // the closed form in the paper of Hechler, Mößner and Reif
  near(W_STAR, (27 + 3 * Math.sqrt(105)) ** (1 / 3) / 12 - (27 + 3 * Math.sqrt(105)) ** (-1 / 3) / 2, 1e-14);
});

test('at the end of the smooth range the product of the two maps stops shrinking the second differences', () => {
  // D takes the four second differences of a window of six points; R is a right inverse of D
  const D = [0, 1, 2, 3].map(j => [0, 1, 2, 3, 4, 5].map(k => k === j || k === j + 2 ? 1 : k === j + 1 ? -2 : 0)), R = [0, 1, 2, 3, 4, 5].map(() => [0, 0, 0, 0]);
  for (let c = 0; c < 4; c++) { const p = [0, 0]; for (let j = 1; j <= 4; j++) p.push((j - 1 === c ? 1 : 0) + 2 * p[j] - p[j - 1]); p.forEach((v, i) => { R[i][c] = v; }); }
  // One step sends the second differences d of a window to (A/2)·d. The slopes are the differences times 2^step, so A acts on the differences of slopes.
  const slopes = w => windowMatrices(four(w)).map(S => mul(mul(D, S), R).map(row => row.map(v => 2 * v)));
  // these are the matrices (2) of the paper
  const w = .1, [A0, A1] = slopes(w), paper0 = [[4 * w, 4 * w, 0, 0], [-2 * w, 1 - 4 * w, -2 * w, 0], [0, 4 * w, 4 * w, 0], [0, -2 * w, 1 - 4 * w, -2 * w]], paper1 = [[-2 * w, 1 - 4 * w, -2 * w, 0], [0, 4 * w, 4 * w, 0], [0, -2 * w, 1 - 4 * w, -2 * w], [0, 0, 4 * w, 4 * w]];
  A0.forEach((row, i) => row.forEach((v, j) => near(v, paper0[i][j], 1e-12))); A1.forEach((row, i) => row.forEach((v, j) => near(v, paper1[i][j], 1e-12)));
  // D·S = (A/2)·D: the matrices A do describe what a step does to second differences
  for (const S of windowMatrices(four(w))) { const left = mul(D, S), right = mul(mul(mul(D, S), R), D); left.forEach((row, i) => row.forEach((v, j) => near(v, right[i][j], 1e-12))); }
  // growth rate of the powers of a matrix: its spectral radius
  const radius = M => { let v = [1, .3, -.7, .2], log = 0; for (let k = 0; k < 900; k++) { v = M.map(row => row.reduce((s, m, j) => s + m * v[j], 0)); const n = Math.hypot(...v); v = v.map(x => x / n); if (k >= 300) log += Math.log(n); } return Math.exp(log / 600); };
  const product = w => { const [a, b] = slopes(w); return radius(mul(a, b)); };
  near(product(W_STAR), 1, 1e-6); assert.ok(product(.19) < .99); assert.ok(product(.195) > 1.01);
  // each map alone still shrinks them there: the scheme first fails at points whose address alternates
  const [a, b] = slopes(W_STAR); assert.ok(radius(a) < .9 && radius(b) < .9);
  // and at w = 1/4 each map alone stops shrinking: 1/4 is where Dyn, Levin and Gregory excluded a continuous derivative
  const [c, d] = slopes(.25); near(radius(c), 1, 5e-3); near(radius(d), 1, 5e-3);
});

test('the largest turn tends to 0 inside the smooth range and stays large outside it', () => {
  const smooth = record(POLYGON, four(1 / 16), 12).map(r => r.turn), rough = record(POLYGON, four(.25), 12).map(r => r.turn), cut = record(POLYGON, CORNER, 12).map(r => r.turn);
  assert.ok(smooth[12] < .5 && smooth[12] < smooth[8] / 4 && smooth[8] < smooth[4] / 4, `w = 1/16: ${smooth.map(t => t.toFixed(2))}`);
  assert.ok(rough.slice(5).every(t => t > 170), `w = 1/4: ${rough.map(t => t.toFixed(1))}`);
  // corner cutting halves the largest turn in the long run
  assert.ok(cut[12] < .1 && cut.every((t, k) => k === 0 || t <= cut[k - 1] + 1e-9), `corner cutting: ${cut.map(t => t.toFixed(2))}`);
  for (let k = 7; k <= 12; k++) near(cut[k] / cut[k - 1], .5, .02);
  // with w = 0 the polygon does not change, so its corners stay
  const still = record(POLYGON, four(0), 6); still.forEach(r => { near(r.turn, still[0].turn, 1e-9); near(r.length, still[0].length, 1e-12); });
  assert.equal(largestTurn([[0, 0], [1, 0], [1, 1], [0, 1]]), 90); near(largestTurn([[0, 0], [2, 0], [1, 1]]), 135, 1e-12);
  // a doubled point has no direction and is left out
  assert.equal(largestTurn([[0, 0], [1, 0], [1, 0], [1, 1], [0, 1]]), 90);
});

test('the length settles inside the smooth range and keeps growing for a large w', () => {
  near(perimeter([[0, 0], [3, 0], [3, 4]]), 12, 1e-12);
  const smooth = record(POLYGON, four(1 / 16), 14), rough = record(POLYGON, four(.3), 14), cut = record(POLYGON, CORNER, 14);
  assert.ok(Number.isNaN(smooth[0].ratio)); assert.deepEqual(smooth.map(r => r.points), Array.from({length: 15}, (_, k) => 6 * 2 ** k));
  near(smooth[14].ratio, 1, 1e-6); near(cut[14].ratio, 1, 1e-6);
  // The four-point polygons are inscribed in each other, so the length never falls. Corner cutting never lengthens.
  for (let k = 1; k <= 14; k++) { assert.ok(rough[k].length >= rough[k - 1].length); assert.ok(smooth[k].length >= smooth[k - 1].length - 1e-12); assert.ok(cut[k].length <= cut[k - 1].length + 1e-12); }
  // at w = 0.3 each step adds about a tenth, at every step that is computed
  for (let k = 8; k <= 14; k++) assert.ok(rough[k].ratio > 1.09 && rough[k].ratio < 1.16, `step ${k}: ratio ${rough[k].ratio}`);
  assert.ok(rough[14].length > 5 * rough[0].length);
});

test('two steps of the four-point scheme shorten the longest side for every w up to 0.3', () => {
  for (const w of [0, .05, 1 / 16, .15, W_STAR, .25, .3]) {
    near(sideFactor(w, 1), .5 + 2 * w, 1e-12); near(sideFactor(w, 2), .25 + w + 4 * w * w, 1e-12);
    assert.ok(sideFactor(w, 2) < 1);
    const longest = P => Math.max(...P.map((p, i) => Math.hypot(P[(i + 1) % P.length][0] - p[0], P[(i + 1) % P.length][1] - p[1])));
    for (const seed of [1, 2, 3]) { const P = randomPolygon(8, seed); assert.ok(longest(subdivide(P, four(w), 2)) <= sideFactor(w, 2) * longest(P) + 1e-12); }
  }
  // the bound of two steps is below 1 exactly for w < (√13 − 1)/8
  const edge = (Math.sqrt(13) - 1) / 8; near(sideFactor(edge, 2), 1, 1e-12); assert.ok(sideFactor(edge - .01, 2) < 1 && sideFactor(edge + .01, 2) > 1);
});

test('the two matrices of a window give the same polygons as the scheme', () => {
  for (const scheme of [CORNER, four(1 / 16), four(.24)]) {
    for (const S of windowMatrices(scheme)) for (const row of S) near(row.reduce((a, b) => a + b, 0), 1, 1e-12);
    const P = randomPolygon(7, 8), n = P.length;
    for (const i of [0, 3, 6]) for (const depth of [0, 1, 4, 7]) {
      const piece = pieceOf(scheme, windows(scheme, windowAt(P, scheme, i), depth)), Q = subdivide(P, scheme, depth), size = 2 ** depth, at = j => Q[((j % Q.length) + Q.length) % Q.length];
      assert.equal(windows(scheme, windowAt(P, scheme, i), depth).length, size);
      if (scheme.kind === 'four') {
        // the piece between P_i and P_{i+1}: the points 2^depth·i … 2^depth·(i + 1) of the polygon
        assert.equal(piece.length, size + 1);
        piece.forEach((p, k) => { near(p[0], at(size * i + k)[0], 1e-12); near(p[1], at(size * i + k)[1], 1e-12); });
      } else {
        // the arc at P_i: the points 2^depth·(i − 1) + 1 … 2^depth·i, between the midpoints of the two sides next to them
        assert.equal(piece.length, size + 2);
        piece.slice(1, -1).forEach((p, k) => { near(p[0], at(size * (i - 1) + 1 + k)[0], 1e-12); near(p[1], at(size * (i - 1) + 1 + k)[1], 1e-12); });
        const start = splinePoint(P, i, 0), end = splinePoint(P, i, 1); near(piece[0][0], start[0], 1e-12); near(piece[0][1], start[1], 1e-12); near(piece.at(-1)[0], end[0], 1e-12); near(piece.at(-1)[1], end[1], 1e-12);
      }
    }
    assert.equal(windowAt(P, scheme, 0).length, scheme.kind === 'four' ? 6 : 3); assert.deepEqual(windowAt(P, CORNER, 0), [P[n - 1], P[0], P[1]]);
  }
});

test('a parabola arc is the attractor of two affine maps of the plane', () => {
  for (const seed of [1, 2, 3, 4]) {
    const W = randomPolygon(3, seed), maps = planeMaps(W), [S0, S1] = windowMatrices(CORNER);
    // each map sends the three control points to the control points of one half
    applyMatrix(S0, W).forEach((q, k) => { const p = applyMap(maps[0], W[k]); near(p[0], q[0], 1e-12); near(p[1], q[1], 1e-12); });
    applyMatrix(S1, W).forEach((q, k) => { const p = applyMap(maps[1], W[k]); near(p[0], q[0], 1e-12); near(p[1], q[1], 1e-12); });
    // the arc, evaluated directly
    const arc = Array.from({length: 4001}, (_, k) => splinePoint(W, 1, k / 4000));
    // the union of the two images of the arc is the arc
    const halves = [...arc.map(p => applyMap(maps[0], p)), ...arc.map(p => applyMap(maps[1], p))]; assert.ok(hausdorff(halves.filter((_, k) => k % 4 === 0), arc) < 1e-3);
    arc.filter((_, k) => k % 400 === 0).forEach((p, k) => { const left = applyMap(maps[0], p), right = applyMap(maps[1], p), t = k / 10, a = splinePoint(W, 1, t / 2), b = splinePoint(W, 1, .5 + t / 2); near(left[0], a[0], 1e-12); near(left[1], a[1], 1e-12); near(right[0], b[0], 1e-12); near(right[1], b[1], 1e-12); });
    // the chaos game with the two maps, from a start far away, lands on the arc and fills it
    const game = chaosGame(maps, 3000, seed, [7, -5]); assert.ok(Math.max(...game.map(p => offArc(W, p))) < 1e-7); assert.ok(hausdorff(game, arc) < 5e-3);
    assert.ok(Math.max(...arc.map(p => offArc(W, p))) < 1e-12);
    // the deterministic iteration from one far point: after 10 steps of the Hutchinson operator there are 2^10 points, all near the arc
    const dots = images(maps, [[7, -5]], 10).map(list => list[0]); assert.equal(dots.length, 1024); assert.ok(hausdorff(dots, arc) < 4e-2, `${hausdorff(dots, arc)}`);
    // two more steps bring the points closer by a factor of about 4: the ratio of the two maps is 1/2
    const deeper = images(maps, [[7, -5]], 12).map(list => list[0]), gap = list => Math.max(...list.map(p => distanceTo(p, arc)));
    assert.ok(gap(deeper) < gap(dots) / 3, `${gap(deeper)} after ${gap(dots)}`);
    // the images of the triangle that holds the arc are the triangles of the windows
    const tri = hullTriangle(W), byMaps = images(maps, tri, 5), byWindows = windows(CORNER, W, 5).map(hullTriangle);
    byMaps.forEach((t, k) => t.forEach((p, c) => { near(p[0], byWindows[k][c][0], 1e-12); near(p[1], byWindows[k][c][1], 1e-12); }));
    // both maps have the eigenvalues 1/2 and 1/4: trace 3/4 and determinant 1/8
    for (const T of maps) { near(T.m[0] + T.m[3], .75, 1e-10); near(T.m[0] * T.m[3] - T.m[1] * T.m[2], .125, 1e-10); }
    // measured along the two sides of the control triangle, both maps are contractions with the ratio 1/2
    for (const T of maps) near(sideNorm(T, W), .5, 1e-10);
  }
  // three control points on one line fix no affine map of the plane
  assert.equal(planeMaps([[0, 0], [1, 1], [2, 2]]), null); assert.equal(affineThrough([[0, 0], [1, 0], [3, 0]], [[0, 0], [1, 0], [0, 1]]), null);
  const T = affineThrough([[0, 0], [1, 0], [0, 1]], [[2, 3], [3, 3], [2, 5]]); assert.deepEqual(applyMap(T, [1, 1]), [3, 5]);
  assert.deepEqual(applyMap(compose(T, T), [0, 0]), applyMap(T, applyMap(T, [0, 0])));
  // a thin triangle: one of the maps stretches some Euclidean distances, so it is not a contraction of the plane with the usual distance
  const thin = [[0, 0], [1, 0], [1, .05]], [left] = planeMaps(thin), up = [left.m[1], left.m[3]]; assert.ok(Math.hypot(...up) > 1); near(sideNorm(left, thin), .5, 1e-10);
});

test('a piece of the four-point curve is the image of the attractor of its two matrices', () => {
  for (const w of [1 / 16, .15, .28]) {
    const P = randomPolygon(8, 21), scheme = four(w), W = windowAt(P, scheme, 2);
    // the piece between P_2 and P_3 after 13 steps, and 3000 points of the game on lists of six weights
    const piece = subdivide(P, scheme, 13).slice(2 * 8192, 3 * 8192 + 1), game = chaosWindow(scheme, W, 3000, 4);
    assert.ok(Math.max(...game.map(p => distanceTo(p, piece))) < 1e-3, `w = ${w}`); assert.ok(hausdorff(game, piece.filter((_, k) => k % 16 === 0)) < 2e-2, `w = ${w}`);
  }
  // for three control points the game on weights is the chaos game of the two maps of the plane
  const W = randomPolygon(3, 9), arc = Array.from({length: 4001}, (_, k) => splinePoint(W, 1, k / 4000));
  assert.ok(Math.max(...chaosWindow(CORNER, W, 3000, 2).map(p => offArc(W, p))) < 1e-7); assert.ok(hausdorff(chaosWindow(CORNER, W, 3000, 2), arc) < 1e-2);
});

test('the Takagi curve and the parabola come from the same two maps with another factor', () => {
  // a = 1/4: the attractor is the parabola y = 2x(1 − x)
  for (const [x, y] of chaosGame(takagiMaps(.25), 3000, 6, [.3, 5])) near(y, 2 * x * (1 - x), 1e-12);
  for (const x of [0, .1, .25, 1 / 3, .5, .77, 1]) near(takagi(x, .25), 2 * x * (1 - x), 1e-12);
  // a = 1/2: the attractor is the graph of the Takagi function, which has the value 2/3 at x = 1/3
  for (const [x, y] of chaosGame(takagiMaps(.5), 3000, 6, [.3, 5])) near(y, takagi(x, .5), 1e-7);
  near(takagi(1 / 3), 2 / 3, 1e-12); near(takagi(.5), .5, 1e-12);
  // With a = 1/4 the two maps are the two maps of corner cutting. The parabola is the arc with the triangle
  // (0, 0), (1/2, 1), (1, 0) around it, so its three control points are A = (−1/2, −1), B = (1/2, 1), C = (3/2, −1).
  const cut = planeMaps([[-.5, -1], [.5, 1], [1.5, -1]]);
  takagiMaps(.25).forEach((T, k) => { T.m.forEach((v, j) => near(v, cut[k].m[j], 1e-12)); T.t.forEach((v, j) => near(v, cut[k].t[j], 1e-12)); });
  for (const t of [0, .2, .5, .9, 1]) { const [x, y] = splinePoint([[-.5, -1], [.5, 1], [1.5, -1]], 1, t); near(y, 2 * x * (1 - x), 1e-12); }
  // For every a the two maps are the maps of fractal interpolation through (0, 0), (1/2, 1/2), (1, 0) with the
  // vertical scaling factor a: they send the two ends of the graph to neighbouring data points, and a is the factor of y.
  for (const a of [.25, .5, .7]) {
    const [l, r] = takagiMaps(a); assert.deepEqual(applyMap(l, [0, 0]), [0, 0]); assert.deepEqual(applyMap(l, [1, 0]), [.5, .5]); assert.deepEqual(applyMap(r, [0, 0]), [.5, .5]); assert.deepEqual(applyMap(r, [1, 0]), [1, 0]);
    assert.equal(l.m[1], 0); assert.equal(r.m[1], 0); assert.equal(l.m[3], a); assert.equal(r.m[3], a);
  }
  // each map sends the graph to its left or its right half
  for (const a of [.25, .5, .7]) for (const x of [.13, .6]) { const [l, r] = takagiMaps(a), p = [x, takagi(x, a)], pl = applyMap(l, p), pr = applyMap(r, p); near(pl[0], x / 2, 1e-15); near(pl[1], takagi(x / 2, a), 1e-7); near(pr[0], (x + 1) / 2, 1e-15); near(pr[1], takagi((x + 1) / 2, a), 1e-7); }
});

test('box counting gives 1 for the smooth curves and more for a large w', () => {
  const circle = Array.from({length: 4096}, (_, k) => [Math.cos(2 * Math.PI * k / 4096), Math.sin(2 * Math.PI * k / 4096)]), counts = boxCounts(circle);
  assert.deepEqual(counts.map(c => c.side), [16, 32, 64, 128, 256, 512]); assert.ok(counts.every((c, k) => k === 0 || c.count > counts[k - 1].count));
  near(boxSlope(counts), 1, .03); near(boxSlope([{side: 2, count: 4}, {side: 4, count: 16}, {side: 8, count: 64}]), 2, 1e-12);
  near(boxSlope(boxCounts(subdivide(POLYGON, CORNER, 11))), 1, .04); near(boxSlope(boxCounts(subdivide(POLYGON, four(1 / 16), 11))), 1, .04);
  const rough = boxSlope(boxCounts(subdivide(POLYGON, four(.3), 12))); assert.ok(rough > 1.12 && rough < 1.35, `slope ${rough} at w = 0.3`);
  assert.ok(boxSlope(boxCounts(subdivide(POLYGON, four(.2), 12))) < rough - .08);
});

test('the numbers that the text quotes for the polygon at the start', () => {
  const turn = (w, step) => record(START, four(w), step)[step].turn;
  // the largest turn after 7 steps: below 6° at w = 1/16, 32° at w = 0.15, 106° at w = 0.19 and 118° at w = 0.195
  assert.ok(turn(1 / 16, 7) < 6 && turn(1 / 16, 7) > 5); near(turn(.15, 7), 32, .5); near(turn(.19, 7), 106, .5); near(turn(.195, 7), 118, .5);
  assert.ok(.19 < W_STAR && W_STAR < .195);
  // the readings of the figure at its start: corner cutting, step 4
  const cut = record(START, CORNER, 4)[4]; assert.equal(cut.points, 112); near(cut.turn, 9.39, .005); near(cut.ratio, .9986, 5e-5);
  // the same lengths from the two ways of computing them
  const slow = record(START, four(.3), 9).map(r => r.length), fast = fourPointLengths(START, .3, 9); slow.forEach((v, k) => near(v, fast[k], 1e-9));
  // w = 0.3: a step adds 14% to the length at step 7 and 11% at step 21
  const rough = fourPointLengths(START, .3, 21), ratio = (list, k) => list[k] / list[k - 1];
  near(ratio(rough, 7), 1.14, .005); near(ratio(rough, 21), 1.11, .005);
  for (let k = 8; k <= 21; k++) assert.ok(ratio(rough, k) > 1.1, `step ${k}: ${ratio(rough, k)}`);
  // w = 0.2: the growth dies out, 0.03% at step 21
  const mild = fourPointLengths(START, .2, 21); near(ratio(mild, 21), 1.0003, .00005);
  for (let k = 8; k <= 21; k++) assert.ok(ratio(mild, k) < ratio(mild, k - 1));
  // with w = 0.3 the curve of the start polygon stays inside the picture
  for (const [x, y] of subdivide(START, four(.3), 12)) assert.ok(x > .03 && x < .97 && y > .03 && y < .97);
});
