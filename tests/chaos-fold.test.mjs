import test from 'node:test';
import assert from 'node:assert/strict';
import {HENON, IKEDA, MAPS, henon, ikeda, determinant, applyParts, areaFactor, henonFixedPoints, henonEigenvalues, HENON_TRAP, HENON_FRAMES,
  ikedaFixedPoint, ikedaTrapRadius, insideConvex, squareIsSafe, squareLoop, imageOutline, squareImage, polygonArea, polygonLength,
  accumulate, settle, lyapunov, orbitPoints, henonEigenvectors} from '../memory-lab/chaos/engine-fold.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const random = seededRandom(6);
const points = (n, r) => Array.from({length: n}, () => [r * (2 * random() - 1), r * (2 * random() - 1)]);
// the Jacobian matrix [a, b, c, d] of a map by central differences
const numeric = (g, x, y, h = 1e-6) => { const [px, py] = g(x + h, y), [mx, my] = g(x - h, y), [qx, qy] = g(x, y + h), [nx, ny] = g(x, y - h); return [(px - mx) / (2 * h), (qx - nx) / (2 * h), (py - my) / (2 * h), (qy - ny) / (2 * h)]; };

test('the three parts of a step make the whole step, and their area factors make the determinant', () => {
  for (const [kind, p] of [['henon', HENON], ['ikeda', IKEDA], ['ikeda', {u: .7}], ['henon', {a: 1.2, b: .2}]]) {
    for (const [x, y] of points(50, 1.5)) {
      const whole = MAPS[kind].step(x, y, p), parts = applyParts(kind, p, 3, x, y);
      near(parts[0], whole[0], 1e-14); near(parts[1], whole[1], 1e-14);
      const six = applyParts(kind, p, 6, x, y), twice = MAPS[kind].step(...whole, p); near(six[0], twice[0], 1e-12); near(six[1], twice[1], 1e-12);
    }
    assert.equal(areaFactor(kind, p, 0), 1); near(areaFactor(kind, p, 3), Math.abs(determinant(kind, p)), 1e-15); near(areaFactor(kind, p, 30), Math.abs(determinant(kind, p)) ** 10, 1e-12);
  }
  assert.equal(determinant('henon', HENON), -.3); near(determinant('ikeda', IKEDA), .81, 1e-15);
});

test('the Jacobian determinant is −b for the Hénon map and u² for the Ikeda map, at every point', () => {
  for (const [kind, p, det] of [['henon', HENON, -.3], ['henon', {a: 1.1, b: -.4}, .4], ['ikeda', IKEDA, .81], ['ikeda', {u: .6}, .36]]) {
    for (const [x, y] of points(200, 2)) {
      const J = MAPS[kind].jacobian(x, y, p), N = numeric((s, t) => MAPS[kind].step(s, t, p), x, y);
      for (let i = 0; i < 4; i++) near(J[i], N[i], 2e-6 * (1 + Math.abs(J[i])), `${kind} entry ${i} at (${x}, ${y})`);
      near(J[0] * J[3] - J[1] * J[2], det, 1e-12, `${kind} det at (${x}, ${y})`);
    }
  }
});

test('the inverse of the Hénon map is (x′, y′) ↦ (y′/b, x′ − 1 + a·y′²/b²)', () => {
  const {a, b} = HENON;
  for (const [x, y] of points(100, 2)) { const [X, Y] = henon(x, y); near(Y / b, x, 1e-13); near(X - 1 + a * Y * Y / (b * b), y, 1e-12); }
});

test('the fixed point and its eigenvalues agree with Hénon (1976), equations (12) and (13)', () => {
  const [[x, y], [x2, y2]] = henonFixedPoints();
  near(x, .63135448, 5e-9); near(y, .18940634, 5e-9);
  for (const [s, t] of [[x, y], [x2, y2]]) { const [X, Y] = henon(s, t); near(X, s, 1e-15); near(Y, t, 1e-15); }
  const [l1, l2] = henonEigenvalues(x);
  near(l1, .15594632, 5e-9); near(l2, -1.92373886, 5e-9); near(l1 * l2, -.3, 1e-15);
  // the eigenvalues are those of the Jacobian matrix: λ² − (trace) λ + det = 0
  const [A, B, C, D] = MAPS.henon.jacobian(x, y, HENON);
  for (const l of [l1, l2]) near(l * l - (A + D) * l + (A * D - B * C), 0, 1e-14);
  // Hénon's equations (9) and (10): the fixed points are real for a > −(1 − b)²/4 and one is attracting for a < 3(1 − b)²/4
  const b = .3, a0 = -((1 - b) ** 2) / 4, a1 = 3 * (1 - b) ** 2 / 4;
  assert.ok(Number.isNaN(henonFixedPoints({a: a0 - 1e-3, b})[0][0])); assert.ok(Number.isFinite(henonFixedPoints({a: a0 + 1e-3, b})[0][0]));
  const largest = a => Math.max(...henonEigenvalues(henonFixedPoints({a, b})[0][0], {a, b}).map(Math.abs));
  assert.ok(largest(a1 - 1e-3) < 1 && largest(a1 + 1e-3) > 1); near(largest(a1), 1, 1e-12);
});

test('Hénon\'s quadrilateral ABCD is mapped into itself', () => {
  // the image of the region is the region bounded by the image of its edge, and ABCD is convex
  for (let k = 0; k < 4; k++) {
    const [x0, y0] = HENON_TRAP[k], [x1, y1] = HENON_TRAP[(k + 1) % 4];
    for (let j = 0; j <= 20000; j++) { const t = j / 20000, [X, Y] = henon(x0 + t * (x1 - x0), y0 + t * (y1 - y0)); assert.ok(insideConvex(HENON_TRAP, X, Y), `edge ${k}, t = ${t}`); }
  }
  // it holds the attracting fixed point's twin, the fixed point on the attractor, and a long orbit; not the other fixed point
  const [[x, y], [x2, y2]] = henonFixedPoints();
  assert.ok(insideConvex(HENON_TRAP, x, y)); assert.ok(!insideConvex(HENON_TRAP, x2, y2));
  let [s, t] = [0, 0]; for (let k = 0; k < 100000; k++) { [s, t] = henon(s, t); assert.ok(insideConvex(HENON_TRAP, s, t)); }
  // Hénon's first iterates from (0, 0): (1, 0), (−0.4, 0.3), (1.076, −0.12)
  const p1 = henon(0, 0), p2 = henon(...p1), p3 = henon(...p2);
  assert.deepEqual(p1, [1, 0]); near(p2[0], -.4, 1e-15); near(p2[1], .3, 1e-15); near(p3[0], 1.076, 1e-14); near(p3[1], -.12, 1e-15);
});

test('Hénon\'s frames: each holds the fixed point, is 10 times smaller than the one before, and is 2.5 times wider than high', () => {
  const [[x, y]] = henonFixedPoints();
  HENON_FRAMES.forEach(([x0, x1, y0, y1], k) => {
    assert.ok(x0 < x && x < x1 && y0 < y && y < y1); near((x1 - x0) / (y1 - y0), 2.5, 1e-9);
    if (k) near((HENON_FRAMES[k - 1][1] - HENON_FRAMES[k - 1][0]) / (x1 - x0), 10, 1e-9);
  });
});

test('the Ikeda map keeps the disc |z| ≤ 1/(1 − u), and its fixed point is found', () => {
  for (const u of [.5, .7, .9]) {
    const R = ikedaTrapRadius({u});
    for (let k = 0; k < 2000; k++) { const r = R * Math.sqrt(random()), a = 2 * Math.PI * random(), [X, Y] = ikeda(r * Math.cos(a), r * Math.sin(a), {u}); assert.ok(Math.hypot(X, Y) <= R + 1e-12); }
    const [x, y] = ikedaFixedPoint({u}), [X, Y] = ikeda(x, y, {u}); near(X, x, 1e-14); near(Y, y, 1e-14);
  }
  near(ikedaTrapRadius(IKEDA), 10, 1e-12);
});

test('the outline of the image has the area that the determinant predicts', () => {
  const [[x, y]] = henonFixedPoints(), square = {cx: x, cy: y, side: .1};
  for (let k = 0; k <= 9; k++) {
    const o = squareImage('henon', HENON, k, square, {tol: 2e-4}), area = polygonArea(o) / .01;
    near(Math.abs(area), areaFactor('henon', HENON, k), 2e-4 * areaFactor('henon', HENON, k), `Hénon, ${k} parts`);
    // the flip reverses the orientation once in each step
    assert.equal(Math.sign(area), (-1) ** Math.floor(k / 3));
  }
  const [s, t] = ikedaFixedPoint(), sq = {cx: s, cy: t, side: .2};
  for (let k = 0; k <= 24; k += 3) {
    const o = squareImage('ikeda', IKEDA, k, sq, {tol: 1e-3});
    near(polygonArea(o) / .04, .81 ** (k / 3), 2e-4, `Ikeda, ${k / 3} steps`);
  }
  // the square itself, and the length of its edge
  const o = imageOutline((a, b) => [a, b], squareLoop(0, 0, 2)); near(polygonArea(o), 4, 1e-12); near(polygonLength(o), 8, 1e-12);
});

test('the outline grows: its length after n steps', () => {
  const [[x, y]] = henonFixedPoints(), square = {cx: x, cy: y, side: .1};
  const lengths = [0, 3, 6, 9, 12, 15, 18, 21, 24].map(k => polygonLength(squareImage('henon', HENON, k, square, {tol: 1e-3})) / .4);
  for (let n = 2; n < lengths.length; n++) assert.ok(lengths[n] > lengths[n - 1], `length after ${n} steps`);
  assert.ok(lengths[8] > 50 && lengths[8] < 100, `after 8 steps ${lengths[8]}`);
  // the finer frame adds points only near the frame
  const coarse = squareImage('henon', HENON, 12, square, {tol: .006}), fine = squareImage('henon', HENON, 12, square, {tol: .006, box: HENON_FRAMES[2], boxTol: 3e-6});
  assert.ok(fine.count > coarse.count); near(polygonLength(fine), polygonLength(coarse), .01 * polygonLength(coarse));
});

test('the counted orbit is the plain orbit', () => {
  const r = ([x0, x1, y0, y1], w, h) => ({x0, x1, y0, y1, w, h, counts: new Uint32Array(w * h), hits: 0});
  for (const [kind, p] of [['henon', HENON], ['ikeda', IKEDA]]) {
    const [x, y] = settle(kind, p), boxes = [r([-1.5, 1.5, -1.5, 1.5], 60, 60), r(kind === 'henon' ? HENON_FRAMES[0] : [.3, .7, .1, .3], 50, 20)];
    const state = {x, y, n: 0}; accumulate(kind, p, state, 30000, boxes); accumulate(kind, p, state, 20000, boxes);
    let [s, t] = [x, y], inside = [0, 0];
    for (let k = 0; k < 50000; k++) { [s, t] = MAPS[kind].step(s, t, p); boxes.forEach((b, i) => { if (s >= b.x0 && s < b.x1 && t >= b.y0 && t < b.y1) inside[i]++; }); }
    assert.equal(state.n, 50000); near(state.x, s, 1e-6); assert.deepEqual(boxes.map(b => b.hits), inside);
    for (const b of boxes) assert.equal(b.counts.reduce((m, v) => m + v, 0), b.hits);
  }
});

test('the two Lyapunov exponents add up to ln |det|', () => {
  const h = lyapunov('henon', HENON), k = lyapunov('ikeda', IKEDA);
  near(h.largest + h.smallest, Math.log(.3), 1e-12); near(k.largest + k.smallest, Math.log(.81), 1e-12);
  assert.ok(h.largest > .41 && h.largest < .43, `Hénon: ${h.largest}`); assert.ok(k.largest > .45 && k.largest < .55, `Ikeda: ${k.largest}`);
  // where the fixed point attracts, the largest exponent is the logarithm of the larger eigenvalue there
  const p = {a: .3, b: .3}, [[x]] = henonFixedPoints(p), [l1, l2] = henonEigenvalues(x, p);
  near(lyapunov('henon', p, {steps: 20000}).largest, Math.log(Math.max(Math.abs(l1), Math.abs(l2))), 1e-3);
});

test('for u = 0.85 the orbit of the figure settles on a cycle of 10 points and the exponent is negative', () => {
  const p = {u: .85}; let [x, y] = settle('ikeda', p, [.1, .1], 20000); const [x0, y0] = [x, y];
  let period = 0; for (let k = 1; k <= 100; k++) { [x, y] = ikeda(x, y, p); if (Math.hypot(x - x0, y - y0) < 1e-9) { period = k; break; } }
  assert.equal(period, 10); assert.ok(lyapunov('ikeda', p).largest < -.1);
});

test('a square is moved only where no point of it can escape', () => {
  const [[x, y]] = henonFixedPoints();
  // the square of the figure sticks out of the quadrilateral, but its first image lies inside it
  assert.ok(!squareIsSafe('henon', HENON, x, y, .1, 0)); assert.ok(squareIsSafe('henon', HENON, x, y, .1, 1));
  assert.ok(squareIsSafe('henon', HENON, 0, 0, .1, 0)); assert.ok(!squareIsSafe('henon', HENON, -1.13, -.34, .1)); assert.ok(!squareIsSafe('henon', HENON, 1.5, -1.2, .1));
  // a square that is accepted does not escape in 30 steps
  for (const [cx, cy] of points(150, 1.5)) if (squareIsSafe('henon', HENON, cx, cy, .1)) for (const [dx, dy] of [[-.05, -.05], [.05, .05], [0, 0]]) { let [s, t] = [cx + dx, cy + dy]; for (let k = 0; k < 30; k++) [s, t] = henon(s, t); assert.ok(Math.abs(s) < 2, `(${cx}, ${cy})`); }
  assert.ok(squareIsSafe('ikeda', IKEDA, 9.95, 0, .2) === false); assert.ok(squareIsSafe('ikeda', IKEDA, 7, 0, .2));
  assert.ok(insideConvex([[0, 0], [1, 0], [1, 1], [0, 1]], .5, .5)); assert.ok(!insideConvex([[0, 0], [1, 0], [1, 1], [0, 1]], 1.5, .5));
});

test('the listed states of a run are the plain loop, and a run that escapes ends early', () => {
  const o = orbitPoints('henon', HENON, [0, 0], 1000);
  assert.equal(o.count, 1001); assert.deepEqual([o.xs[0], o.ys[0], o.xs[1], o.ys[1]], [0, 0, 1, 0]);
  let [x, y] = [0, 0]; for (let k = 0; k < 1000; k++) [x, y] = henon(x, y);
  assert.equal(o.xs[1000], x); assert.equal(o.ys[1000], y);
  const skipped = orbitPoints('henon', HENON, [0, 0], 10, 990); assert.equal(skipped.xs[10], x);
  // the starts of the first figure stay bounded for 100,000 passes; a start far out escapes
  for (const s of [[0, 0], [-1, .4], [.6, -.3]]) { const r = orbitPoints('henon', HENON, s, 100000); assert.equal(r.count, 100001); assert.ok(r.xs.every(v => Math.abs(v) < 1.5)); }
  const out = orbitPoints('henon', HENON, [2, 2], 100); assert.ok(out.count < 20);
  // the Ikeda map at u = 0.6 settles on a loop of 4
  const ik = orbitPoints('ikeda', {u: .6}, [.1, .1], 8, 20000);
  for (let k = 0; k < 4; k++) near(Math.hypot(ik.xs[k + 4] - ik.xs[k], ik.ys[k + 4] - ik.ys[k]), 0, 1e-9);
  assert.ok(Math.hypot(ik.xs[2] - ik.xs[0], ik.ys[2] - ik.ys[0]) > 1e-3);
});

test('at the fixed point, one pass squeezes one direction by 0.156 and stretches the other by −1.924', () => {
  const [[x, y]] = henonFixedPoints(), [squeeze, stretch] = henonEigenvectors(x), [A, B, C, D] = MAPS.henon.jacobian(x, y, HENON);
  near(squeeze.value, .15594632, 5e-9); near(stretch.value, -1.92373886, 5e-9);
  for (const {value, dir: [u, v]} of [squeeze, stretch]) { near(Math.hypot(u, v), 1, 1e-15); near(A * u + B * v, value * u, 1e-14); near(C * u + D * v, value * v, 1e-14); }
  // a small step along each direction, through the whole map
  for (const {value, dir: [u, v]} of [squeeze, stretch]) { const h = 1e-7, [X, Y] = henon(x + h * u, y + h * v); near((X - x) / h, value * u, 1e-6); near((Y - y) / h, value * v, 1e-6); }
});
