import test from 'node:test';
import assert from 'node:assert/strict';
import {DELTA, ALPHA, R_INFINITY, MYRBERG, MAPS, returnOfHalf, newton, superstable, cascadeTable, accumulation, cOfR, zOfX, rOfC,
  wholeView, zoomView, PERIOD3, period3View, windowOnset, viewFromRectangle, viewAround, diagram, advance, clearCounts, shades,
  escapeTime, period} from '../memory-lab/chaos/engine-cascade.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const logistic = MAPS.logistic, sine = MAPS.sine;
const iterate = (map, p, x, n) => { for (let k = 0; k < n; k++) x = map.f(p, x); return x; };

test('the constants agree with the digits of the OEIS', () => {
  // A006890, A006891, A098587, A218453
  assert.equal(DELTA.toFixed(14), '4.66920160910299'); assert.equal(ALPHA.toFixed(14), '2.50290787509589');
  assert.equal(R_INFINITY.toFixed(14), '3.56994567187094'); assert.equal(MYRBERG.toFixed(15), '1.401155189092051');
});

test('the first superstable parameters are exact: R0 = 2 and R1 = 1 + √5, and a0 = ½ for the sine map', () => {
  const R = superstable(logistic, 3), A = superstable(sine, 2);
  near(R[0], 2, 1e-15); near(R[1], 1 + Math.sqrt(5), 4e-16);
  // R1 is a root of r³ − 4r² + 8 = (r − 2)(r² − 2r − 4)
  near(R[1] ** 3 - 4 * R[1] ** 2 + 8, 0, 1e-13);
  near(A[0], .5, 1e-15);
  // R2 by bisection on f⁴(½) − ½, independent of Newton's method; the sign changes once between 3.45 and 3.53
  let lo = 3.45, hi = 3.53; const F = r => returnOfHalf(logistic, r, 4).value;
  assert.ok(F(lo) * F(hi) < 0);
  for (let k = 0; k < 80; k++) { const mid = (lo + hi) / 2; if (F(lo) * F(mid) <= 0) hi = mid; else lo = mid; }
  near(R[2], lo, 1e-14, 'R2');
});

test('the derivative that Newton uses is the derivative of F', () => {
  for (const [map, p] of [[logistic, 3.55], [logistic, 3.2], [sine, .86]]) for (const q of [1, 4, 16]) {
    const h = 1e-7, slope = returnOfHalf(map, p, q).slope, numeric = (returnOfHalf(map, p + h, q).value - returnOfHalf(map, p - h, q).value) / (2 * h);
    near(slope, numeric, 1e-5 * Math.max(1, Math.abs(slope)), `q = ${q}`);
  }
});

test('at R_n the point ½ lies on a cycle of period exactly 2ⁿ, and the parameters increase toward R∞', () => {
  for (const map of [logistic, sine]) {
    const R = superstable(map, 13);
    for (let n = 0; n < 13; n++) {
      assert.ok(Number.isFinite(R[n]), `R${n}`);
      near(iterate(map, R[n], .5, 2 ** n), .5, 1e-6, `period 2^${n}`);
      // not a shorter period: after half the steps the orbit is away from ½
      // (that distance shrinks like |α|^−n)
      if (n) assert.ok(Math.abs(iterate(map, R[n], .5, 2 ** (n - 1)) - .5) > .02 * ALPHA ** -n, `R${n} has period 2^${n}, not 2^${n - 1}`);
      if (n) assert.ok(R[n] > R[n - 1]);
    }
    if (map === logistic) assert.ok(R[12] < R_INFINITY);
  }
});

test('the ratios of the gaps approach δ for both maps', () => {
  for (const map of [logistic, sine]) {
    const rows = cascadeTable(superstable(map, 13));
    assert.ok(Number.isNaN(rows[0].gap) && Number.isNaN(rows[1].ratio));
    for (let n = 2; n < 13; n++) near(rows[n].ratio, (rows[n - 1].gap) / rows[n].gap, 1e-12);
    // the errors shrink: from n = 10 on, the ratio agrees with δ to 6 digits
    near(rows[9].ratio, DELTA, 2e-5, 'n = 9');
    for (let n = 10; n < 13; n++) near(rows[n].ratio, DELTA, 5e-6, `n = ${n}`);
    assert.ok(Math.abs(rows[4].ratio - DELTA) > Math.abs(rows[8].ratio - DELTA));
  }
  // known values for the logistic map: δ₂ = 4.7089…, δ₃ = 4.6807…
  const rows = cascadeTable(superstable(logistic, 4));
  near(rows[2].ratio, 4.70894, 1e-5); near(rows[3].ratio, 4.68077, 1e-5);
});

test('the extrapolated end of the cascade agrees with the OEIS', () => {
  near(accumulation(superstable(logistic, 13)), R_INFINITY, 1e-11);
  // the sine map ends at another parameter, found the same way
  const A = superstable(sine, 13), end = accumulation(A);
  near(end, .8655792688, 1e-9); assert.ok(end > A[12]);
});

test('the change of variable z = r/2 − r·x turns the logistic map into z² + c', () => {
  const random = seededRandom(7);
  for (let k = 0; k < 200; k++) {
    const r = 4 * random(), x = random(), z = zOfX(r, x), next = zOfX(r, logistic.f(r, x));
    near(next, z * z + cOfR(r), 1e-13);
  }
  // r = 1 + √m gives c = (1 − m)/4
  for (const m of [4, 5, 6, 8, 9]) near(cOfR(1 + Math.sqrt(m)), (1 - m) / 4, 1e-15, `m = ${m}`);
  assert.equal(cOfR(3), -.75); assert.equal(cOfR(4), -2); assert.equal(cOfR(2), 0);
  near(cOfR(R_INFINITY), -MYRBERG, 2e-15, 'Myrberg point');
  for (const r of [1, 2.8, 3.3, 3.9, 4]) near(rOfC(cOfR(r)), r, 1e-14);
  // the critical point ½ goes to 0
  assert.equal(zOfX(3.7, .5), 0);
});

test('the real points of the strip are in the Mandelbrot set, and the escape test agrees with known points', () => {
  for (const r of [2.8, 3, 3.3, 3.5, R_INFINITY, 3.7, 3.9, 4]) assert.equal(escapeTime(cOfR(r), 0, 300), 300, `r = ${r}`);
  assert.equal(escapeTime(-1, 0, 50), 50); assert.equal(escapeTime(-.1, .1, 50), 50); assert.equal(escapeTime(-1.3107, 0, 500), 500);
  assert.ok(escapeTime(.3, 0, 500) < 500); assert.ok(escapeTime(-2.01, 0, 500) < 500); assert.ok(escapeTime(-1.5, .2, 500) < 500);
  // the shortcut for the cardioid and the disc of period 2 agrees with plain iteration
  const plain = (cr, ci, limit) => { let zr = 0, zi = 0; for (let k = 0; k < limit; k++) { if (zr * zr + zi * zi > 4) return k; [zr, zi] = [zr * zr - zi * zi + cr, 2 * zr * zi + ci]; } return limit; };
  const random = seededRandom(3);
  for (let k = 0; k < 400; k++) { const cr = -2 + 2.5 * random(), ci = 1.2 * random(), a = escapeTime(cr, ci, 400), b = plain(cr, ci, 400); assert.equal(a === 400, b === 400, `c = ${cr} + ${ci}i`); }
});

test('the periods of the cascade and the window of period 3', () => {
  assert.equal(period(logistic, 2.9), 1); assert.equal(period(logistic, 3.2), 2); assert.equal(period(logistic, 3.5), 4); assert.equal(period(logistic, 3.56), 8);
  // the cycle of 2 stops attracting at 1 + √6
  assert.equal(period(logistic, 1 + Math.sqrt(6) - .01), 2); assert.equal(period(logistic, 1 + Math.sqrt(6) + .01), 4);
  // period 3 begins at 1 + √8 and attracts up to about 3.841499; then it doubles to 6
  assert.equal(period(logistic, PERIOD3 + 1e-4), 3); assert.equal(period(logistic, 3.841), 3); assert.equal(period(logistic, 3.845), 6);
  assert.equal(period(logistic, PERIOD3 - 1e-3), 0); assert.equal(period(logistic, 4), 0);
  near(windowOnset(logistic, 3), PERIOD3, 1e-5);
  const onset = windowOnset(sine, 3); assert.ok(onset > .93 && onset < .9385); assert.equal(period(sine, onset + 1e-4), 3);
  // the view of the window contains its superstable cycle of 3 at x = ½
  for (const map of [logistic, sine]) {
    const v = period3View(map), s = newton(map, (v.p0 + v.p1) / 2 - .002 * (v.p1 - v.p0) / .031, 3);
    assert.ok(s > v.p0 && s < v.p1 && v.x0 < .5 && v.x1 > .5, `superstable 3-cycle at ${s}`);
    near(iterate(map, s, .5, 3), .5, 1e-9);
  }
});

test('the zoom toward the end of the cascade scales by δ across and by |α| upward', () => {
  for (const map of [logistic, sine]) {
    const end = accumulation(superstable(map, 13)), w = wholeView(map), z0 = zoomView(map, end, 0);
    for (const key of ['p0', 'p1', 'x0', 'x1']) near(z0[key], w[key], 1e-15);
    for (const k of [1, 2.5, 5]) {
      const v = zoomView(map, end, k);
      near((w.p1 - w.p0) / (v.p1 - v.p0), DELTA ** k, 1e-9 * DELTA ** k); near((w.x1 - w.x0) / (v.x1 - v.x0), ALPHA ** k, 1e-9 * ALPHA ** k);
      near((end - v.p0) / (v.p1 - end), (end - w.p0) / (w.p1 - end), 1e-9); near((v.x0 + v.x1) / 2, .5, 1e-15);
    }
  }
  // at each whole step the superstable parameters inside the view move by one place: R_n+1 sits where R_n sat
  const R = superstable(logistic, 13), end = accumulation(R);
  const place = (v, p) => (p - v.p0) / (v.p1 - v.p0);
  for (let n = 6; n < 10; n++) near(place(zoomView(logistic, end, n + 1), R[n + 1]), place(zoomView(logistic, end, n), R[n]), 1e-4, `R${n}`);
});

test('rectangles and clicks give the expected views', () => {
  const v = {p0: 3, p1: 4, x0: 0, x1: 1};
  assert.deepEqual(viewFromRectangle(v, [.5, .25], [.2, .6]), {p0: 3.25, p1: 3.5, x0: .4, x1: .8});
  const a = viewAround(v, .5, .5, 2);
  near(a.p0, 3.25, 1e-15); near(a.p1, 3.75, 1e-15); near(a.x0, .25, 1e-15); near(a.x1, .75, 1e-15);
});

test('the diagram counts every step that lands in the view, and its shades lie between 0 and 1', () => {
  // at r = 3.2 every orbit sits on the cycle of 2: the visits fall in two pixels of each column
  const d = diagram(logistic, {p0: 3.2, p1: 3.2000001, x0: 0, x1: 1}, 4, 100);
  advance(d, {skip: 2000, count: 400});
  for (let i = 0; i < 4; i++) {
    let used = 0, total = 0; for (let j = 0; j < 100; j++) { const c = d.counts[j * 4 + i]; if (c) used++; total += c; }
    assert.equal(used, 2); assert.equal(total, 400); assert.equal(d.hits[i], 400);
  }
  // the cycle of 2 at 3.2: 0.5130 and 0.7995; row 0 is the top
  const rows = []; for (let j = 0; j < 100; j++) if (d.counts[j * 4]) rows.push(j);
  assert.deepEqual(rows, [Math.floor((1 - .79946) * 100), Math.floor((1 - .51304) * 100)]);
  const s = shades(d); assert.ok(s.every(v => v >= 0 && v <= 1)); assert.ok(Math.max(...s) > .99);
  // a view that misses the orbit counts nothing
  const empty = advance(diagram(logistic, {p0: 2.9, p1: 3, x0: 0, x1: .5}, 8, 20), {skip: 500, count: 100});
  assert.equal(empty.hits.reduce((a, b) => a + b, 0), 0);
  clearCounts(d); assert.equal(d.counts.reduce((a, b) => a + b, 0), 0); assert.equal(d.passes, 1);
  // the same inputs give the same diagram
  const one = advance(diagram(sine, wholeView(sine), 50, 40), {skip: 100, count: 300}), two = advance(diagram(sine, wholeView(sine), 50, 40), {skip: 100, count: 300});
  assert.deepEqual(one.counts, two.counts);
});
