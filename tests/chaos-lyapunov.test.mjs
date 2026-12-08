import test from 'node:test';
import assert from 'node:assert/strict';
import {logistic, slope, SUPERSTABLE_2, DOUBLING_2, settle, lyapunov, pair, firstAbove, predictedStep, stepsPerDigit, findCycle, multiplier, cycleExponent, twoCycle, twoCycleMultiplier, exactExponent, h, hInverse, tent, hSlope, arcsineCDF, arcsineDensity, grid, curveMaker} from '../memory-lab/chaos/engine-lyapunov.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);

test('the change of variable x = sin²(πθ/2) turns 4x(1 − x) into the tent map', () => {
  for (let k = 0; k <= 1000; k++) {
    const theta = k / 1000;
    near(logistic(4, h(theta)), h(tent(theta)), 1e-14, `θ = ${theta}`);
    near(hInverse(h(theta)), theta, 1e-7, `h⁻¹(h(θ)), θ = ${theta}`);
    // the derivative of the equation: f′(h(θ))·h′(θ) = h′(T(θ))·T′(θ), with |T′| = 2
    if (k % 500) near(Math.abs(slope(4, h(theta)) * hSlope(theta)), 2 * hSlope(tent(theta)), 1e-12, `chain rule, θ = ${theta}`);
  }
  // the identities used in the text: sin(πθ) ≥ 2θ for θ ≤ ½, and 1 − 2x = cos(πθ)
  for (let k = 0; k <= 500; k++) { const theta = k / 1000; assert.ok(Math.sin(Math.PI * theta) >= 2 * theta - 1e-15); near(1 - 2 * h(theta), Math.cos(Math.PI * theta), 1e-15); }
});

test('the product of the slopes along an orbit at r = 4 is 2ⁿ·h′(θₙ)/h′(θ₀)', () => {
  for (const theta0 of [.1234, .377, .61, .9]) {
    let theta = theta0, x = h(theta0), product = 1;
    for (let n = 1; n <= 20; n++) {
      product *= slope(4, x); x = logistic(4, x); theta = tent(theta);
      near(Math.abs(product) / (2 ** n * hSlope(theta) / hSlope(theta0)), 1, 1e-6, `θ₀ = ${theta0}, n = ${n}`);
    }
  }
});

test('λ = ln 2 at r = 4: measured on orbits, and as the mean of ln|f′| over the arcsine density', () => {
  for (const x0 of [.1, .3, .7, .123456]) near(lyapunov(4, {x0, n: 200000}), Math.LN2, .01, `start ${x0}`);
  // the integral of ln|4 cos(πθ)| over [0, 1], by the midpoint rule: ln 4 − ln 2
  const N = 2e6; let sum = 0; for (let k = 0; k < N; k++) sum += Math.log(Math.abs(4 * Math.cos(Math.PI * (k + .5) / N)));
  near(sum / N, Math.LN2, 1e-5, 'integral');
  // the orbit is spread like the arcsine law (2/π)·arcsin √x
  const n = 200000, values = []; let x = settle(4, {x0: .3}); for (let k = 0; k < n; k++) { values.push(x); x = logistic(4, x); }
  values.sort((a, b) => a - b);
  for (const q of [.05, .2, .5, .8, .95]) near(values.filter(v => v <= q).length / n, arcsineCDF(q), .01, `fraction below ${q}`);
  // the density is the derivative of the distribution function
  for (const q of [.1, .3, .5, .7]) near((arcsineCDF(q + 1e-6) - arcsineCDF(q - 1e-6)) / 2e-6, arcsineDensity(q), 1e-5);
  // the fixed point 0 is an exception: there λ = ln 4
  near(Math.log(Math.abs(slope(4, 0))), Math.log(4), 0);
});

test('the formulas for λ agree with the measured exponent', () => {
  for (const r of [.5, .9, 1.5, 2.5, 2.8, 2.9, 2.95, 3.1, 3.2, 3.3, 3.4, 3.44]) {
    const exact = exactExponent(r); assert.ok(exact, `formula at r = ${r}`);
    near(lyapunov(r, {skip: 5000}), exact.value, 2e-4, `r = ${r}`);
  }
  near(exactExponent(2.9).value, Math.log(.9), 1e-15); near(exactExponent(3.2).value, Math.log(.4), 1e-14);
  assert.equal(exactExponent(4).value, Math.LN2); assert.equal(exactExponent(3.7), null);
  // λ = 0 where the cycle doubles, and −∞ where ½ lies on the cycle
  for (const r of [1, 3, DOUBLING_2]) assert.equal(exactExponent(r).value, 0);
  for (const r of [2, SUPERSTABLE_2]) assert.equal(exactExponent(r).value, -Infinity);
  // near r = 3 the orbit comes to the fixed point slowly; the measured value is a little below 0
  const atThree = lyapunov(3); assert.ok(atThree < 0 && atThree > -.01, `r = 3: ${atThree}`);
});

test('the cycle of period 2, its multiplier, and the parameters 1 + √5 and 1 + √6', () => {
  for (const r of [3.1, 3.3, SUPERSTABLE_2, 3.4, DOUBLING_2]) {
    const [p, q] = twoCycle(r);
    near(logistic(r, p), q, 1e-14); near(logistic(r, q), p, 1e-14);
    near(multiplier(r, [p, q]), twoCycleMultiplier(r), 1e-12, `multiplier at ${r}`);
  }
  near(twoCycleMultiplier(3), 1, 1e-15); near(twoCycleMultiplier(SUPERSTABLE_2), 0, 1e-14); near(twoCycleMultiplier(DOUBLING_2), -1, 1e-14);
  // at r = 1 + √5 the point ½ is on the cycle: r²(4 − r) = 8, and (r − 2)(r² − 2r − 4) = r³ − 4r² + 8
  const r = SUPERSTABLE_2;
  near(logistic(r, logistic(r, .5)), .5, 1e-15); near(r * r * (4 - r), 8, 1e-13);
  for (const s of [0, 1, 2.5, 3, 4]) near((s - 2) * (s * s - 2 * s - 4), s ** 3 - 4 * s * s + 8, 1e-12);
  // the measured value there is a large negative number, not −∞, because rounding keeps the orbit off ½
  assert.ok(lyapunov(r) < -10);
});

test('the cycles that the figure finds, and λ on them', () => {
  const periods = {2.9: 1, 3.2: 2, 3.5: 4, 3.55: 8, 3.83: 3, 3.74: 5};
  for (const [r, p] of Object.entries(periods)) {
    const cycle = findCycle(Number(r)); assert.ok(cycle, `a cycle at r = ${r}`); assert.equal(cycle.period, p, `period at r = ${r}`);
    const lambda = cycleExponent(Number(r), cycle.points);
    assert.ok(lambda < 0, `λ < 0 on the cycle at r = ${r}`);
    near(lyapunov(Number(r)), lambda, 1e-3, `measured and cycle at r = ${r}`);
    // the points are a cycle of the map
    let x = cycle.points[0]; for (let k = 0; k < p; k++) x = logistic(Number(r), x); near(x, cycle.points[0], 1e-9);
  }
  for (const r of [3.7, 3.9, 4]) { assert.equal(findCycle(r), null, `no cycle at r = ${r}`); assert.ok(lyapunov(r) > .3, `λ > 0 at ${r}`); }
});

test('two orbits that start 10⁻¹⁰ apart at r = 4 separate as e^{λn}', () => {
  const x0 = settle(4), {a, b, d} = pair(4, x0, 1e-10, 100);
  assert.equal(a[0], x0); near(d[0], 1e-10, 1e-16);
  for (let k = 1; k <= 100; k++) { assert.equal(a[k], logistic(4, a[k - 1])); assert.equal(b[k], logistic(4, b[k - 1])); }
  const seen = firstAbove(d, .1), line = predictedStep(Math.LN2, 1e-10, .1);
  near(line, Math.log(1e9) / Math.LN2, 1e-12);
  assert.ok(Math.abs(seen - line) < 10, `the distance passes 0.1 at step ${seen}; the line says ${line}`);
  // one decimal digit every ln 10 / ln 2 = 3.32 steps
  near(stepsPerDigit(Math.LN2), 3.3219, 1e-4); assert.equal(stepsPerDigit(-1), Infinity); assert.equal(predictedStep(-.5, 1e-10, .1), Infinity);
  // in a window of a cycle the distance shrinks
  const shrink = pair(3.5, settle(3.5), 1e-6, 100).d; assert.ok(shrink[100] < 1e-12);
});

test('the curve made in slices equals single measurements, and the strip holds the long-run values', () => {
  let t = 0; const maker = curveMaker(2.8, 4, 61, {rows: 50, now: () => t++});
  let steps = 0; while (maker.advance(3) < 1) steps++;
  assert.ok(steps > 3, 'the curve takes several slices');
  assert.deepEqual([...maker.rs], [...grid(2.8, 4, 61)]); near(maker.rs[60], 4, 1e-15);
  for (let i = 0; i < 61; i += 6) {
    const r = maker.rs[i], expected = lyapunov(r, {skip: 500, n: 1500});
    near(maker.lambda[i], expected, 1e-12, `column ${i}`);
    let total = 0; for (let row = 0; row < 50; row++) total += maker.strip[row * 61 + i];
    assert.equal(total, 300);
  }
  // at r = 2.8 every long-run value is the fixed point 1 − 1/r, in one row
  const row = Math.floor((1 - (1 - 1 / 2.8)) * 50); assert.equal(maker.strip[row * 61], 300);
});

test('the running mean of ln|f′| is the measured exponent, and does not depend on the start', async () => {
  const {runningMean} = await import('../memory-lab/chaos/engine-lyapunov.mjs');
  const {xs, terms, mean} = runningMean(3.7, .3, 50);
  near(xs[1], logistic(3.7, .3), 0); near(terms[0], Math.log(Math.abs(slope(3.7, .3))), 0);
  near(mean[49], terms.reduce((s, v) => s + v, 0) / 50, 1e-14);
  for (const x0 of [.1, .3, .77]) near(runningMean(3.7, x0, 200000).mean[199999], lyapunov(3.7, {n: 200000}), .01, `start ${x0}`);
  near(runningMean(4, .3, 200000).mean[199999], Math.LN2, .01);
  assert.ok(runningMean(3.5, .3, 5000).mean[4999] < -.8);
});

test('at r = 4 one pass drops one binary digit of θ, and the digits give x', async () => {
  const {toBits, tentBits, knownBits, commonBits, bitsInterval, sureDigits, bitsToX} = await import('../memory-lab/chaos/engine-lyapunov.mjs');
  // the digits of θ = h⁻¹(0.3); a pass on the digits is the tent map, and h of the result is one pass of 4x(1 − x)
  let a = toBits(hInverse(.3), 52), b = toBits(hInverse(.3 + 1e-10), 52), x = .3;
  assert.equal(knownBits(a), 52); assert.equal(commonBits(a, b), 32, 'the two starts share 32 digits');
  for (let n = 1; n <= 20; n++) {
    // the tent map sends the open interval of θ onto the next one (turned round when the first digit is 1)
    const [lo, hi] = bitsInterval(a), next = tentBits(a), [lo2, hi2] = bitsInterval(next), ends = [tent(lo), tent(hi)].sort((u, v) => u - v);
    near(ends[0], lo2, 1e-15); near(ends[1], hi2, 1e-15);
    a = next; b = tentBits(b); x = logistic(4, x);
    assert.equal(knownBits(a), 52 - n, 'one digit is lost in each pass');
    assert.equal(commonBits(a, b), Math.max(0, 32 - n), 'the shared digits move to the front');
    const [l, hh] = bitsInterval(a); assert.ok(h(l) <= x + 1e-9 && x - 1e-9 <= h(hh), `pass ${n}: x is in the interval`);
  }
  // after 32 passes the first digits differ; after 52 nothing is known
  for (let n = 21; n <= 52; n++) { a = tentBits(a); b = tentBits(b); }
  assert.equal(knownBits(a), 0); assert.equal(bitsToX(a), '');
  // the sure decimals
  assert.equal(sureDigits(.312345, .312399), '0.312'); assert.equal(sureDigits(.2999999999999998, .3000000000000002), '0.300000000000000'); assert.equal(sureDigits(.2, .45), '0'); assert.equal(sureDigits(.2, .9), '');
  assert.match(bitsToX(toBits(hInverse(.3), 52)), /^0\.3000000000000/);
  assert.match(bitsToX(toBits(hInverse(.3 + 1e-10), 52)), /^0\.3000000001000/);
});
