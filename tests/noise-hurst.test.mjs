// Unit tests of the chapter "Zoom into a random path": the covariance of fractional Gaussian noise, the circulant
// generator, the correlation of neighbouring steps, the zoom, and the estimate of H on fixed seeds.
import test from 'node:test';
import assert from 'node:assert/strict';
import {stepCovariance, adjacentCorrelation, pathCovariance, circulantEigenvalues, fractionalNoise, fractionalPath, sampleCovariance,
  measuredAdjacent, meanSquare, estimateHurst, LAGS, zoomWindow, stepRatio, expectedRatio, ZOOM, pathDimension, surfaceDimension,
  rowHurst, fieldHurst, surface} from '../memory-lab/noise/engine-hurst.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const HS = [.1, .25, .3, .5, .7, .75, .8, .9];

test('γ(0) = 1, γ(k) = 0 for k ≠ 0 at H = 1/2, and γ is the covariance of the steps of the path', () => {
  for (const H of HS) {
    near(stepCovariance(0, H), 1, 1e-15);
    for (const k of [1, 2, 5, 40]) {
      // X_j X_{j+k} with X_j = B(j + 1) − B(j), from the covariance of the path
      const c = pathCovariance(k + 1, 1, H) - pathCovariance(k + 1, 0, H) - pathCovariance(k, 1, H) + pathCovariance(k, 0, H);
      near(stepCovariance(k, H), c, 1e-12, `H = ${H}, k = ${k}`);
      near(stepCovariance(-k, H), stepCovariance(k, H), 1e-15);
      assert.equal(Math.sign(stepCovariance(k, H)), H < .5 ? -1 : H > .5 ? 1 : 0, `the sign at H = ${H}`);
    }
  }
  for (const k of [1, 2, 3, 100]) near(stepCovariance(k, .5), 0, 1e-15);
});

test('ρ₁ = 2^(2H − 1) − 1 is γ(1), with the values quoted in the text', () => {
  for (const H of HS) near(adjacentCorrelation(H), stepCovariance(1, H), 1e-15);
  assert.equal(adjacentCorrelation(.25).toFixed(2), '-0.29');
  assert.equal(adjacentCorrelation(.5), 0);
  assert.equal(adjacentCorrelation(.75).toFixed(2), '0.41');
  near(adjacentCorrelation(.75), Math.SQRT2 - 1, 1e-15);
});

test('the path is self-similar: E B(as)B(at) = a^2H · E B(s)B(t), and the rule E (B(t + d) − B(t))² = d^2H holds', () => {
  for (const H of HS) for (const [s, t] of [[.3, .8], [1, 2], [5, 5.5]]) for (const a of [4, 16, 64]) {
    near(pathCovariance(a * s, a * t, H), a ** (2 * H) * pathCovariance(s, t, H), 1e-9 * a ** (2 * H));
    near(pathCovariance(t, t, H) + pathCovariance(s, s, H) - 2 * pathCovariance(s, t, H), Math.abs(t - s) ** (2 * H), 1e-12);
  }
});

test('the circulant matrix has real eigenvalues ≥ 0, and they are flat (white noise) at H = 1/2', () => {
  for (const H of HS) for (const n of [16, 256, 4096, 16384]) {
    const l = circulantEigenvalues(n, H);
    assert.ok(Math.min(...l) > 0, `H = ${H}, n = ${n}: ${Math.min(...l)}`);
    // the sum of the eigenvalues is the trace, 2n · γ(0)
    near(l.reduce((a, b) => a + b, 0), 2 * n, 1e-6 * n);
  }
  for (const v of circulantEigenvalues(256, .5)) near(v, 1, 1e-12);
});

test('the circulant method is exact: the covariance of the generated steps, by direct summation of the transform', () => {
  // Z_j = Σ_k √(λ_k / m) (a_k + i b_k) e^(−2πijk/m), so Cov(Re Z_j, Re Z_l) = (1/m) Σ_k λ_k cos(2πk(j − l)/m), which must be γ(j − l).
  for (const H of [.25, .5, .75]) {
    const n = 64, m = 2 * n, l = circulantEigenvalues(n, H);
    for (let d = 0; d < n; d++) {
      let c = 0; for (let k = 0; k < m; k++) c += l[k] * Math.cos(2 * Math.PI * k * d / m);
      near(c / m, stepCovariance(d, H), 1e-12, `H = ${H}, lag ${d}`);
    }
  }
});

test('the generated noise has the covariance γ: averages over 40 seeds', () => {
  for (const H of [.25, .5, .75]) {
    const n = 4096, R = 40, acc = [0, 0, 0, 0];
    for (let s = 1; s <= R; s++) { const x = fractionalNoise(n, H, s); for (let k = 0; k < 4; k++) acc[k] += sampleCovariance(x, k) / R; }
    for (let k = 0; k < 4; k++) near(acc[k], stepCovariance(k, H), .012, `H = ${H}, lag ${k}`);
  }
});

test('the generator repeats for a seed, and the path starts at 0', () => {
  assert.deepEqual(fractionalPath(256, .7, 3), fractionalPath(256, .7, 3));
  assert.notDeepEqual(fractionalPath(256, .7, 3), fractionalPath(256, .7, 4));
  assert.equal(fractionalPath(64, .3, 1)[0], 0);
  assert.equal(fractionalPath(1024, .3, 1).length, 1025);
});

test('the three paths of the trio: the measured ρ₁ is near the exact value (seed 1, 2048 steps)', () => {
  for (const H of [.25, .5, .75]) near(measuredAdjacent(fractionalPath(2048, H, 1)), adjacentCorrelation(H), .05, `H = ${H}`);
  // the generator figure: γ̂(1) of 4096 steps
  for (const H of [.25, .5, .75]) near(sampleCovariance(fractionalNoise(4096, H, 1), 1), adjacentCorrelation(H), .04, `H = ${H}`);
});

test('the estimate of H: the numbers quoted in the text, and within tolerance on fixed seeds', () => {
  const p = fractionalPath(4096, .7, 1), e = estimateHurst(p);
  assert.equal(e.H.toFixed(3), '0.677');
  near(e.slope, 2 * e.H, 1e-15);
  assert.deepEqual(LAGS, [1, 2, 4, 8, 16, 32, 64, 128, 256]);
  const ten = Array.from({length: 10}, (_, i) => estimateHurst(fractionalPath(4096, .7, i + 1)).H);
  assert.ok(Math.min(...ten) >= .66 && Math.max(...ten) <= .75, `seeds 1 … 10: ${ten.map(v => v.toFixed(3))}`);
  for (const H of [.2, .5, .8]) for (let s = 1; s <= 10; s++) near(estimateHurst(fractionalPath(4096, H, s)).H, H, .07, `H = ${H}, seed ${s}`);
  // the mean over 20 seeds is close to H
  for (const H of [.3, .7]) { let m = 0; for (let s = 1; s <= 20; s++) m += estimateHurst(fractionalPath(4096, H, s)).H / 20; near(m, H, .025, `mean at H = ${H}`); }
  // a straight line of slope 2H is found exactly
  const exact = Float64Array.from({length: 600}, (_, i) => i);   // B(i) = i: V(d) = d², slope 2
  near(estimateHurst(exact).H, 1, 1e-12);
  near(meanSquare(exact, 3), 9, 1e-12);
});

test('the zoom: the window, its stretch, and the step-size ratio', () => {
  const N = 1 << 14, p = fractionalPath(N, .7, 1);
  for (const depth of [1, 2, 3]) {
    const z = zoomWindow(p, .42 * N, depth, .7);
    assert.equal(z.len, N / ZOOM ** depth); assert.equal(z.time, ZOOM ** depth);
    near(z.height, ZOOM ** (depth * .7), 1e-12);
    assert.equal(z.window[0], 0);
    near(z.window[5], (p[z.start + 5] - p[z.start]) * z.height, 1e-12);
  }
  near(expectedRatio(2, .5, .75), .5, 1e-15); near(expectedRatio(2, .5, .25), 2, 1e-15); near(expectedRatio(3, .6, .6), 1, 1e-15);
  // averaged over seeds, the ratio is near its expected value for the right and the wrong rule
  for (const H of [.25, .75]) for (const depth of [1, 2, 3]) for (const rule of [H, .5]) {
    let m = 0; const R = 12;
    for (let s = 1; s <= R; s++) { const q = fractionalPath(N, H, s); m += stepRatio(q, zoomWindow(q, .42 * N, depth, rule).window) / R; }
    near(m, expectedRatio(depth, rule, H), .1 * expectedRatio(depth, rule, H), `H = ${H}, depth ${depth}, exponent ${rule}`);
  }
  // the first view of the figure: H = 0.7, depth 1, seed 1
  near(stepRatio(p, zoomWindow(p, .42 * N, 1, .7).window), 1, .15, 'first view');
});

test('dimensions, and the surface of the last figure: Ĥ near H', () => {
  near(pathDimension(.7), 1.3, 1e-15); near(surfaceDimension(.7), 2.3, 1e-15);
  for (const H of [.3, .5, .7, .8]) {
    const {heights, size} = surface(H, 5);
    assert.equal(size, 129);
    near(fieldHurst(heights, size), H, .1, `whole map at H = ${H}`);
    near(rowHurst(heights, size, 64), H, .15, `one row at H = ${H}`);
  }
});
