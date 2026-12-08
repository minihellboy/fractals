import test from 'node:test';
import assert from 'node:assert/strict';
import {P_C, NU, SIZES, P_RANGE, TRIALS, WARM, createSpanRun, microcanonical, binomialWeights, canonical, curveOf, warmCurve, warmShape, interpolate,
  rescale, overlap, mismatch, bestFit, valuesAt, spansMask, exactMicrocanonical} from '../memory-lab/scaling/engine-collapse.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);

test('the constants: p_c from Newman and Ziff (2000), ν = 4/3', () => {
  assert.equal(P_C, 0.59274621); near(P_C, 0.5927460, 5e-7, 'Ziff (1992) gives 0.5927460 ± 0.0000005');
  assert.equal(1 / NU, 0.75); assert.deepEqual(SIZES, [8, 16, 32, 64]); assert.equal(TRIALS, 10000);
});

test('spanning on small grids, by hand', () => {
  // 2 × 2: sites 0 1 / 2 3. A column of two occupied sites spans; the two diagonals do not.
  assert.equal(spansMask(2, 0b0101), true); assert.equal(spansMask(2, 0b1010), true);
  assert.equal(spansMask(2, 0b1001), false); assert.equal(spansMask(2, 0b0110), false); assert.equal(spansMask(2, 0b0011), false);
  // 3 × 3: a path that turns
  assert.equal(spansMask(3, 1 << 0 | 1 << 3 | 1 << 4 | 1 << 7), true);
  assert.equal(spansMask(3, 1 << 0 | 1 << 4 | 1 << 8), false);
  assert.equal(spansMask(1, 1), true); assert.equal(spansMask(1, 0), false);
});

test('the exact microcanonical shares for L = 2 are 0, 0, 1/3, 1, 1', () => {
  assert.deepEqual([...exactMicrocanonical(2)], [0, 0, 1 / 3, 1, 1]);
});

test('the binomial convolution of the exact shares gives R_2(p) = 1 − (1 − p²)²', () => {
  const R = exactMicrocanonical(2);
  for (const p of grid(0, 1, 40)) near(canonical(R, p), 1 - (1 - p * p) ** 2, 1e-14, `p = ${p}`);
});

// ln n! is a running sum of logarithms; for N = 4096 its rounding error is about 10^-11, which bounds the tolerance.
test('the binomial weights sum to 1 and have mean Np', () => {
  for (const N of [4, 64, 4096]) for (const p of [.1, .4, .5927, .9]) {
    const w = binomialWeights(N, p);
    near(w.reduce((s, x) => s + x, 0), 1, 1e-10, `sum for N = ${N}, p = ${p}`);
    near(w.reduce((s, x, n) => s + n * x, 0), N * p, 1e-9 * N, `mean for N = ${N}, p = ${p}`);
  }
  // the truncated sum in canonical() agrees with the full sum
  const R = Float64Array.from({length: 4097}, (_, n) => (n / 4096) ** 3);
  for (const p of [.45, .59, .7]) near(canonical(R, p), binomialWeights(4096, p).reduce((s, x, n) => s + x * R[n], 0), 1e-14, `p = ${p}`);
});

test('exact R_L(p) for L = 3 and 4 against the brute force over all sets of sites', () => {
  for (const L of [3, 4]) {
    const N = L * L, R = exactMicrocanonical(L);
    for (const p of [.3, .5, .6, .8]) {
      let direct = 0;
      for (let mask = 0; mask < 2 ** N; mask++) {
        let n = 0; for (let m = mask; m; m &= m - 1) n++;
        if (spansMask(L, mask)) direct += p ** n * (1 - p) ** (N - n);
      }
      near(canonical(R, p), direct, 1e-12, `L = ${L}, p = ${p}`);
    }
  }
});

test('the Monte Carlo thresholds agree with the exact shares for L = 2, 3, 4 (a statistical test with a wide margin)', () => {
  for (const L of [2, 3, 4]) {
    const T = 40000, run = createSpanRun(L, 11).step(T), R = microcanonical(run), exact = exactMicrocanonical(L);
    assert.equal(run.trials, T); assert.equal(run.counts.reduce((s, x) => s + x, 0), T);
    for (let n = 0; n <= L * L; n++) {
      const sd = Math.sqrt(exact[n] * (1 - exact[n]) / T);
      near(R[n], exact[n], 5 * sd + 1e-12, `L = ${L}, n = ${n}`);
    }
    assert.equal(R[L - 1], 0, 'fewer than L sites never span'); assert.equal(R[L * L], 1, 'the full grid spans');
  }
});

test('a run is deterministic for a seed, and another seed gives other samples', () => {
  const a = createSpanRun(8, 5).step(300), b = createSpanRun(8, 5).step(100).step(200), c = createSpanRun(8, 6).step(300);
  assert.deepEqual([...a.counts], [...b.counts]); assert.notDeepEqual([...a.counts], [...c.counts]);
  // the threshold is at least L sites (one column) and at most L² sites
  assert.ok(a.counts.slice(0, 8).every(x => x === 0));
});

test('interpolation on the grid of p agrees with the grid points and is linear between them', () => {
  const ys = Float64Array.from({length: 401}, (_, k) => k * k);
  near(interpolate(ys, P_RANGE[0] + 0.010), 100, 1e-9); near(interpolate(ys, P_RANGE[0] + 0.0105), (100 + 121) / 2, 1e-9);
});

test('the warm-up family collapses exactly at p_c = 0.6 and 1/ν = 0.5', () => {
  const curves = SIZES.map(warmCurve);
  near(mismatch(curves, WARM.centre, WARM.exponent), 0, 1e-15);
  assert.ok(mismatch(curves, .6, 0) > .02 && mismatch(curves, .6, .75) > .01 && mismatch(curves, .61, .5) > .01);
  const best = bestFit(curves); near(best.c, .6, 1e-6); near(best.a, .5, 1e-4); near(best.mismatch, 0, 1e-12);
  for (const v of valuesAt(curves, .6)) assert.equal(v, warmShape(0)); assert.equal(warmShape(0), .5);
});

test('the rescaled axis and its overlap: the smallest size limits it', () => {
  near(rescale(.7, 16, .6, .5), .4, 1e-15);
  const curves = SIZES.map(warmCurve), [lo, hi] = overlap(curves, .6, .5);
  near(lo, (P_RANGE[0] - .6) * Math.sqrt(8), 1e-15); near(hi, (P_RANGE[1] - .6) * Math.sqrt(8), 1e-15);
  // at a = 0 the axis is just p − c
  const [lo0, hi0] = overlap(curves, .6, 0); near(lo0, P_RANGE[0] - .6, 1e-15); near(hi0, P_RANGE[1] - .6, 1e-15);
});

test('one sample per size of the figure: the simulated curves collapse near the known values (a numerical test, not a proof)', () => {
  const curves = SIZES.map(L => curveOf(createSpanRun(L, 2026 + L).step(TRIALS)));
  for (const k of curves) for (let i = 1; i < k.ys.length; i++) assert.ok(k.ys[i] >= k.ys[i - 1] - 1e-12, `R_${k.L} increases with p`);
  // the curves get steeper with L
  const slope = k => (k.at(P_C + .01) - k.at(P_C - .01)) / .02;
  for (let i = 1; i < 4; i++) assert.ok(slope(curves[i]) > slope(curves[i - 1]));
  // the steepness grows like L^(1/ν): from L = 8 to L = 64, by about 8^(3/4) ≈ 4.76
  near(Math.log(slope(curves[3]) / slope(curves[0])) / Math.log(8), .75, .08, 'exponent from the slopes');
  // at p_c every curve is close to 1/2 (Ziff 1992: R_L(p_c) → 1/2)
  const at = valuesAt(curves, P_C); for (const v of at) near(v, .5, .045); near(at[3], .5, .02);
  const best = bestFit(curves), known = mismatch(curves, P_C, .75), plain = mismatch(curves, .6, 0);
  near(best.c, P_C, .004, 'best centre'); near(best.a, .75, .06, 'best exponent');
  assert.ok(best.mismatch <= known && known < .015 && plain > .05, `${best.mismatch} ≤ ${known}, ${plain}`);
  // without L = 8 the best values move closer to the known values
  const without = bestFit(curves.slice(1));
  assert.ok(Math.abs(without.c - P_C) < Math.abs(best.c - P_C) && Math.abs(without.a - .75) < Math.abs(best.a - .75));
});

// ---- The single grids of the pictures ----
import {cellValues, openingOrder, openCount, clustersAfter, firstSpan, shuffledOrder} from '../memory-lab/scaling/engine-collapse.mjs';
const maskOf = (order, n) => { let m = 0; for (let k = 0; k < n; k++) m |= 1 << order[k]; return m; };

test('the cells open in the order of their numbers: the open set at p is the first openCount(p) cells of the order', () => {
  const v = cellValues(6, 3), order = openingOrder(v);
  for (let k = 1; k < order.length; k++) assert.ok(v[order[k]] >= v[order[k - 1]]);
  for (const p of [.2, .5, .59, .9]) {
    const n = openCount(v, p), {kind} = clustersAfter(6, order, n);
    for (let i = 0; i < 36; i++) assert.equal(kind[i] > 0, v[i] < p, `cell ${i} at p = ${p}`);
  }
  assert.deepEqual([...cellValues(6, 3)], [...v], 'a seed gives the same grid');
});

test('clustersAfter and firstSpan agree with the brute-force test of spanning on 4 × 4 grids', () => {
  for (let seed = 1; seed <= 60; seed++) {
    const order = shuffledOrder(4, seed), star = firstSpan(4, order);
    assert.deepEqual([...order].sort((a, b) => a - b), Array.from({length: 16}, (_, i) => i), 'a permutation');
    for (let n = 0; n <= 16; n++) {
      const c = clustersAfter(4, order, n), exact = spansMask(4, maskOf(order, n));
      assert.equal(c.spans, exact, `seed ${seed}, n = ${n}`);
      assert.equal(c.spans, n >= star, 'a grid spans from its threshold on');
    }
  }
});

test('the kinds of cells: the spanning cluster, or else the largest cluster', () => {
  // 3 × 3, cells 0 1 2 / 3 4 5 / 6 7 8. Open 0, 3, 6 (a column) and 2: the column spans, cell 2 is open only.
  const c = clustersAfter(3, Int32Array.from([0, 3, 6, 2, 1, 4, 5, 7, 8]), 4);
  assert.deepEqual([...c.kind], [3, 0, 1, 3, 0, 0, 3, 0, 0]); assert.equal(c.spans, true); assert.equal(c.largest, 3);
  // open 0, 3 and 2: no span; the pair 0, 3 is the largest cluster
  const d = clustersAfter(3, Int32Array.from([0, 3, 2, 1, 4, 5, 6, 7, 8]), 3);
  assert.deepEqual([...d.kind], [2, 0, 1, 2, 0, 0, 0, 0, 0]); assert.equal(d.spans, false);
});

test('the thresholds of shuffled orders give the same R_n as the simulation (a statistical test on L = 3)', () => {
  const exact = exactMicrocanonical(3), T = 20000, counts = new Float64Array(10);
  for (let s = 0; s < T; s++) counts[firstSpan(3, shuffledOrder(3, 100 + s))]++;
  let sum = 0;
  for (let n = 0; n <= 9; n++) { sum += counts[n]; near(sum / T, exact[n], 5 * Math.sqrt(exact[n] * (1 - exact[n]) / T) + 1e-12, `n = ${n}`); }
});
