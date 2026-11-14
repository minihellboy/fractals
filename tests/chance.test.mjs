import test from 'node:test';
import assert from 'node:assert/strict';
import {brownianPath, enlarge, rangeOf, graphBoxCounts, levelBoxCounts, scalingDimension, walkTrace, pathTrace, outsideOf, frontierOf, countCells, wilson, branch, meanBranchLength, drivingMotion, loewnerTrace, loewnerTraceAt, refineTimes, sleTrace, sleDimension, slePhase, swallowTime, HEX, hexCentre, hexField, hexColour, explorationPath, meanExplorationLength, backboneEquation, backboneExponent, fractalPercolation, survivorCounts, percolationDimension, extinctionProbability, measuredDimension, crosses, slope, boxCounts, boxDimension} from '../memory-lab/chance/engine.mjs';
const near = (x, y, tol) => assert.ok(Math.abs(x - y) < tol, `${x} is not within ${tol} of ${y}`);
const between = (x, low, high) => assert.ok(x > low && x < high, `${x} is not between ${low} and ${high}`);

// ---------- Brownian motion ----------
test('a Brownian path changes by a Gaussian amount whose variance is the time elapsed', () => {
  const n = 4096, lags = [16, 64, 256], sums = lags.map(() => 0), counts = lags.map(() => 0);
  for (let seed = 1; seed <= 40; seed++) {
    const p = brownianPath(n, seed);
    lags.forEach((lag, j) => { for (let i = 0; i + lag <= n; i += lag) { sums[j] += (p[i + lag] - p[i]) ** 2; counts[j]++; } });
  }
  const variances = sums.map((s, j) => s / counts[j]);
  lags.forEach((lag, j) => near(variances[j], lag / n, .12 * lag / n));
  near(slope(lags.map(Math.log), variances.map(Math.log)), 1, .06);
});
test('enlarging time by c and height by √c gives a path with the statistics of the whole; equal factors do not', () => {
  // The expected range of a Brownian motion over one unit of time is 2·√(2/π).
  const n = 2 ** 14, width = 1 / 16; let whole = 0, scaled = 0, equal = 0, pieces = 0;
  for (let seed = 1; seed <= 60; seed++) {
    const p = brownianPath(n, seed); whole += rangeOf(p).size;
    for (let k = 0; k < 16; k++) { scaled += rangeOf(enlarge(p, k * width, width)).size; equal += rangeOf(enlarge(p, k * width, width, true)).size; pieces++; }
  }
  const expected = 2 * Math.sqrt(2 / Math.PI);
  near(whole / 60, expected, .2); near(scaled / pieces, expected, .08); near(equal / pieces, 4 * expected, .32);
  const piece = enlarge(brownianPath(1024, 3), .25, .25); assert.equal(piece.length, 257); assert.equal(piece[0], 0);
});
test('box counts of a graph: a level line has dimension 1, a Brownian graph about 3/2', () => {
  const flat = new Float64Array(1025).fill(.3);
  assert.deepEqual(graphBoxCounts(flat, [2, 5]).map(c => c.count), [4, 32]); near(scalingDimension(graphBoxCounts(flat, [2, 3, 4, 5])), 1, 1e-12);
  for (const seed of [1, 2, 3]) between(scalingDimension(graphBoxCounts(brownianPath(2 ** 16, seed), [4, 5, 6, 7, 8, 9, 10, 11])), 1.4, 1.52);
});
test('the times at which a Brownian path is at one height form a set of dimension about 1/2', () => {
  const levels = [5, 6, 7, 8, 9, 10, 11];
  let total = 0;
  for (const seed of [1, 2, 3, 4]) {
    const p = brownianPath(2 ** 16, seed), r = rangeOf(p), sums = levels.map(k => ({size: 2 ** -k, count: 0}));
    for (let j = 0; j <= 32; j++) levelBoxCounts(p, r.low + r.size * (.15 + .7 * j / 32), levels).forEach((c, i) => { sums[i].count += c.count; });
    const d = scalingDimension(sums); between(d, .38, .58); total += d;
  }
  near(total / 4, .5, .07);
  // a straight ramp crosses each level once
  const ramp = Float64Array.from({length: 1025}, (_, i) => i / 1024);
  assert.deepEqual(levelBoxCounts(ramp, .3, [3, 6]).map(c => c.count), [1, 1]);
});

// ---------- The outer boundary of a walk ----------
const unit = {R: [1, 0], L: [-1, 0], U: [0, 1], D: [0, -1]}, moves = word => [...word].map(c => unit[c]);
test('the frontier of a square loop is the loop: a spur inside is hidden, a spur outside is not', () => {
  const loop = 'RRRUUULLLDDD', inside = pathTrace(moves(loop + 'RUU')), outside = pathTrace(moves(loop + 'RRRRR'));
  for (const [t, cells, edge] of [[inside, 28, 24], [outside, 28, 28]]) {
    const out = outsideOf(t.grid, t.side), f = frontierOf(t.grid, out, t.side);
    assert.equal(countCells(t.grid), cells); assert.equal(countCells(f), edge);
    for (let i = 0; i < f.length; i++) assert.ok(!f[i] || t.grid[i], 'the frontier is part of the trace');
  }
  // the four faces inside the loop are not outside
  const out = outsideOf(inside.grid, inside.side), c = inside.side / 2;
  assert.equal(out[(c + 3) * inside.side + c + 3], 0); assert.equal(out[(c - 1) * inside.side + c - 1], 1);
});
test('a walk leaves the disc of radius R after about R² steps, and its frontier is one connected curve', () => {
  let total = 0; const R = 20, N = 300;
  for (let seed = 1; seed <= N; seed++) { const w = walkTrace(R, seed); total += w.steps; assert.ok(Math.hypot(...w.end) >= R && Math.hypot(...w.end) < R + 1); }
  between(total / N, R * R * .88, (R + 1) ** 2 * 1.12);
  for (const seed of [1, 2, 3]) {
    const w = walkTrace(60, seed), f = frontierOf(w.grid, outsideOf(w.grid, w.side), w.side), seen = new Uint8Array(f.length), start = f.indexOf(1), stack = [start];
    let reached = 0; seen[start] = 1;
    while (stack.length) { const i = stack.pop(); reached++; for (const d of [1, -1, w.side, -w.side, w.side + 1, w.side - 1, -w.side + 1, -w.side - 1]) if (f[i + d] && !seen[i + d]) { seen[i + d] = 1; stack.push(i + d); } }
    assert.equal(reached, countCells(f));
  }
});
test('the frontier of a random walk has box dimension near 4/3, well below that of the whole trace', () => {
  let frontier = 0, trace = 0; const seeds = [1, 2, 3, 4, 5, 6];
  for (const seed of seeds) {
    const w = walkTrace(250, seed), f = frontierOf(w.grid, outsideOf(w.grid, w.side), w.side);
    frontier += boxDimension(boxCounts(f, w.side), {from: 4, to: 64}); trace += boxDimension(boxCounts(w.grid, w.side), {from: 4, to: 64});
  }
  near(frontier / seeds.length, 4 / 3, .07); assert.ok(trace / seeds.length > frontier / seeds.length + .2);
});

// ---------- Spanning trees and loop-erased walks ----------
test('Wilson\'s algorithm returns a spanning tree, and the branch to the root is a self-avoiding lattice path', () => {
  for (const [n, seed] of [[2, 1], [7, 2], [32, 3]]) {
    const parent = wilson(n, seed), N = n * n; let edges = 0;
    for (let v = 0; v < N; v++) {
      if (parent[v] >= 0) { edges++; const d = Math.abs(parent[v] - v); assert.ok(d === n || (d === 1 && Math.floor(parent[v] / n) === Math.floor(v / n)), 'tree edges join neighbours'); }
      const path = branch(parent, v); assert.equal(path.at(-1), N - 1); assert.equal(new Set(path).size, path.length);
    }
    assert.equal(edges, N - 1);
  }
});
test('every spanning tree is equally likely: the 4 trees of the 2 × 2 grid and the 192 trees of the 3 × 3 grid', () => {
  for (const [n, trees, samples] of [[2, 4, 4000], [3, 192, 19200]]) {
    const seen = new Map();
    for (let seed = 1; seed <= samples; seed++) { const key = wilson(n, seed).join(); seen.set(key, (seen.get(key) || 0) + 1); }
    assert.equal(seen.size, trees);
    const expected = samples / trees; let chi = 0; for (const count of seen.values()) chi += (count - expected) ** 2 / expected;
    // chi-square with trees − 1 degrees of freedom: mean trees − 1, standard deviation √(2(trees − 1))
    assert.ok(chi < trees - 1 + 4 * Math.sqrt(2 * (trees - 1)), `chi-square ${chi} for ${trees} trees`);
  }
});
test('the loop-erased walk across a grid of side n has about n^(5/4) steps', () => {
  const sizes = [16, 32, 64, 128], means = sizes.map(n => meanBranchLength(n, n <= 32 ? 160 : n === 64 ? 100 : 60, 5));
  sizes.forEach((n, i) => assert.ok(means[i] >= 2 * (n - 1), 'no path between opposite corners is shorter than 2(n − 1)'));
  between(slope(sizes.map(Math.log), means.map(Math.log)), 1.17, 1.37);
});

// ---------- Schramm–Loewner evolution ----------
test('Loewner\'s equation: a driving point at rest grows a vertical line, γ(t) = 2i√t', () => {
  const n = 400, tr = loewnerTrace(new Float64Array(n + 1), 1);
  for (let m = 0; m <= n; m++) near(Math.hypot(tr.xs[m], tr.ys[m] - 2 * Math.sqrt(m / n)), 0, 1e-12);
});
test('Loewner\'s equation: the driving function c√t grows a straight line at the exact angle and speed', () => {
  // W(t) = 2(1 − 2α)√t / √(α(1 − α)) gives the ray at angle απ, with |γ(t)| = 2√t · (α/(1 − α))^(α − ½).
  // This is the solution of Kager, Nienhuis and Kadanoff (arXiv:math-ph/0309006) for W(t) = 2√(κt), whose angle is
  // (π/2)(1 − √(κ/(κ + 4))): put κ = (1 − 2α)²/(α(1 − α)).
  for (const alpha of [1 / 3, 1 / 4, .6]) {
    const n = 1500, c = 2 * (1 - 2 * alpha) / Math.sqrt(alpha * (1 - alpha)), tr = loewnerTrace(Float64Array.from({length: n + 1}, (_, k) => c * Math.sqrt(k / n)), 1);
    for (const m of [n / 3, n]) {
      near(Math.atan2(tr.ys[m], tr.xs[m]) / Math.PI, alpha, .002);
      near(Math.hypot(tr.xs[m], tr.ys[m]), 2 * Math.sqrt(m / n) * (alpha / (1 - alpha)) ** (alpha - .5), .004);
    }
  }
});
test('Loewner\'s equation with unequal time steps: the same straight line, whole or a part at a time', () => {
  const n = 1200, alpha = 1 / 3, c = 2 * (1 - 2 * alpha) / Math.sqrt(alpha * (1 - alpha));
  const times = Float64Array.from({length: n + 1}, (_, k) => (k / n) ** 2), driving = times.map(t => c * Math.sqrt(t)), tr = loewnerTraceAt(times, driving);
  for (const m of [n / 4, n]) { near(Math.atan2(tr.ys[m], tr.xs[m]) / Math.PI, alpha, .002); near(Math.hypot(tr.xs[m], tr.ys[m]), 2 * Math.sqrt(times[m]) * (alpha / (1 - alpha)) ** (alpha - .5), .004); }
  const xs = new Float64Array(n + 1), ys = new Float64Array(n + 1);
  for (let m = 1; m <= n; m += 100) loewnerTraceAt(times, driving, m, Math.min(n, m + 99), xs, ys);
  assert.deepEqual([...xs], [...tr.xs]); assert.deepEqual([...ys], [...tr.ys]);
});
test('time steps are added where the curve moves far in one step: less of the curve is left as long strokes', () => {
  const FINEST = 19200, kappa = 6, gap = .02;
  for (const seed of [5, 6]) {
    const motion = drivingMotion(FINEST, seed);
    const trace = index => loewnerTraceAt(Float64Array.from(index, i => i / FINEST), Float64Array.from(index, i => Math.sqrt(kappa) * motion[i]));
    // the length of the drawn curve, and the share of it in strokes longer than three gaps
    const strokes = ({xs, ys}) => { let total = 0, long = 0; for (let k = 1; k < xs.length; k++) { const d = Math.hypot(xs[k] - xs[k - 1], ys[k] - ys[k - 1]); total += d; if (d > 3 * gap) long += d; } return {total, share: long / total}; };
    const index = Array.from({length: 601}, (_, k) => 32 * k), first = trace(index), finer = refineTimes(index, first.xs, first.ys, gap, 2000);
    assert.ok(finer.length > index.length && finer.length <= 2000);
    finer.forEach((v, k) => assert.ok(Number.isInteger(v) && v <= FINEST && (k === 0 || v > finer[k - 1])));
    const kept = new Set(finer); index.forEach(v => assert.ok(kept.has(v)));
    const before = strokes(first), after = strokes(trace(finer));
    assert.ok(after.share < .7 * before.share, `${after.share} against ${before.share}`); assert.ok(after.total > before.total);
    // nothing to add when every stroke is short
    assert.equal(refineTimes(index, first.xs, first.ys, 10, 2000).length, index.length);
  }
});
test('SLE: the trace stays in the upper half-plane, and the formula for its dimension and phases', () => {
  const tr = sleTrace(6, drivingMotion(600, 4)); assert.equal(tr.xs[0], 0); assert.equal(tr.ys[0], 0);
  for (let m = 1; m <= 600; m++) assert.ok(tr.ys[m] >= 0 && Number.isFinite(tr.xs[m]));
  // with κ = 0 the same code gives the vertical line
  const still = sleTrace(0, drivingMotion(200, 4)); near(still.ys[200], 2, 1e-12); near(still.xs[200], 0, 1e-12);
  near(sleDimension(2), 5 / 4, 1e-12); near(sleDimension(8 / 3), 4 / 3, 1e-12); near(sleDimension(6), 7 / 4, 1e-12); assert.equal(sleDimension(8), 2); assert.equal(sleDimension(12), 2);
  assert.deepEqual([2, 4, 4.1, 7.9, 8, 10].map(slePhase), ['simple', 'simple', 'touching', 'touching', 'filling', 'filling']);
});
test('SLE touches the boundary only for κ > 4: the share of samples that cut off the point 1 by time 1', () => {
  // (g_t(x) − W_t)/√κ is a Bessel process of dimension 1 + 4/κ. For κ > 4 it reaches 0 at a time T with
  // x²/(2κT) Gamma-distributed with shape a = ½ − 2/κ, so P(T ≤ 1) = Q(a, x²/(2κ)). For κ ≤ 4 it never does.
  const logGamma = z => { const c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]; z -= 1; let x = c[0]; for (let i = 1; i < 9; i++) x += c[i] / (z + i); const t = z + 7.5; return .5 * Math.log(2 * Math.PI) + (z + .5) * Math.log(t) - t + Math.log(x); };
  const lowerGamma = (a, x) => { let sum = 0, term = 1 / a; for (let k = 0; k < 200; k++) { sum += term; term *= -x / (k + 1) * (a + k) / (a + k + 1); } return x ** a * sum; };
  const exact = kappa => 1 - lowerGamma(.5 - 2 / kappa, 1 / (2 * kappa)) / Math.exp(logGamma(.5 - 2 / kappa));
  near(exact(6), .296, .002);
  const share = kappa => { let hit = 0; for (let s = 0; s < 400; s++) if (swallowTime(1, kappa, drivingMotion(3000, 100 + s)) <= 1) hit++; return hit / 400; };
  assert.equal(share(2), 0); near(share(6), exact(6), .07); assert.ok(share(8) > share(6));
});

// ---------- The percolation exploration path ----------
test('hexagons: six neighbours at distance 1, and the boundary is dark on the left and light on the right', () => {
  for (const [dq, dr] of HEX) near(Math.hypot(...hexCentre(dq, dr)), 1, 1e-12);
  HEX.forEach((d, i) => { const a = HEX[(i + 1) % 6], b = HEX[(i + 5) % 6]; assert.deepEqual([a[0] + b[0], a[1] + b[1]], d); });
  const field = hexField(8, 8, 1);
  assert.equal(hexColour(field, 8, 8, 3, -1), 1); assert.equal(hexColour(field, 8, 8, 5, -1), 0); assert.equal(hexColour(field, 8, 8, -3, 4), 1); assert.equal(hexColour(field, 8, 8, 9, 4), 0);
});
test('the exploration path keeps dark on its left and light on its right, never repeats a corner, and crosses the region', () => {
  const side = 1 / Math.sqrt(3);
  for (const [width, seed] of [[8, 1], [16, 2], [32, 3]]) {
    const field = hexField(width, width, seed), path = explorationPath(field, width, width), seen = new Set();
    path.points.forEach((p, k) => {
      assert.equal(hexColour(field, width, width, ...path.left[k]), 1); assert.equal(hexColour(field, width, width, ...path.right[k]), 0);
      const key = p.map(v => v.toFixed(6)).join(); assert.ok(!seen.has(key)); seen.add(key);
      if (k) near(Math.hypot(p[0] - path.points[k - 1][0], p[1] - path.points[k - 1][1]), side, 1e-9);
    });
    assert.ok(path.points[0][1] < 0); assert.ok(path.points.at(-1)[1] > hexCentre(0, width - 1)[1]);
  }
  // all dark: the path runs along the right-hand wall; all light: along the left-hand wall
  const dark = explorationPath(new Uint8Array(64).fill(1), 8, 8), light = explorationPath(new Uint8Array(64), 8, 8);
  assert.ok(Math.max(...dark.points.map(p => p[0])) > 7.5); assert.ok(Math.min(...light.points.map(p => p[0])) < 0);
  assert.equal(dark.steps, light.steps);
});
test('the exploration path is symmetric in law about the centre line and has about n^(7/4) steps', () => {
  let total = 0, points = 0; const width = 16;
  for (let seed = 1; seed <= 300; seed++) for (const p of explorationPath(hexField(width, width, seed), width, width).points) { total += p[0]; points++; }
  near(total / points, width / 2 - .25, .5);
  const sizes = [16, 32, 64, 128], means = sizes.map(n => meanExplorationLength(n, n <= 32 ? 200 : n === 64 ? 120 : 60, 3)), local = means.slice(1).map((m, i) => Math.log2(m / means[i]));
  between(slope(sizes.map(Math.log), means.map(Math.log)), 1.6, 1.85); local.forEach(s => between(s, 1.55, 1.9));
});

test('the backbone exponent solves the equation of Nolin, Qian, Sun and Zhuang: 0.35666683671288, the only root inside (1/4, 2/3)', () => {
  const xi = backboneExponent(); near(xi, .35666683671288, 1e-13); near(backboneEquation(xi), 0, 1e-12);
  // both ends of the interval: 1/4 is itself a root (the exponent for two arms of different colours), 2/3 is not
  near(backboneEquation(1 / 4), 0, 1e-12); near(backboneEquation(2 / 3), Math.sqrt(27) / 4, 1e-12);
  // one change of sign inside the interval
  let changes = 0; for (let k = 1; k < 4000; k++) { const a = backboneEquation(.25 + (2 / 3 - .25) * k / 4000), b = backboneEquation(.25 + (2 / 3 - .25) * (k + 1) / 4000); if (a * b < 0) changes++; }
  assert.equal(changes, 1);
  // above the earlier simulation value 0.35661 ± 0.00005 by about one of its error bars
  between(xi - .35661, 0, .00011);
});

// ---------- Mandelbrot percolation ----------
test('Mandelbrot percolation: raising p only adds cells, cells lie inside their parents, p = 1 keeps everything', () => {
  for (const [M, depth] of [[2, 6], [3, 4]]) {
    const s = fractalPercolation(M, depth, 7);
    assert.deepEqual(survivorCounts(s, 1.01), Array.from({length: depth + 1}, (_, k) => M ** (2 * k)));
    let last = survivorCounts(s, .05);
    for (const p of [.2, .4, .6, .8, .95]) { const c = survivorCounts(s, p); c.forEach((v, k) => assert.ok(v >= last[k])); last = c; }
    for (let k = 1; k <= depth; k++) { const n = M ** k, t = s.levels[k], up = s.levels[k - 1]; for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) assert.ok(t[y * n + x] >= up[Math.floor(y / M) * (n / M) + Math.floor(x / M)]); }
    // the first levels do not depend on how deep the sample goes
    assert.deepEqual([...fractalPercolation(M, 2, 7).levels[2]], [...s.levels[2]]);
  }
});
test('Mandelbrot percolation is a branching process: (pM²)^k cells on average, and the exact chance of dying out', () => {
  for (const [M, p, k] of [[2, .7, 5], [3, .4, 4]]) {
    let total = 0; for (let seed = 1; seed <= 300; seed++) total += survivorCounts(fractalPercolation(M, k, seed), p)[k];
    near(total / 300, (p * M * M) ** k, .07 * (p * M * M) ** k);
  }
  // q = (1 − p + pq)^(M²), the equation in Chayes, Chayes and Durrett (1988), section 1a, written for the chance
  // of dying out: for M = 2 and p = ½ the smallest root is 0.0874
  const q = extinctionProbability(2, .5); near(q, (.5 + .5 * q) ** 4, 1e-10); near(q, .0874, .0005);
  let dead = 0; const N = 1500; for (let seed = 1; seed <= N; seed++) if (survivorCounts(fractalPercolation(2, 8, 5000 + seed), .5)[8] === 0) dead++;
  near(dead / N, q, .025);
  assert.equal(extinctionProbability(2, .25), 1); assert.equal(extinctionProbability(3, .1), 1); assert.equal(extinctionProbability(2, 1), 0);
});
test('Mandelbrot percolation: the dimension 2 + log p / log M, measured on samples that survive', () => {
  near(percolationDimension(2, .5), 1, 1e-12); near(percolationDimension(3, 1 / 3), 1, 1e-12); near(percolationDimension(2, 1), 2, 1e-12);
  assert.ok(Number.isNaN(percolationDimension(2, .25))); assert.ok(Number.isNaN(percolationDimension(3, .1)));
  let total = 0, n = 0;
  for (let seed = 1; seed <= 12; seed++) { const c = survivorCounts(fractalPercolation(2, 9, seed), .7); if (!c[9]) continue; total += measuredDimension(c, 2, 4); n++; }
  assert.ok(n >= 10); near(total / n, percolationDimension(2, .7), .05);
  assert.ok(Number.isNaN(measuredDimension([1, 2, 0, 0], 2)));
});
test('Mandelbrot percolation: crossings appear only for large p', () => {
  const s = fractalPercolation(2, 7, 3);
  assert.equal(crosses(s, 7, 1.01), true); assert.equal(crosses(s, 7, .5), false);
  let seen = false; for (const p of [.5, .6, .7, .8, .9, .97, 1.01]) { const c = crosses(s, 7, p); assert.ok(c || !seen, 'a crossing is not lost by raising p'); seen = c; }
  const share = p => { let c = 0; for (let seed = 1; seed <= 40; seed++) if (crosses(fractalPercolation(3, 4, seed), 4, p)) c++; return c / 40; };
  assert.equal(share(.6), 0); assert.ok(share(.95) > .9);
});
