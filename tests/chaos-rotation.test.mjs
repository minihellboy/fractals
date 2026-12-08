import test from 'node:test';
import assert from 'node:assert/strict';
import {GOLDEN, SQRT2, rotationOrbit, circleGaps, gapLengths, gapClasses, lift, circleOrbit, rotationNumber, lockedCycle, compareRotation, extremeExcess, stepEdges, farey, gcd, staircase, widestRuns, coverage, tongue, goldenParameters} from '../memory-lab/chaos/engine-rotation.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const fib = n => { const f = [0, 1]; while (f.length <= n) f.push(f.at(-1) + f.at(-2)); return f[n]; };

test('a rotation by p/q has period q: q different points, and q equal gaps once n ≥ q', () => {
  for (const [p, q] of [[1, 3], [2, 5], [3, 7], [5, 12], [1, 1]]) {
    const pts = rotationOrbit(p / q, 3 * q);
    for (let k = 0; k < 2 * q; k++) near(pts[k + q], pts[k], 1e-12, `${p}/${q}, point ${k}`);
    const lengths = gapLengths(circleGaps(pts).gaps);
    assert.equal(lengths.length, 1); near(lengths[0].length, 1 / q, 1e-12); assert.equal(lengths[0].count, q, 'q gaps of positive length');
  }
  // golden mean and √2 − 1: no point comes back within 2,000 steps
  for (const a of [GOLDEN, SQRT2]) { const pts = [...rotationOrbit(a, 2000)].sort((x, y) => x - y); for (let i = 1; i < pts.length; i++) assert.ok(pts[i] - pts[i - 1] > 1e-6); }
});

test('the three gap theorem: at most three lengths, and the largest of three is the sum of the other two', () => {
  // exact: α = a/m with whole numbers, so the points k·a mod m and their gaps are whole numbers
  for (const [a, m] of [[610, 987], [1234567, 9999991], [2, 7919], [31, 1000003]]) for (let n = 1; n <= 300; n++) {
    const pts = Array.from({length: n}, (_, k) => (k * a) % m).sort((x, y) => x - y);
    const gaps = pts.map((x, i) => (i + 1 < n ? pts[i + 1] : pts[0] + m) - x), lengths = [...new Set(gaps)].sort((x, y) => x - y);
    assert.ok(lengths.length <= 3, `α = ${a}/${m}, n = ${n}: ${lengths}`);
    if (lengths.length === 3) assert.equal(lengths[2], lengths[0] + lengths[1], `α = ${a}/${m}, n = ${n}`);
  }
  // in floating point, through the functions of the figure, for random α
  const random = seededRandom(5);
  for (let trial = 0; trial < 60; trial++) {
    const alpha = random(), n = 1 + Math.floor(random() * 400), {gaps} = circleGaps(rotationOrbit(alpha, n)), lengths = gapLengths(gaps);
    assert.ok(lengths.length <= 3, `α = ${alpha}, n = ${n}`);
    if (lengths.length === 3) near(lengths[2].length, lengths[0].length + lengths[1].length, 1e-9);
    near(gaps.reduce((s, g) => s + g, 0), 1, 1e-12, 'the gaps add up to one turn');
    assert.equal(lengths.reduce((s, l) => s + l.count, 0), n);
    assert.ok(gapClasses(gaps, lengths).every(c => c >= 0 && c < lengths.length));
  }
});

test('for the golden mean there are exactly two gap lengths when n is a Fibonacci number, and three otherwise', () => {
  const fibs = new Set(Array.from({length: 16}, (_, k) => fib(k + 3)));
  for (let n = 2; n <= 400; n++) assert.equal(gapLengths(circleGaps(rotationOrbit(GOLDEN, n)).gaps).length, fibs.has(n) ? 2 : 3, `n = ${n}`);
});

test('the lift: F(θ + 1) = F(θ) + 1, slope 1 − K cos 2πθ ≥ 0 for K ≤ 1, and |ρ − Ω| ≤ K/2π with ρ increasing in Ω', () => {
  for (const K of [0, .4, 1]) for (const t of [-.3, .1, .77]) { near(lift(t + 1, .3, K), lift(t, .3, K) + 1, 1e-12); near((lift(t + 1e-7, .3, K) - lift(t - 1e-7, .3, K)) / 2e-7, 1 - K * Math.cos(2 * Math.PI * t), 1e-6); }
  for (const w of [0, .2, .5, .618, .9]) near(rotationNumber(w, 0, {steps: 1000}), w, 1e-12, 'K = 0 is the rotation');
  for (const K of [.5, 1]) {
    let previous = -Infinity;
    for (let w = 0; w <= 1; w += .01) { const r = rotationNumber(w, K, {steps: 4000}); assert.ok(Math.abs(r - w) <= K / (2 * Math.PI) + 1e-3); assert.ok(r >= previous - 2.5e-4); previous = r; }
  }
  near(circleOrbit(.25, .5, 3)[2], (lift(lift(0, .25, .5), .25, .5) % 1 + 1) % 1, 1e-15);
});

test('the step ρ = 0 has width exactly K/π, and the step 1/2 has width close to K²/4π for small K', () => {
  for (const K of [.05, .1, .3, .7, 1]) {
    const s = stepEdges(0, 1, K); near(s.left, -K / (2 * Math.PI), 1e-12); near(s.right, K / (2 * Math.PI), 1e-12); near(s.width, K / Math.PI, 1e-12, `K = ${K}`);
  }
  for (const K of [.02, .05, .1]) near(stepEdges(1, 2, K).width / (K * K / (4 * Math.PI)), 1, .2 * K * K + 1e-4, `K = ${K}`);
  near(stepEdges(0, 1, 1).width, .3183, 1e-4, 'the text: 0.318 at K = 1');
});

test('the ends of the steps agree with an independent test of the rotation number, to within 1e-9', () => {
  // near the end of a narrow step the orbit test needs about 1/√(distance · width) rounds, so narrow steps are left out here
  for (const K of [.3, .7, 1]) for (const {p, q} of farey(7)) {
    const s = stepEdges(p, q, K), d = 1e-9;
    assert.ok(s.width > 0, 'every fraction has a step of positive length');
    if (s.width < 1e-4) continue;
    assert.deepEqual([compareRotation(s.left - d, K, p, q, 2e6), compareRotation(s.left + d, K, p, q, 2e6), compareRotation(s.right - d, K, p, q, 2e6), compareRotation(s.right + d, K, p, q, 2e6)], [-1, 0, 0, 1], `${p}/${q} at K = ${K}`);
    // at the left end G(x) − x has a double zero: its largest value is 0
    near(extremeExcess(s.left, K, p, q, 1).value, 0, 1e-11);
  }
});

test('the staircase is symmetric: the step (q − p)/q is the mirror image of the step p/q', () => {
  for (const K of [.6, 1]) for (const {p, q} of farey(9)) {
    const a = stepEdges(p, q, K), b = stepEdges(q - p, q, K);
    near(a.left + b.right, 1, 1e-10, `${p}/${q}`); near(a.width, b.width, 1e-10);
  }
});

test('a cycle found on an orbit lies on its step; Ω = 1/3 at K = 1 is on the step 8/25', () => {
  const c = lockedCycle(1 / 3, 1, {transient: 3000, qMax: 400});
  assert.deepEqual(c, {p: 8, q: 25}); const s = stepEdges(8, 25, 1);
  assert.ok(s.left < 1 / 3 && 1 / 3 < s.right); near(s.width, .0002277, 2e-7, 'the reading of the browser check');
  assert.equal(lockedCycle(GOLDEN, 0, {qMax: 400}), null, 'the golden rotation has no cycle');
  // every column of the staircase that found a cycle lies on the exact step
  const grid = staircase(.8, .3, .7, 200, {steps: 2000, transient: 2000, qMax: 30}); grid.advance();
  let checked = 0;
  for (let i = 0; i < 200; i++) { const cy = grid.cycle[i]; if (!cy || cy.q > 12) continue; const g = gcd(cy.p, cy.q), s = stepEdges(cy.p / g, cy.q / g, .8); assert.ok(grid.omega[i] >= s.left - 1e-12 && grid.omega[i] <= s.right + 1e-12); checked++; }
  assert.ok(checked > 40, `${checked} columns checked`);
  const runs = widestRuns(grid, 3); assert.deepEqual(runs.map(r => `${r.p}/${r.q}`), ['1/2', '1/3', '2/3']);
});

test('the part of 0 ≤ Ω ≤ 1 covered by steps: the numbers quoted in the text', () => {
  const share = (K, Q) => { const c = coverage(K, Q); c.advance(); return c.result().covered; };
  assert.equal(farey(16).length, 81, 'the 81 steps with q ≤ 16');
  near(share(.5, 16), .192, .0005, 'K = 0.5, q ≤ 16'); near(share(1, 16), .650, .0005, 'K = 1, q ≤ 16');
  near(share(.5, 32) - share(.5, 16), 0, .0005, 'K = 0.5: the steps with 16 < q ≤ 32 add almost nothing');
  near(share(1, 32), .715, .0005, 'K = 1, q ≤ 32');
  near(share(1, 48), .747, .0005, 'K = 1, q ≤ 48');
  for (const K of [.2, .6, 1]) { let last = 0; for (const Q of [2, 4, 8]) { const s = share(K, Q); assert.ok(s > last && s < 1); last = s; } }
  assert.equal(share(0, 8), 0);
});

test('the Arnold tongues start at their fraction for K = 0 and widen as K grows', () => {
  for (const {p, q} of farey(5)) {
    const t = tongue(p, q, 10);
    assert.equal(t[0].left, p / q); assert.equal(t[0].right, p / q);
    for (let i = 1; i < t.length; i++) { assert.ok(t[i].right - t[i].left >= t[i - 1].right - t[i - 1].left - 1e-6); assert.ok(t[i].left <= p / q + 1e-9 || q > 2); }
  }
});

test('the Fibonacci parameters: −φ² for K = 0 and below K = 1, about −2.834 at K = 1', () => {
  // the identity F_n² − F_(n−1) F_(n+1) = ±1
  for (let n = 2; n < 40; n++) assert.equal(Math.abs(fib(n) ** 2 - fib(n - 1) * fib(n + 1)), 1);
  const phi2 = ((1 + Math.sqrt(5)) / 2) ** 2;
  const zero = goldenParameters(0, 16);
  zero.params.forEach(({p, q, omega}) => near(omega, p / q, 1e-14));
  near(zero.ratios.at(-1), -phi2, 1e-4, 'K = 0');
  near(goldenParameters(.5, 16).ratios.at(-1), -phi2, 1e-4, 'K = 0.5');
  near(goldenParameters(.9, 16).ratios.at(-1), -phi2, 2e-4, 'K = 0.9');
  const one = goldenParameters(1, 16);
  near(one.ratios.at(-1), -2.8336, 2e-4, 'K = 1'); near(one.ratios.at(-1), -2.833, .001, 'MathWorld');
  // at the limit the rotation number is the golden mean
  near(rotationNumber(one.limit, 1, {steps: 200000}), GOLDEN, 1e-5); near(one.limit, .606661, 1e-6);
  assert.equal(lockedCycle(one.limit, 1, {qMax: 400}), null);
});
