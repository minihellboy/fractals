// Tests of the engine of the exhibit "Many dimensions in one measure" (topic "Fractals with data").
import test from 'node:test';
import assert from 'node:assert/strict';
import {tau, turnFraction, alphaOfFraction, entropy, exactPoint, generalisedDimension, multiplierPoint, criticalOrders, cascade, coarsen, levelsOf, logPartition, slope, measuredTau, legendre, measuredPoint, measuredDimension, shares, exponents} from '../memory-lab/data/engine-spectrum.mjs';

const near = (a, b, tolerance, message) => assert.ok(Math.abs(a - b) <= tolerance, `${message || ''} ${a} is not within ${tolerance} of ${b}`);
const weights = [.55, .6, .7, .8, .9, .95], orders = Array.from({length: 41}, (_, i) => (i - 20) / 4);   // q = −5, −4.75, …, 5
const kinds = ['fixed', 'order', 'multiplier'];

test('τ(0) = −1 and τ(1) = 0 for every weight', () => {
  for (const p of [.5, ...weights]) { near(tau(0, p), -1, 1e-12); near(tau(1, p), 0, 1e-12); }
});

test('the numerical Legendre transform of τ is the closed form in the digit frequency t', () => {
  for (const p of weights) for (const q of orders) {
    const numeric = legendre(s => tau(s, p), q, 1e-4), t = turnFraction(q, p);
    near(numeric.alpha, alphaOfFraction(t, p), 1e-6, `α at p = ${p}, q = ${q}:`);
    near(numeric.f, entropy(t), 1e-5, `f at p = ${p}, q = ${q}:`);
    assert.deepEqual(exactPoint(q, p), {q, tau: tau(q, p), alpha: alphaOfFraction(t, p), f: entropy(t), t});
  }
  // a second way to the same number: f(α) is the smallest value of qα − τ(q) over all q
  const p = .7, point = exactPoint(1.5, p); let least = Infinity;
  for (let q = -30; q <= 30; q += .001) least = Math.min(least, q * point.alpha - tau(q, p));
  near(least, point.f, 1e-6);
});

test('f(α) ≤ α, with equality exactly at q = 1', () => {
  for (const p of weights) for (const q of orders) {
    const {alpha, f} = exactPoint(q, p);
    if (q === 1) near(f, alpha, 1e-12); else assert.ok(f < alpha - 1e-4, `p = ${p}, q = ${q}: f = ${f}, α = ${alpha}`);
  }
});

test('the largest value of f is 1, at q = 0, and f = 0 at both ends of the curve', () => {
  for (const p of weights) {
    near(exactPoint(0, p).f, 1, 1e-12); near(exactPoint(0, p).alpha, -(Math.log2(p) + Math.log2(1 - p)) / 2, 1e-12);
    for (const q of orders) assert.ok(exactPoint(q, p).f <= 1 && exactPoint(q, p).f >= 0);
    assert.equal(entropy(0), 0); assert.equal(entropy(1), 0);
    near(alphaOfFraction(1, p), -Math.log2(p), 1e-12); near(alphaOfFraction(0, p), -Math.log2(1 - p), 1e-12);
    // α falls from the thin end to the dense end as q grows
    for (let k = 1; k < orders.length; k++) assert.ok(exactPoint(orders[k], p).alpha < exactPoint(orders[k - 1], p).alpha);
  }
});

test('for p = ½ the spectrum is the one point (1, 1)', () => {
  for (const q of orders) { const point = exactPoint(q, .5); near(point.alpha, 1, 1e-12); near(point.f, 1, 1e-12); near(generalisedDimension(q, .5), 1, 1e-12); }
  for (const kind of kinds) {
    const levels = levelsOf(cascade(kind, .5, 10, 3));
    assert.ok(levels[10].every(m => m === 2 ** -10), 'the mass is spread evenly');
    for (const q of [-5, -1, 0, 2, 5]) { const point = measuredPoint(levels, q); near(point.alpha, 1, 1e-9); near(point.f, 1, 1e-9); }
    const point = multiplierPoint(3, .5); near(point.alpha, 1, 1e-12); near(point.f, 1, 1e-12);
  }
});

test('the masses of every step are positive and sum to 1', () => {
  for (const kind of kinds) for (const p of weights) for (const n of [1, 5, 12]) {
    const masses = cascade(kind, p, n, 7);
    assert.equal(masses.length, 2 ** n); assert.ok(masses.every(m => m > 0));
    near(masses.reduce((a, b) => a + b, 0), 1, 1e-12, `${kind}, p = ${p}, n = ${n}:`);
  }
});

test('fixed order: an interval with k left turns has the mass p^k (1 − p)^(n − k)', () => {
  const p = .7, n = 9, masses = cascade('fixed', p, n);
  for (let i = 0; i < masses.length; i++) {
    const ones = i.toString(2).replace(/0/g, '').length, k = n - ones;   // a binary digit 0 is a left turn
    near(masses[i] / (p ** k * (1 - p) ** (n - k)), 1, 1e-12);
  }
  near(exponents(masses)[0], -Math.log2(p), 1e-12); near(exponents(masses).at(-1), -Math.log2(1 - p), 1e-12);
});

test('one more step refines the cascade: the sums of neighbours give the step before', () => {
  for (const kind of kinds) for (const n of [1, 4, 9]) {
    const fine = coarsen(cascade(kind, .8, n + 1, 11)), coarse = cascade(kind, .8, n, 11);
    for (let i = 0; i < coarse.length; i++) near(fine[i] / coarse[i], 1, 1e-12);
  }
  const levels = levelsOf(cascade('multiplier', .8, 6, 2));
  assert.deepEqual(levels.map(l => l.length), [1, 2, 4, 8, 16, 32, 64]); near(levels[0][0], 1, 1e-12);
});

test('random order: the same masses in other places, so the same sums and the same measured spectrum', () => {
  const p = .7, n = 10, fixed = cascade('fixed', p, n), shuffled = cascade('order', p, n, 4);
  assert.ok(shuffled.some((m, i) => Math.abs(m - fixed[i]) > 1e-6), 'the places differ');
  const a = Float64Array.from(fixed).sort(), b = Float64Array.from(shuffled).sort();
  for (let i = 0; i < a.length; i++) near(b[i] / a[i], 1, 1e-12);
  const levels = levelsOf(shuffled);
  for (const q of [-5, -2, 0, 1, 3, 5]) {
    for (let k = 0; k <= n; k++) near(logPartition(levels[k], q), -k * tau(q, p), 1e-9, `log Z at step ${k}, q = ${q}:`);
    const measured = measuredPoint(levels, q), exact = exactPoint(q, p);
    near(measured.alpha, exact.alpha, 1e-4); near(measured.f, exact.f, 1e-3);
  }
  assert.notDeepEqual(cascade('order', p, n, 4), cascade('order', p, n, 5));
  assert.deepEqual(cascade('order', p, n, 4), cascade('order', p, n, 4));
});

test('the method of moments recovers the exact spectrum of the binomial cascade', () => {
  // The sums are exact powers, so the fit is exact. What remains is the difference quotient of width 0.02
  // that stands for the derivative: α within 0.0001 and f within 0.001 for every q from −5 to 5.
  for (const p of weights) for (const n of [1, 2, 6, 12]) {
    const levels = levelsOf(cascade('fixed', p, n));
    for (const q of orders) {
      const measured = measuredPoint(levels, q), exact = exactPoint(q, p);
      near(measured.tau, exact.tau, 1e-9, `τ at p = ${p}, n = ${n}, q = ${q}:`);
      near(measured.alpha, exact.alpha, 1e-4, `α at p = ${p}, n = ${n}, q = ${q}:`);
      near(measured.f, exact.f, 1e-3, `f at p = ${p}, n = ${n}, q = ${q}:`);
    }
  }
  assert.equal(slope([0, 1, 2, 3], [1, 3, 5, 7]), 2);
  near(measuredTau(levelsOf(cascade('fixed', .7, 8)), 2), -Math.log2(.49 + .09), 1e-12);
});

test('generalised dimensions: D₀ = 1, D₁ is the entropy, D₂ = −log₂(p² + (1 − p)²), and D_q falls as q grows', () => {
  for (const p of weights) {
    near(generalisedDimension(0, p), 1, 1e-12);
    near(generalisedDimension(1, p), -(p * Math.log2(p) + (1 - p) * Math.log2(1 - p)), 1e-12);
    near(generalisedDimension(1, p), exactPoint(1, p).alpha, 1e-12);            // almost every point by mass has the exponent D₁
    near(generalisedDimension(1 + 1e-6, p), generalisedDimension(1, p), 1e-5);  // the value at q = 1 is the limit
    near(generalisedDimension(2, p), -Math.log2(p * p + (1 - p) * (1 - p)), 1e-12);
    for (let k = 1; k < orders.length; k++) assert.ok(generalisedDimension(orders[k], p) < generalisedDimension(orders[k - 1], p), `p = ${p}, q = ${orders[k]}`);
    const levels = levelsOf(cascade('fixed', p, 10));
    for (const q of [0, 1, 2]) near(measuredDimension(levels, q), generalisedDimension(q, p), 1e-4);
  }
});

test('the shares in Z(q): even at q = 0, the masses at q = 1, one interval for a large q', () => {
  const masses = cascade('fixed', .7, 8);
  for (const q of [-5, 0, 1, 5]) near(shares(masses, q).reduce((a, b) => a + b, 0), 1, 1e-12);
  assert.ok(shares(masses, 0).every(s => Math.abs(s - 1 / 256) < 1e-15));
  shares(masses, 1).forEach((s, i) => near(s, masses[i], 1e-15));
  // the densest interval is the first one and the thinnest the last one; t(q)^n is the share of the densest
  near(shares(masses, 5)[0], turnFraction(5, .7) ** 8, 1e-12); assert.ok(shares(masses, 5)[0] > .88);
  near(shares(masses, -5)[255], (1 - turnFraction(-5, .7)) ** 8, 1e-12); assert.ok(shares(masses, -5)[255] > .88);
});

test('random multiplier: the closed forms agree with numerical integration', () => {
  for (const p of [.6, .7, .9]) for (const q of [-5, -2.5, -1, -.5, 0, 1, 2, 4.75]) {
    // Simpson's rule for the means of W^q and of W^q ln W, W uniform on [1 − p, p]
    const a = 1 - p, b = p, N = 2000, h = (b - a) / N; let m = 0, l = 0;
    for (let i = 0; i <= N; i++) { const w = a + i * h, c = i === 0 || i === N ? 1 : i % 2 ? 4 : 2; m += c * w ** q; l += c * w ** q * Math.log(w); }
    m *= h / 3 / (b - a); l *= h / 3 / (b - a);
    const point = multiplierPoint(q, p);
    near(point.tau, -1 - Math.log2(m), 1e-7, `τ at p = ${p}, q = ${q}:`); near(point.alpha, -l / m / Math.LN2, 1e-7, `α at p = ${p}, q = ${q}:`);
    near(point.f, q * point.alpha - point.tau, 1e-12);
    const numeric = legendre(s => multiplierPoint(s, p).tau, q, 1e-4); near(numeric.alpha, point.alpha, 1e-6);
  }
  // the special case q = −1 joins its neighbours
  near(multiplierPoint(-1, .8).tau, (multiplierPoint(-1 - 1e-5, .8).tau + multiplierPoint(-1 + 1e-5, .8).tau) / 2, 1e-8);
  // τ(0) = −1 and τ(1) = 0 here too, because W and 1 − W have the same law and add up to 1
  for (const p of weights) { near(multiplierPoint(0, p).tau, -1, 1e-12); near(multiplierPoint(1, p).tau, 0, 1e-12); near(multiplierPoint(0, p).f, 1, 1e-12); }
});

test('random multiplier: the mean of Z_n(q) over many samples is the exact power 2^(−n τ(q))', () => {
  for (const [q, n] of [[2, 6], [-2, 6], [3, 8]]) {
    let sum = 0; const samples = 4000;
    for (let s = 1; s <= samples; s++) sum += 2 ** logPartition(cascade('multiplier', .8, n, 1000 + s), q);
    near(sum / samples / 2 ** (-n * multiplierPoint(q, .8).tau), 1, .02, `q = ${q}, n = ${n}:`);
  }
});

test('random multiplier: the curve goes below 0 beyond two critical orders', () => {
  for (const p of [.6, .7, .8, .9, .95]) {
    const {minus, plus} = criticalOrders(p);
    assert.ok(minus < 0 && plus > 1);
    near(multiplierPoint(minus, p).f, 0, 1e-9); near(multiplierPoint(plus, p).f, 0, 1e-9);
    assert.ok(multiplierPoint(minus - 1, p).f < 0 && multiplierPoint(plus + 1, p).f < 0 && multiplierPoint((minus + plus) / 2, p).f > 0);
  }
  near(criticalOrders(.7).minus, -5.48, .01); near(criticalOrders(.7).plus, 7.40, .01);
  assert.ok(criticalOrders(.9).minus > criticalOrders(.7).minus && criticalOrders(.9).plus < criticalOrders(.7).plus, 'a wider multiplier has a narrower range');
  assert.deepEqual(criticalOrders(.5), {minus: -Infinity, plus: Infinity});
});

test('random multiplier: few intervals have an exponent beyond the places where the curve meets 0', () => {
  // The expected number is at most 2^(n f) = 1 at these places, by the inequality of Markov applied to μ(I)^q.
  for (const p of [.8, .9]) {
    const {minus, plus} = criticalOrders(p), thinEnd = multiplierPoint(minus, p).alpha, denseEnd = multiplierPoint(plus, p).alpha, n = 10, samples = 400;
    let thin = 0, dense = 0;
    for (let s = 1; s <= samples; s++) for (const a of exponents(cascade('multiplier', p, n, 5000 + s))) { if (a >= thinEnd) thin++; if (a <= denseEnd) dense++; }
    assert.ok(thin / samples < 1 && dense / samples < 1, `mean numbers ${thin / samples} and ${dense / samples}`);
    assert.ok(thin + dense > 0, 'such intervals do occur in some samples');
  }
});

test('one sample of a random cascade: the measurement holds in the middle and fails in the tails', () => {
  // In the middle (|q| ≤ 2 at p = 0.7, 12 steps) the measured point is within 0.06 of the curve in α and in f.
  for (let seed = 1; seed <= 20; seed++) {
    const levels = levelsOf(cascade('multiplier', .7, 12, seed));
    for (const q of [-2, -1, 0, 1, 2]) {
      const measured = measuredPoint(levels, q), curve = multiplierPoint(q, .7);
      near(measured.alpha, curve.alpha, .06, `α, seed ${seed}, q = ${q}:`); near(measured.f, curve.f, .06, `f, seed ${seed}, q = ${q}:`);
    }
  }
  // Beyond the critical order (p = 0.9, q = −5) the curve is far below 0, and no sample follows it there.
  const curve = multiplierPoint(-5, .9); assert.ok(curve.f < -2 && criticalOrders(.9).minus > -2);
  for (let seed = 1; seed <= 8; seed++) {
    const levels = levelsOf(cascade('multiplier', .9, 12, seed)), measured = measuredPoint(levels, -5);
    assert.ok(measured.f > -.05 && measured.f < .4, `seed ${seed}: measured f = ${measured.f}`);
    assert.ok(measured.alpha < curve.alpha - .5, `seed ${seed}: measured α = ${measured.alpha}`);
    // one or two intervals carry half of the sum
    const sorted = Float64Array.from(shares(levels[12], -5)).sort().reverse(); assert.ok(sorted[0] + sorted[1] > .5, `seed ${seed}`);
  }
});
