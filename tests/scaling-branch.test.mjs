import test from 'node:test';
import assert from 'node:assert/strict';
import {LEONARDO, MURRAY, shares, diameterRatios, lengthRatios, areaFactor, volumeFactor, generation, shearRange,
  similarityDimension, murrayCost, murrayRadius, murrayFlow, murrayAngles, forkAngles, degrees, tree, bounds} from '../memory-lab/scaling/engine-branch.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, k) => a + (b - a) * k / n);

test('every fork obeys d₀^Δ = d₁^Δ + d₂^Δ, and the flow is proportional to d^Δ', () => {
  for (const delta of grid(1.5, 4, 10)) for (const p of grid(.1, .9, 8)) {
    const [a, b] = diameterRatios(delta, p);
    near(a ** delta + b ** delta, 1, 1e-14, `Δ=${delta}, p=${p}`);
    near(a ** delta, p, 1e-14); near(b ** delta, 1 - p, 1e-14);
  }
  // the equal split: 2^(−1/2) ≈ 0.707 for Leonardo, 2^(−1/3) ≈ 0.794 for Murray
  near(diameterRatios(LEONARDO, .5)[0], Math.SQRT1_2, 1e-15); near(diameterRatios(MURRAY, .5)[0], 0.7937005259840998, 1e-15);
});

test('the total cross-section of generation n is σⁿ times the trunk (checked against the sum over all branches)', () => {
  for (const [delta, p, n] of [[2, .5, 6], [3, .5, 7], [3, .3, 9], [1.5, .8, 8], [4, .2, 10], [2.5, .65, 5]]) {
    const t = tree({delta, dim: 2, p, generations: n, trunk: 1});
    assert.equal(t.length, 2 ** (n + 1) - 1, 'a binary tree');
    const area = t.filter(b => b.gen === n).reduce((s, b) => s + b.d * b.d, 0);
    near(area, areaFactor(delta, p) ** n, 1e-12 * area, `Δ=${delta}, p=${p}, n=${n}`);
    near(generation(delta, 2, p, n).area, area, 1e-12 * area);
    // the flow is conserved: the shares of each generation add up to 1
    near(t.filter(b => b.gen === n).reduce((s, b) => s + b.q, 0), 1, 1e-12);
  }
});

test('σ = 1 exactly for Δ = 2, σ > 1 for Δ > 2, σ < 1 for Δ < 2; σ = 2^(1/3) for Murray with an equal split', () => {
  for (const p of grid(.1, .9, 16)) {
    near(areaFactor(LEONARDO, p), 1, 1e-15, `p=${p}`);
    for (const delta of grid(2.05, 4, 10)) assert.ok(areaFactor(delta, p) > 1, `Δ=${delta}`);
    for (const delta of grid(1.5, 1.95, 10)) assert.ok(areaFactor(delta, p) < 1, `Δ=${delta}`);
  }
  near(areaFactor(MURRAY, .5), Math.cbrt(2), 1e-15);
  near(generation(MURRAY, 2, .5, 7).area, 2 ** (7 / 3), 1e-12);
});

test('the mean speed of generation n is the total flow over the total cross-section', () => {
  for (const [delta, p, n] of [[3, .5, 7], [2, .3, 4], [1.5, .6, 9]]) {
    const g = generation(delta, 2.2, p, n);
    near(g.speed * g.area, 1, 1e-13);
  }
  // Murray, equal split: the speed falls as the inverse cube root of the number of branches (West, Brown, Enquist)
  near(generation(MURRAY, 3, .5, 10).speed, (2 ** 10) ** (-1 / 3), 1e-14);
  // 10^10 capillaries give a ratio near 10^-3
  near(Math.log10((1e10) ** (-1 / 3)), -10 / 3, 1e-12);
  // in one branch the speed is proportional to d^(Δ − 2): with Δ = 3 to d, with Δ = 2 the same everywhere
  for (const b of tree({delta: 3, dim: 2, p: .3, generations: 6, trunk: .16})) near(b.u, b.d / .16, 1e-12);
  for (const b of tree({delta: 2, dim: 2, p: .3, generations: 6, trunk: .16})) near(b.u, 1, 1e-12);
});

test('the volume of generation n grows by p^(2/Δ+1/D) + (1−p)^(2/Δ+1/D), checked against the sum of d²l', () => {
  for (const [delta, dim, p, n] of [[3, 3, .5, 8], [2, 2, .5, 6], [3, 2, .3, 7], [1.7, 2.6, .75, 9]]) {
    const t = tree({delta, dim, p, generations: n, trunk: 1});
    const vol = t.filter(b => b.gen === n).reduce((s, b) => s + b.d * b.d * b.l, 0);
    near(vol, volumeFactor(delta, dim, p) ** n, 1e-12 * vol, `Δ=${delta}, D=${dim}`);
  }
  // 2/Δ + 1/D = 1: every generation holds the same volume
  for (const p of grid(.1, .9, 8)) near(volumeFactor(3, 3, p), 1, 1e-14);
  near(volumeFactor(4, 2, .5), 1, 1e-15);
  near(volumeFactor(2, 2, .5), 2 ** -.5, 1e-15);
});

test('the shear stress, ∝ d^(Δ − 3), is the same in every branch exactly for Δ = 3', () => {
  for (const p of grid(.1, .9, 8)) { const [lo, hi] = shearRange(MURRAY, p, 7); near(lo, 1, 1e-14); near(hi, 1, 1e-14); }
  // Δ = 2, equal split, n = 4: d = 2^(−2) and the stress is d^(−1) = 4
  const [lo, hi] = shearRange(2, .5, 4); near(lo, 4, 1e-12); near(hi, 4, 1e-12);
  const [a, b] = shearRange(2.5, .2, 3), d = diameterRatios(2.5, .2).map(r => r ** 3);
  near(a, Math.min(...d.map(x => x ** -.5)), 1e-14); near(b, Math.max(...d.map(x => x ** -.5)), 1e-14);
});

test('Moran’s equation gives the similarity dimension D for the lengths q^(1/D), for every p', () => {
  for (const dim of grid(1.2, 3, 9)) for (const p of grid(.1, .9, 8)) near(similarityDimension(lengthRatios(dim, p)), dim, 1e-10, `D=${dim}, p=${p}`);
  // known cases: two copies at ratio 1/3 (Cantor set) and four at ratio 1/2
  near(similarityDimension([1 / 3, 1 / 3]), Math.log(2) / Math.log(3), 1e-12);
  near(similarityDimension([.5, .5, .5, .5]), 2, 1e-12);
});

test('the subtrees are scaled copies of the whole tree: the centre lines repeat', () => {
  const p = .35, dim = 2.3, n = 6, t = tree({delta: 2.7, dim, p, generations: n, trunk: .2}), [rL] = lengthRatios(dim, p);
  // the left subtree of depth n − 1, moved back to the origin, is the tree of depth n − 1 scaled by rL and turned
  const sub = tree({delta: 2.7, dim, p, generations: n - 1, trunk: .2}), [aL] = forkAngles(p);
  const left = [];
  const collect = i => { left.push(t[i]); };
  // in the depth-first order of tree(), the left subtree follows the trunk as one block
  for (let i = 1; i < 2 ** n; i++) collect(i);
  assert.equal(left.length, sub.length);
  const c = Math.cos(aL), s = Math.sin(aL), [ox, oy] = [t[0].x1, t[0].y1];
  left.forEach((b, i) => {
    const x = sub[i].x1 * rL, y = sub[i].y1 * rL;
    near(b.x1 - ox, c * x - s * y, 1e-12, `x of branch ${i}`); near(b.y1 - oy, s * x + c * y, 1e-12, `y of branch ${i}`);
  });
});

test('Murray (1926): the cost per length is least where Q = (π/4)√(b/η) r³; there the friction is half the cost of the blood', () => {
  for (const [Q, eta, b] of [[1, 1, 1], [83.3, .028, 19300], [1.925e-8, .028, 9180], [3, .5, 2]]) {
    const r = murrayRadius(Q, eta, b), h = r * 1e-4;
    near(murrayFlow(r, eta, b), Q, 1e-12 * Q, 'the flow at the best radius');
    const c = murrayCost(r, Q, eta, b);
    assert.ok(murrayCost(r * 1.01, Q, eta, b) > c && murrayCost(r * .99, Q, eta, b) > c, 'a minimum');
    near((murrayCost(r + h, Q, eta, b) - murrayCost(r - h, Q, eta, b)) / (2 * h), 0, 1e-6 * c / r, 'derivative zero');
    const friction = 8 * eta * Q * Q / (Math.PI * r ** 4), blood = b * Math.PI * r * r;
    near(friction, blood / 2, 1e-12 * blood, 'Murray’s equation 5');
    // the wall shear stress 4ηQ/(πr³) is √(bη), the same for every flow
    near(4 * eta * Q / (Math.PI * r ** 3), Math.sqrt(b * eta), 1e-10 * Math.sqrt(b * eta));
  }
  // Murray’s eq. 7: f = r³ √(π²b/(16η))
  near(murrayFlow(2, 3, 5), 8 * Math.sqrt(Math.PI ** 2 * 5 / (16 * 3)), 1e-12);
});

test('Murray’s angles reproduce his tables (to the rounding of 1926)', () => {
  // Table I: two equal branches make 74.95°
  const [x, y] = forkAngles(.5);
  near(degrees(x + y), 74.95, .03); near(degrees(x), degrees(y), 1e-12);
  // Table II: r₁/r₀ and the angle x, with r₂ from r₀³ = r₁³ + r₂³
  for (const [r1, angle] of [[.2, 81.2], [.4, 69.9], [.6, 55.6], [.8, 36.7], [.9, 23.9], [.95, 15.5]]) {
    const r2 = Math.cbrt(1 - r1 ** 3);
    near(degrees(murrayAngles(1, r1, r2)[0]), angle, .1, `r₁/r₀ = ${r1}`);
  }
  // the larger branch turns less, and the angles do not depend on Δ
  const [a, b] = forkAngles(.7); assert.ok(a < b);
  // the angle of the fork is never below 74.9°
  for (const p of grid(.05, .95, 18)) { const [u, v] = forkAngles(p); assert.ok(degrees(u + v) >= 74.9, `p=${p}`); }
});

test('the box around the tree does not depend on Δ', () => {
  for (const delta of [1.5, 2, 3, 4]) {
    const box = bounds(tree({delta, dim: 2, p: .4, generations: 8}));
    const ref = bounds(tree({delta: 3, dim: 2, p: .4, generations: 8}));
    for (const k of ['x0', 'x1', 'y0', 'y1']) near(box[k], ref[k], 1e-12);
  }
  assert.deepEqual(shares(.3), [.3, .7]);
});
