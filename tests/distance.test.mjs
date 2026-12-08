import test from 'node:test';
import assert from 'node:assert/strict';
import {
  sample, shade, koebeBoundsFromPotential, exactUnitDiskDistance, exactChebyshevDistance,
  exactChebyshevMetrics, sphereTrace2D, polar
} from '../memory-lab/julia/engine.mjs';
import {
  qMul, qSqr, qNorm2, quatJacobian4x4, quatJacobianSingularValues, quatRotateAut,
  quatJuliaSDF, quatJuliaDE, bicomplexToIdempotent, bicomplexJuliaSDF, QUAT_DEFAULT_C
} from '../memory-lab/space/engine.mjs';
import {
  fieldDomains, sphereTraceField, softShadowField, porosityAOField, wosEstimate
} from '../memory-lab/work/engine.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';

const near = (a, b, tol = 1e-9) => assert.ok(Math.abs(a - b) < tol, `${a} ≠ ${b} (diff ${Math.abs(a - b)})`);

test('exact Koebe-Schwarz bounds bracket true distance globally for c = 0 and c = -2', () => {
  const random = seededRandom(42);
  // c = 0: unit disc
  for (let k = 0; k < 120; k++) {
    const r = 1.002 + 3.5 * random(), theta = random() * 2 * Math.PI;
    const p = polar(r, theta), s = sample(p, {c: [0, 0], maxIter: 500}), truth = exactUnitDiskDistance(p);
    assert.ok(s.escaped);
    assert.ok(s.koebeLo <= truth + 1e-9, `unit disc koebeLo ${s.koebeLo} > ${truth}`);
    assert.ok(s.koebeHi >= truth - 1e-9, `unit disc koebeHi ${s.koebeHi} < ${truth}`);
  }
  // c = -2: Chebyshev slit [-2, 2]
  for (let k = 0; k < 120; k++) {
    const x = -3.6 + 7.2 * random(), y = -2.2 + 4.4 * random();
    const truth = exactChebyshevDistance([x, y]);
    if (truth < 1e-3) continue;
    const s = sample([x, y], {c: [-2, 0], maxIter: 500});
    assert.ok(s.escaped);
    assert.ok(s.koebeLo <= truth + 1e-7, `Chebyshev koebeLo ${s.koebeLo} > ${truth} at (${x},${y})`);
    assert.ok(s.koebeHi >= truth - 1e-7, `Chebyshev koebeHi ${s.koebeHi} < ${truth} at (${x},${y})`);
  }
});

test('Chebyshev slit x > 2: exact hyperbolic identities prove textbook 1/2 G/|∇G| always overshoots while Koebe stays strictly below 1', () => {
  for (const x of [2.001, 2.05, 2.25, 2.5, 3.0, 4.0]) {
    const m = exactChebyshevMetrics(x);
    const s = sample([x, 0], {c: [-2, 0], maxIter: 600});
    near(s.G, m.G, 1e-7);
    near(s.de, m.de, 1e-6);
    near(s.koebeLo, m.koebeLo, 1e-6);
    near(m.halfRatio, (m.G / 2) / Math.tanh(m.G / 2), 1e-12);
    near(m.koebeRatio, ((1 + Math.exp(-m.G)) ** 2) / 4, 1e-12);
    assert.ok(m.halfRatio > 1, `half DE should exceed truth at x = ${x}, got ratio ${m.halfRatio}`);
    assert.ok(m.koebeRatio < 1 && m.koebeRatio > 0.25, `Koebe ratio out of (1/4, 1) at x = ${x}`);
  }
  // Check the exact numerical witness x = 2.5 (true dist = 0.5, G = ln 2):
  const at25 = exactChebyshevMetrics(2.5);
  near(at25.G, Math.LN2, 1e-12);
  near(at25.deHalf, 0.75 * Math.LN2, 1e-12); // ≈ 0.51986 > 0.5
  near(at25.koebeLo, 9 / 32, 1e-12);         // = 0.28125 ≤ 0.5
  assert.ok(at25.deHalf > 0.519 && at25.koebeLo === 0.28125);
});

test('2D sphere tracing: strict Koebe never penetrates [-2, 2], while raw/half overshoot on far tips and Cantor saddles', () => {
  const safe = sphereTrace2D([3.6, 0], [-1, 0], {c: [-2, 0], rule: 'koebe'});
  assert.ok(safe.hit && !safe.overshot, 'Koebe trace should converge safely without penetrating');
  near(safe.distance, 1.6, 5e-3);

  const raw = sphereTrace2D([3.6, 0], [-1, 0], {c: [-2, 0], rule: 'raw'});
  assert.ok(raw.overshot, 'raw G/|∇G| should overshoot in far field');

  // Disconnected Cantor dust c = 0.35 has critical saddle at z = 0 where ∇G = 0 -> blow-up!
  const saddle = sample([1e-5, 0], {c: [0.35, 0], maxIter: 400});
  assert.ok(saddle.escaped && saddle.de > 10, `expected saddle blow-up near z = 0 for Cantor dust, got de = ${saddle.de}`);
});

test('shade filter toggle distinguishes distance-estimated filaments from naive point sampling', () => {
  // Just outside the antenna c = -2 (zero area!): point sampling sees faint wash; DE filter draws ink edge.
  const s = sample([0.5, 0.002], {c: [-2, 0], maxIter: 400});
  assert.ok(s.escaped);
  const filtered = shade(s, 0.004, {filter: true});
  const raw = shade(s, 0.004, {filter: false});
  assert.ok(filtered[0] < raw[0] - 40, `filtered filament should be much darker than raw point sample: ${filtered} vs ${raw}`);
});

test('quaternion Jacobian J_q(h) = qh + hq has exact singular values {2|q|, 2|q|, 2|Re q|, 2|Re q|} and vanishes on Re q = 0', () => {
  const random = seededRandom(17);
  for (let k = 0; k < 40; k++) {
    const q = [4 * random() - 2, 4 * random() - 2, 4 * random() - 2, 4 * random() - 2];
    const J = quatJacobian4x4(q);
    // Compute M = J^T J and check tr(M), tr(M^2), and quadratic identity on tangent directions.
    const M = [0, 1, 2, 3].map(i => [0, 1, 2, 3].map(j => [0, 1, 2, 3].reduce((s, r) => s + J[r][i] * J[r][j], 0)));
    const sv = quatJacobianSingularValues(q);
    const traceM = M[0][0] + M[1][1] + M[2][2] + M[3][3];
    const expectedTrace = sv.reduce((s, v) => s + v * v, 0);
    near(traceM, expectedTrace, 1e-9);
    const frob2 = M.flat().reduce((s, v) => s + v * v, 0);
    const expectedFrob2 = sv.reduce((s, v) => s + v ** 4, 0);
    near(frob2, expectedFrob2, 1e-8);
    // Check action along q itself has stretch 2|q|
    const Jq = [0, 1, 2, 3].map(r => [0, 1, 2, 3].reduce((s, c) => s + J[r][c] * q[c], 0));
    near(Math.sqrt(qNorm2(Jq)), 2 * qNorm2(q), 1e-9);
  }
  // On the critical hyperplane Re(q) = 0, singular values drop to {2|q|, 2|q|, 0, 0}: rank 2!
  const pure = [0, 0.6, -0.5, 0.3];
  const svPure = quatJacobianSingularValues(pure);
  near(svPure[2], 0); near(svPure[3], 0);
  // Any pure quaternion orthogonal to pure lies in ker(J_pure)
  const orth = [0, 0.5, 0.6, 0]; // dot(pure, orth) = 0
  const sum = qMul(pure, orth).map((v, i) => v + qMul(orth, pure)[i]);
  near(qNorm2(sum), 0, 1e-12);
});

test('4D quaternion Julia sets are strictly SO(2)-invariant under inner automorphisms commuting with c', () => {
  const c = QUAT_DEFAULT_C;
  const random = seededRandom(99);
  for (let k = 0; k < 30; k++) {
    const q = [2.4 * random() - 1.2, 2.4 * random() - 1.2, 2.4 * random() - 1.2, 2.4 * random() - 1.2];
    const theta = random() * 2 * Math.PI;
    const rot = quatRotateAut(q, c, theta);
    near(qNorm2(rot), qNorm2(q), 1e-12);
    // Evaluate full 4D quaternion iteration directly on q and rot (sliceMode 0 takes [p0,p1,p2] + wSlice=p3)
    const d1 = quatJuliaSDF(q.slice(0, 3), c, q[3], 16, 0).d;
    const d2 = quatJuliaSDF(rot.slice(0, 3), c, rot[3], 16, 0).d;
    near(d1, d2, 1e-10);
  }
  assert.ok(quatJuliaDE([0.5, 0.5, 0.5], c, 0, 14) === 0 || quatJuliaDE([0.5, 0.5, 0.5], c, 0, 14) >= 0);
  assert.ok(quatJuliaDE([0.99, 0.99, 0.99], c, 0, 14) > 0.05);
});

test('bicomplex idempotent decomposition is a √2-similarity and yields a strict 4D lower bound for connected c₁, c₂', () => {
  const random = seededRandom(123);
  for (let k = 0; k < 40; k++) {
    const q = [2 * random() - 1, 2 * random() - 1, 2 * random() - 1, 2 * random() - 1];
    const [z1, z2] = bicomplexToIdempotent(q);
    near(z1[0] ** 2 + z1[1] ** 2 + z2[0] ** 2 + z2[1] ** 2, 2 * qNorm2(q), 1e-12);
  }
  // For c = [0, 0, 0, 0], c1 = c2 = 0 so K = D × D in idempotent coordinates!
  // Exact 4D distance from q to K is (1/√2) * hypot(max(0, |z1| - 1), max(0, |z2| - 1)).
  for (let k = 0; k < 50; k++) {
    const p = [3 * random() - 1.5, 3 * random() - 1.5, 3 * random() - 1.5], w = 1.6 * random() - 0.8;
    const [z1, z2] = bicomplexToIdempotent([...p, w]);
    const exact = Math.SQRT1_2 * Math.hypot(Math.max(0, Math.hypot(...z1) - 1), Math.max(0, Math.hypot(...z2) - 1));
    const est = bicomplexJuliaSDF(p, [0, 0, 0, 0], w, 24, 0).d;
    assert.ok(est <= exact + 1e-7, `bicomplex Koebe bound ${est} > exact ${exact}`);
    if (exact > 0.05) assert.ok(est > 0.1 * exact, `bound should be non-trivial: ${est} vs ${exact}`);
  }
});

test('Work SDF domains are 1-Lipschitz and Walk on Spheres recovers exact harmonic u(x,y) = (x+1)/2 without a mesh', () => {
  const random = seededRandom(77);
  for (const key of Object.keys(fieldDomains)) {
    const oracle = fieldDomains[key].sdf;
    // Check 1-Lipschitz bound |d(x) - d(y)| <= |x - y| on random nearby pairs inside the domain
    for (let k = 0; k < 80; k++) {
      const x = [1.4 * random() - 0.7, 1.4 * random() - 0.7];
      const ang = random() * 2 * Math.PI, h = 0.015;
      const y = [x[0] + h * Math.cos(ang), x[1] + h * Math.sin(ang)];
      const dx = oracle(x).d, dy = oracle(y).d;
      if (dx > 0 && dy > 0) assert.ok(Math.abs(dx - dy) <= h * 1.05 + 1e-6, `${key}: Lipschitz violated (${Math.abs(dx - dy)} > ${h})`);
    }
    // Sphere trace hits a boundary cleanly
    const probe = key === 'carpet' ? [0.45, 0.45] : key === 'julia' ? [0.7, 0.0] : [0.0, -0.55];
    const ray = sphereTraceField(key, probe, [1, 0.3]);
    assert.ok(ray.hit && ray.steps.length >= 2);
    // Cone soft shadow and porosity AO lie in [0, 1]
    const sh = softShadowField(key, probe, [0.8, 0.6]);
    const ao = porosityAOField(key, probe, [0, 1]);
    assert.ok(sh >= 0 && sh <= 1 && ao >= 0 && ao <= 1);
    // Walk on Spheres with linear harmonic boundary data g(x, y) = (x + 1)/2 must recover (probe[0] + 1)/2!
    const exactU = 0.5 * (probe[0] + 1);
    const est = wosEstimate(key, probe, 600, {seed: 2026, boundaryMode: 'linear'});
    assert.ok(Math.abs(est.mean - exactU) < 4 * est.stderr + 0.02, `${key}: WoS ${est.mean} vs exact ${exactU} (stderr ${est.stderr})`);
  }
});
