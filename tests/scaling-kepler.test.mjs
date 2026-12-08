import test from 'node:test';
import assert from 'node:assert/strict';
import {KS, GUESSES, TAU, potential, force, exponent, circularSpeed, circularPeriod, periodRatio, path, measuredPeriod, race, angleAfter,
  virialOrbit, sampleAt, averages, virialLimit, bounded, ORBIT} from '../memory-lab/scaling/engine-kepler.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const grid = (a, b, n) => Array.from({length: n + 1}, (_, i) => a + (b - a) * i / n);

test('the exponent 1 − k/2: Kepler 3/2, the spring 0, the force of constant size 1/2', () => {
  assert.deepEqual(KS.map(exponent), [1.5, .5, 0]);
  near(periodRatio(-1, 4), 8, 1e-15, 'T² ∝ r³'); near(periodRatio(-1, 2) ** 2, 8, 1e-14);
  assert.equal(periodRatio(2, 3.7), 1); near(periodRatio(1, 4), 2, 1e-15);
  // each guess is the law of one exponent: k = 2 − 2p; the guess λ (p = 1) belongs to k = 0, which is not in the figure
  assert.deepEqual(GUESSES.map(p => 2 - 2 * p), [2, 1, 0, -1]);
});

test('the potential r^k/k is homogeneous of degree k, and its force is its derivative', () => {
  for (const k of KS) for (const r of grid(.2, 3, 14)) {
    near(potential(k, 2.5 * r), 2.5 ** k * potential(k, r), 1e-12, `V(λr) = λ^k V(r), k=${k}`);
    near((potential(k, r + 1e-6) - potential(k, r - 1e-6)) / 2e-6, force(k, r), 1e-6, `V′ = r^(k−1), k=${k}`);
    // Euler's rule r V′(r) = k V(r)
    near(r * force(k, r), k * potential(k, r), 1e-12);
  }
});

test('circular orbits: v²/r equals the force, and T = 2π r^(1 − k/2); every k gives T = 2π at r = 1', () => {
  for (const k of KS) {
    near(circularPeriod(k, 1), TAU, 1e-15);
    for (const r of grid(.5, 4, 7)) {
      near(circularSpeed(k, r) ** 2 / r, force(k, r), 1e-12);
      near(circularPeriod(k, r), TAU * r ** exponent(k), 1e-12);
    }
  }
});

test('the measured period of a circular orbit agrees with the law to a few parts in 10⁸ (a numerical test)', () => {
  for (const k of KS) for (const r of [1, 1.1, 2, 3.3, 4]) {
    const m = measuredPeriod(k, r);
    near(m.period / circularPeriod(k, r), 1, 5e-8, `k=${k}, r=${r}`);
    assert.ok(m.radiusDrift < 1e-6, `the orbit stays round: k=${k}, r=${r}, drift ${m.radiusDrift}`);
    assert.ok(m.dt === TAU / 20000 && m.steps * m.dt >= m.period && (m.steps - 1) * m.dt < m.period, 'the same step for every radius, and the crossing in the last step');
  }
  let worst = 0;
  for (const k of KS) for (const lambda of grid(1.1, 4, 29)) {
    const r = race(k, lambda, 1.5);
    worst = Math.max(worst, Math.abs(r.measured / r.law - 1));
    near(r.guess, lambda ** 1.5, 1e-15);
  }
  assert.ok(worst < 5e-8 && worst > 0, `the worst relative error of the measured ratio is ${worst}`);
  // the six decimals of the reading agree with the law
  assert.equal(race(-1, 2).measured.toFixed(6), (2 ** 1.5).toFixed(6)); assert.equal(race(1, 3).measured.toFixed(6), Math.sqrt(3).toFixed(6));
  assert.equal(race(2, 3.5).measured.toFixed(6), '1.000000');
});

test('mechanical similarity: λ r(t/τ) with τ = λ^(1 − k/2) is again a solution', () => {
  for (const k of KS) for (const lambda of [.5, 2, 3]) {
    const tau = lambda ** exponent(k), s = .8, dt = TAU / 4000, n = 6000;
    const small = path(k, {x: 1, y: 0, vx: 0, vy: s}, dt, n);
    // the larger path starts at λ times the position, with λ/τ = λ^(k/2) times the velocity
    const v = s * lambda / tau;
    near(v, s * lambda ** (k / 2), 1e-12);
    // with a step of τ dt the method itself is exactly similar, up to rounding
    const big = path(k, {x: lambda, y: 0, vx: 0, vy: v}, tau * dt, n);
    for (let i = 0; i <= n; i += 500) { near(big[i][0], lambda * small[i][0], 1e-9 * lambda); near(big[i][1], lambda * small[i][1], 1e-9 * lambda); }
    // with a step four times finer, sample 4i: the agreement is to the accuracy of the method, so it is physics, not the method
    const fine = path(k, {x: lambda, y: 0, vx: 0, vy: v}, tau * dt / 4, 4 * n);
    for (let i = 0; i <= n; i += 500) near(Math.hypot(fine[4 * i][0] - lambda * small[i][0], fine[4 * i][1] - lambda * small[i][1]), 0, 2e-3 * lambda, `k=${k}, λ=${lambda}, i=${i}`);
  }
});

test('the angles of the race', () => {
  near(angleAfter(1, 1), TAU, 1e-15); near(angleAfter(2, 8), TAU / 4, 1e-15);
});

test('the virial orbit keeps its energy, and a circular start gives 2K = kV = 1 at every moment', () => {
  for (const k of KS) {
    const circle = virialOrbit(k, 1);
    for (let i = 0; i < circle.length; i += 400) { near(circle.twoK[i], 1, 1e-6); near(circle.kV[i], 1, 1e-6); }
    for (const s of [.5, .7, 1.2]) {
      const o = virialOrbit(k, s);
      near(o.energy, s * s / 2 + 1 / k, 1e-15);
      assert.ok(o.energyError < 1e-4, `k=${k}, s=${s}: energy error ${o.energyError}`);
      assert.equal(o.length, Math.round(ORBIT.tMax / ORBIT.dt) / ORBIT.every + 1);
      // the start speed is below the circular speed: the start is the farthest point
      if (s < 1) near(o.rMax, 1, 1e-12);
    }
  }
});

test('the identity ⟨2K⟩ − ⟨kV⟩ = (r·p(t) − r·p(0))/t holds along the computed orbit', () => {
  for (const k of KS) for (const s of [.5, .7, .9, 1.2]) {
    const o = virialOrbit(k, s);
    for (const laps of [.3, 1, 2.5, 10]) {
      const a = averages(o, sampleAt(o, laps * TAU));
      near(a.difference, a.remainder, 2e-4 * Math.max(1, virialLimit(k, o.energy)), `k=${k}, s=${s}, ${laps} laps`);
    }
  }
  assert.ok(Number.isNaN(averages(virialOrbit(1, .7), 0).twoK), 'no average at t = 0');
});

test('the averages approach the limit 2kE/(k + 2), and the remainder falls like 1/t', () => {
  for (const k of KS) for (const s of [.5, .7, .9, 1.2]) {
    const o = virialOrbit(k, s), limit = virialLimit(k, o.energy), end = averages(o, o.length - 1);
    // after ten laps only a few orbits have passed for gravity at s = 1.2, so the tolerance is 5 %
    near(end.twoK, limit, .05 * limit, `⟨2K⟩, k=${k}, s=${s}`); near(end.kV, limit, .05 * limit, `⟨kV⟩, k=${k}, s=${s}`);
    // |r·p| is bounded, so |difference| · t stays bounded
    let bound = 0; for (let i = 0; i < o.length; i++) bound = Math.max(bound, Math.abs(o.rp[i]));
    assert.ok(Math.abs(end.difference) <= bound / end.t + 1e-6);
  }
  // for gravity the orbit is an ellipse of semi-axis a = 1/(2 − s²) and period 2π a^(3/2): over whole periods the averages are exact
  for (const s of [.5, .7, 1.2]) {
    const o = virialOrbit(-1, s), a = 1 / (2 - s * s), T = TAU * a ** 1.5, limit = virialLimit(-1, o.energy);
    const n = Math.floor(o.t[o.length - 1] / T), i = Math.round(n * T / (ORBIT.dt * ORBIT.every)), d = o.t[i] - n * T;
    const avg = averages(o, i);
    near(avg.twoK, limit, 2e-3 * limit + Math.abs(d) * 20 / o.t[i], `gravity s=${s}, ${n} periods`); near(avg.kV, limit, 2e-3 * limit + Math.abs(d) * 20 / o.t[i]);
  }
  // the energy shares: spring ⟨K⟩ = ⟨V⟩ = E/2; gravity ⟨K⟩ = −E, ⟨V⟩ = 2E
  near(virialLimit(2, 1), 1, 1e-15); near(virialLimit(-1, -.5), 1, 1e-15); near(virialLimit(1, 1.5), 1, 1e-15);
});

test('which orbits stay bounded: for gravity, a start speed below √2', () => {
  assert.ok(bounded(-1, 1.41)); assert.ok(!bounded(-1, 1.42)); assert.ok(bounded(-1, 1.2));
  assert.ok(bounded(1, 5)); assert.ok(bounded(2, 5));
});

// ---- Additions for the article form of the chapter ----
import {logSlope, RADII, track, positionAt, similarity, SIMILAR} from '../memory-lab/scaling/engine-kepler.mjs';

test('the least-squares slope on log–log axes recovers the exponent of a power law', () => {
  near(logSlope([1, 2, 4, 8], [3, 3 * 2 ** 1.5, 3 * 8, 3 * 8 ** 1.5]), 1.5, 1e-12);
  near(logSlope([.5, 1, 3], [7, 7, 7]), 0, 1e-15);
  assert.equal(RADII.length, 9); near(RADII[0], .25, 1e-15); near(RADII[4], 1, 1e-15); near(RADII[8], 4, 1e-15);
});

test('the periods measured on the nine radii give the slope 1 − k/2 to five decimals', () => {
  for (const k of [-1.5, -1, 0, 1, 2, 3]) {
    const T = RADII.map(r => measuredPeriod(k, r).period);
    near(logSlope(RADII, T), exponent(k), 1e-5, `k=${k}`);
  }
});

test('a track and its interpolation agree with the path of the same steps', () => {
  const start = {x: 1, y: 0, vx: 0, vy: .8}, dt = TAU / 4000, tr = track(-1, start, dt, 800), p = path(-1, start, dt, 800);
  for (const i of [0, 1, 400, 800]) { near(tr.x[i], p[i][0], 0); near(tr.y[i], p[i][1], 0); }
  const [x, y] = positionAt(tr, 100.5 * dt);
  near(x, (tr.x[100] + tr.x[101]) / 2, 1e-15); near(y, (tr.y[100] + tr.y[101]) / 2, 1e-15);
});

test('λ·r(t/τ) matches a separate run from the scaled start; a wrong clock does not', () => {
  for (const k of KS) for (const lambda of [.5, 2, 3]) {
    const s = similarity(k, lambda);
    near(s.tau, lambda ** (1 - k / 2), 1e-15);
    assert.ok(s.gap < 3e-4, `k=${k}, λ=${lambda}: gap ${s.gap}`);
    near(s.window, SIMILAR.laps * TAU * Math.max(1, s.tau), 1e-12);
    if (k !== 2) {
      // the clock τ = λ (the guess "T grows like r") breaks the match unless the law gives it
      const wrong = similarity(k, lambda, {tau: lambda});
      assert.ok(wrong.gap > .05, `k=${k}, λ=${lambda}: wrong clock gap ${wrong.gap}`);
    }
  }
});
