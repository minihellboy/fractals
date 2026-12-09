import test from 'node:test';
import assert from 'node:assert/strict';
import {T0, soundSpeed, molarWater, relaxation, absorption, classical, HALL, WALL, HALL_AIR, DRY_AIR, BANDS, T_MAX,
  imageSource, paths, foldedPath, echogram, compare, lastArrival} from '../memory-lab/scaling/engine-hall.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const rel = (x, y, tol, what = '') => assert.ok(Math.abs(x / y - 1) <= tol, `${what} ${x} is not within ${tol * 100} % of ${y}`);
// the exact midband frequency of the one-third-octave band k (ISO 9613-1, equation 6, with b = 1/3)
const midband = k => 1000 * 10 ** (k / 10);

test('the attenuation coefficient agrees with table 1 of ISO 9613-1 (values in dB/km, rounded to 3 digits)', () => {
  // [temperature °C, relative humidity %, band index k, table value]
  const table = [[10, 50, 0, 4.26], [10, 10, 0, 21.6], [10, 50, 6, 46.7], [10, 50, 10, 220], [10, 10, 10, 75.9],
    [10, 50, -9, .486], [10, 30, -3, 2.28], [10, 80, 3, 8.76], [10, 100, 10, 128], [10, 20, 9, 154],
    [-20, 50, 0, 9.14], [-20, 10, 6, 3.86], [-20, 100, 10, 47.0], [-15, 60, 7, 34.1], [-10, 50, -13, .131]];
  for (const [t, rh, k, value] of table)
    rel(absorption(midband(k), {rh, T: 273.15 + t}) * 1000, value, .006, `T=${t} °C, ${rh} %, ${midband(k).toFixed(0)} Hz`);
});

test('the parts of the formula: classical absorption ∝ f², relaxation frequencies, water vapour', () => {
  near(soundSpeed(), 343.2, 1e-12); near(soundSpeed(T0 + 30), 343.2 * Math.sqrt((T0 + 30) / T0), 1e-12);
  for (const f of [1e3, 1e4, 1e5]) { near(classical(2 * f) / classical(f), 4, 1e-12); assert.ok(classical(f) < absorption(f, DRY_AIR)); }
  // at 20 °C and 50 % the oxygen relaxation lies near 35 kHz; in air dried to 2 % near 0.3 kHz
  const wet = molarWater(50), dry = molarWater(2);
  near(wet, 1.153, 1e-3); near(dry / wet, 2 / 50, 1e-12);
  near(relaxation(wet).fO / 1000, 35.4, .1); near(relaxation(dry).fO, 306, 1);
  // with no water vapour the oxygen relaxation falls to 24 Hz and the nitrogen relaxation to 9 Hz
  near(relaxation(0).fO, 24, 1e-12); near(relaxation(0).fN, 9, 1e-12);
  // absorption grows with frequency in every air of the figure
  for (const air of [HALL_AIR, DRY_AIR]) for (let f = 100; f < 2e5; f *= 1.3) assert.ok(absorption(f * 1.3, air) > absorption(f, air));
});

test('image sources: mirror steps in the walls, and the folded path has the length of the straight line', () => {
  const {Lx, Ly, source: [x, y], listener} = HALL;
  assert.deepEqual(imageSource(0, 0), [x, y]);
  assert.deepEqual(imageSource(-1, 0), [-x, y]); assert.deepEqual(imageSource(1, 0), [2 * Lx - x, y]);
  assert.deepEqual(imageSource(0, -1), [x, -y]); assert.deepEqual(imageSource(0, 1), [x, 2 * Ly - y]);
  assert.deepEqual(imageSource(2, -2), [2 * Lx + x, -2 * Ly + y]);
  const list = paths(soundSpeed() * T_MAX);
  near(list[0].d, Math.hypot(18, 7), 1e-12, 'the direct path'); near(list[1].d, Math.hypot(18, 23), 1e-12, 'the reflection from y = 24');
  for (const p of list) {
    const pts = foldedPath(p), len = pts.slice(1).reduce((s, q, i) => s + Math.hypot(q[0] - pts[i][0], q[1] - pts[i][1]), 0);
    near(len, p.d, 1e-9, `length of path (${p.i}, ${p.j})`);
    assert.equal(pts.length, p.bounces + 2, `one corner for each reflection of (${p.i}, ${p.j})`);
    assert.deepEqual(pts[0], HALL.source); assert.deepEqual(pts.at(-1), listener);
    for (const [a, b] of pts) assert.ok(a >= -1e-9 && a <= Lx + 1e-9 && b >= -1e-9 && b <= Ly + 1e-9, 'the path stays in the room');
    // the law of reflection at each corner: the angle of incidence equals the angle of reflection
    for (let k = 1; k < pts.length - 1; k++) {
      const [p0, p1, p2] = [pts[k - 1], pts[k], pts[k + 1]], onX = Math.abs(p1[0]) < 1e-9 || Math.abs(p1[0] - Lx) < 1e-9;
      const u = [p1[0] - p0[0], p1[1] - p0[1]], v = [p2[0] - p1[0], p2[1] - p1[1]];
      if (onX) { near(u[0] / Math.hypot(...u), -v[0] / Math.hypot(...v), 1e-9); near(u[1] / Math.hypot(...u), v[1] / Math.hypot(...v), 1e-9); }
      else { near(u[1] / Math.hypot(...u), -v[1] / Math.hypot(...v), 1e-9); near(u[0] / Math.hypot(...u), v[0] / Math.hypot(...v), 1e-9); }
    }
  }
  // every path up to 137 m is found, once
  assert.equal(new Set(list.map(p => `${p.i},${p.j}`)).size, list.length);
  assert.equal(list.length, 72);
});

test('the scale model: times scale with s, levels from spreading and walls do not change', () => {
  for (const n of [2, 8, 10, 20, 50]) {
    const c = compare({n, f: 1000, air: 'ideal'});
    near(c.s, 1 / n, 1e-15); near(c.fm, 1000 * n, 1e-9); near(c.model.lambda * n, c.hall.lambda, 1e-12, 'λ′ = sλ');
    near(c.model.length / c.model.lambda, HALL.Lx / c.hall.lambda, 1e-9, 'the same number of wavelengths');
    c.hall.arrivals.forEach((a, i) => {
      const b = c.model.arrivals[i];
      assert.equal(a.i, b.i); near(b.t, a.t / n, 1e-15, 't′ = st'); near(b.level, a.level, 1e-9, `level with the corrected air at n = ${n}`);
    });
    // the correction is exactly the rule m′(f/s) = m(f)/s
    near(c.model.m, absorption(1000) * n, 1e-12); near(c.needed, absorption(1000) * n, 1e-12);
  }
  // the direct sound, and a level by hand: 20 log of the distance ratio, 10 log 0.8 per wall, and the loss in air
  const h = echogram({f: 2000});
  near(h.arrivals[0].t, Math.hypot(18, 7) / 343.2, 1e-15); near(h.arrivals[0].t * 1000, 56.27, .01);
  const a = h.arrivals[3], m = absorption(2000);
  near(a.level, -20 * Math.log10(a.d / h.arrivals[0].d) + 10 * a.bounces * Math.log10(WALL) - m * a.d, 1e-12);
  assert.equal(lastArrival(h.arrivals, 0), -1); assert.equal(lastArrival(h.arrivals, .0563), 0); assert.equal(lastArrival(h.arrivals, T_MAX), h.arrivals.length - 1);
  assert.equal(lastArrival(compare({n: 10}).model.arrivals, .0563, .1), 0, 'model times are compared at 1/n');
});

test('the numbers quoted in the text', () => {
  const c = compare({n: 10, f: 2000, air: 'room'}), last = c.hall.arrivals.length - 1;
  near(absorption(2000), .0099, 5e-5, 'hall air at 2 kHz'); near(c.needed, .099, 5e-4, 'needed at 20 kHz'); near(c.model.m, .52, .005, 'room air at 20 kHz');
  assert.ok(c.model.m / c.needed > 5, 'more than five times too much');
  near(c.hall.arrivals[last].d, 137, .5, 'the longest path'); near(c.hall.arrivals[last].air, 1.35, .005); near(c.model.arrivals[last].air, 7.2, .05);
  near(c.model.arrivals[last].level - c.hall.arrivals[last].level, -5.8, .05, 'about 5.8 dB too weak');
  // classical absorption is n² times larger at n f, the rule asks for n times: at 4 kHz and 1 : 50
  near(classical(4000 * 50), 6.4, .05); near(absorption(4000) * 50, 1.5, .05);
  for (const f of BANDS) near(classical(50 * f) / classical(f), 2500, 1e-9);
  // dried air at 2 % comes close to the rule at 1 : 10 for the upper bands, and room air does not
  for (const f of [500, 1000, 2000, 4000]) {
    const ratio = absorption(10 * f, DRY_AIR) / (10 * absorption(f));
    assert.ok(ratio > .65 && ratio < 1, `dried air at ${f} Hz: ${ratio}`);
    assert.ok(absorption(10 * f) / (10 * absorption(f)) > 1.5, `room air at ${f} Hz`);
  }
  // without scaling the frequency the arrival times still scale, but the room is 1/n as many wavelengths long
  const u = compare({n: 10, f: 2000, scaleFrequency: false});
  near(u.fm, 2000, 0); near(HALL.Lx / u.hall.lambda, 209.8, .05); near(u.model.length / u.model.lambda, 20.98, .005);
  u.hall.arrivals.forEach((a, i) => near(u.model.arrivals[i].t, a.t / 10, 1e-15));
  // the correction aims at the hall's echogram also when the frequency is not scaled
  const v = compare({n: 10, f: 500, scaleFrequency: false, air: 'ideal'});
  near(v.needed, absorption(500) * 10, 1e-15); v.hall.arrivals.forEach((a, i) => near(v.model.arrivals[i].level, a.level, 1e-9));
});

test('a law that keeps its form under every change of unit is a power law (numerical check of the argument)', () => {
  // F(λx) = g(λ)F(x) holds for F = C x^a with g(λ) = λ^a, and fails for an exponential or a log-periodic factor at a generic λ
  const g = (F, lam, x) => F(lam * x) / F(x);
  const power = x => 3 * x ** 1.7, exp = x => Math.exp(-x), logp = x => x * (2 + Math.cos(2 * Math.PI * Math.log(x) / Math.log(3)));
  for (const lam of [.5, 2, 7.3]) for (const x of [.3, 1, 4]) near(g(power, lam, x), lam ** 1.7, 1e-12);
  assert.ok(Math.abs(g(exp, 2, 1) - g(exp, 2, 3)) > .1, 'an exponential is not scale invariant');
  near(g(logp, 3, .7), g(logp, 3, 2.2), 1e-12, 'the log-periodic law keeps its form for λ = 3');
  assert.ok(Math.abs(g(logp, 2, .7) - g(logp, 2, 2.2)) > .1, 'but not for λ = 2');
});

test('the wave picture: the model field at (s x, s y, s t) with the frequency f/s is the hall field at (x, y, t)', async () => {
  const {scaledHall, burst, imageList, field, wavelengths, groups, LAWS, unitMismatch} = await import('../memory-lab/scaling/engine-hall.mjs');
  const room = scaledHall(.1);
  near(room.Lx, 3.6, 1e-12); near(room.Ly, 2.4, 1e-12); near(room.source[0], .7, 1e-12); near(room.listener[1], 1.6, 1e-12);
  near(burst(0, 125), 0, 1e-15); assert.ok(Math.abs(burst(1 / 500, 125)) > .5); assert.ok(Math.abs(burst(.05, 125)) < 1e-6, 'the burst is short');
  assert.equal(imageList(1, 3).length, 25); assert.equal(imageList(1, 1).length, 5);
  for (const s of [.5, .1, .02]) for (const [x, y, t] of [[10, 5, .03], [30, 20, .08], [18, 12, .15], [3, 21, .11]]) {
    const hall = field(x, y, t, {scale: 1, f: 125}), model = field(s * x, s * y, s * t, {scale: s, f: 125 / s});
    near(model, hall, 1e-9, `field at s = ${s}`);
    near(field(s * x, s * y, s * t, {scale: s, f: 125 / s, cut: 3}), field(x, y, t, {f: 125, cut: 3}), 1e-9, 'with the cut');
    near(field(x, y, t, {f: 125, cut: 3}), hall, .01, 'the cut changes little');
  }
  // without scaling the frequency the field differs
  let gap = 0;
  for (let x = 1; x < 36; x += 2) for (let y = 1; y < 24; y += 2) gap = Math.max(gap, Math.abs(field(x / 10, y / 10, .004, {scale: .1, f: 125}) - field(x, y, .04, {f: 125})));
  assert.ok(gap > .3, `the fields differ by ${gap}`);
  near(wavelengths(125), 36 * 125 / 343.2, 1e-12); near(wavelengths(1250, .1), wavelengths(125), 1e-12); near(wavelengths(125, .1), 1.311, 1e-3);
  // the numbers without units at 1 : 10 and 2 kHz: the same waves, and room air takes five times too much per room length
  const h = groups({f: 2000, t: .0563}), m = groups({scale: .1, f: 20000, t: .00563}), id = groups({scale: .1, f: 20000, air: 'ideal', idealFor: {f: 2000, air: HALL_AIR}});
  near(h.time, m.time, 1e-12); near(h.waves, m.waves, 1e-9); near(h.waves, 209.8, .05);
  near(h.air, .357, .002); near(m.air, 1.89, .005); near(id.air, h.air, 1e-12);
  // only a power law keeps its form for every change of unit
  for (const k of [.25, .5, 2, 4]) near(unitMismatch(LAWS.power, k), 0, 1e-12);
  assert.ok(unitMismatch(LAWS.exponential, 2) > 1, 'an exponential does not');
  near(unitMismatch(LAWS.wiggle, 3), 0, 1e-12); near(unitMismatch(LAWS.wiggle, 1 / 3), 0, 1e-12);
  assert.ok(unitMismatch(LAWS.wiggle, 2) > .1, 'the wiggly law keeps its form for k = 3 only (and its powers)');
});

test('audible clap impulse response: ideal matches hall, room air damps highs, dried air restores them', async () => {
  const {clapResponse, AUDIO_BANDS} = await import('../memory-lab/scaling/engine-hall.mjs');
  const hall = clapResponse({scale: 1, air: 'room', stretch: 1, rate: 22050});
  const ideal = clapResponse({scale: .1, air: 'ideal', stretch: 10, rate: 22050});
  const room = clapResponse({scale: .1, air: 'room', stretch: 10, rate: 22050});
  const dry = clapResponse({scale: .1, air: 'dry', stretch: 10, rate: 22050});
  assert.equal(hall.bandEnergy.length, AUDIO_BANDS.length);
  for (let b = 0; b < AUDIO_BANDS.length; b++) near(ideal.bandEnergy[b], hall.bandEnergy[b], 1e-12 * hall.bandEnergy[b], `ideal band ${AUDIO_BANDS[b]} Hz`);
  // at 4 kHz (index 5) and 8 kHz (index 6), room air in the 1:10 model damps far more than the hall; dried air is much closer
  assert.ok(room.bandEnergy[5] < .7 * hall.bandEnergy[5], '4 kHz damped in humid model');
  assert.ok(dry.bandEnergy[5] > room.bandEnergy[5] * 1.3, 'dried air restores 4 kHz energy');
  assert.ok(hall.samples.every(Number.isFinite) && room.samples.every(Number.isFinite));
});
