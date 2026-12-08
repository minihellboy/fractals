// Browser check of the chapter "Shrink a concert hall": every control and every value in the text drives its figure,
// and the readings agree with the engine.
import {HALL, BANDS, HALL_AIR, DRY_AIR, absorption, classical, compare, paths, soundSpeed, wavelengths, groups, LAWS, unitMismatch} from '../../memory-lab/scaling/engine-hall.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const setIn = async (fig, label) => { await page.locator(`#hall button.set[data-for="${fig}"]`, {hasText: label}).first().click(); await pause(80); };
  const pressed = fig => page.locator(`#${fig} .fig-buttons button[aria-pressed="true"]`).textContent();
  const minus = s => s.replace(/-/g, '−');
  const c = soundSpeed();

  // 1. The hall and its model side by side.
  await visit('#hall-twin');
  assert.equal(await out('hall-twin', 1), '1.25 kHz = 10 × 125 Hz');
  assert.equal(await out('hall-twin', 2), `${wavelengths(125).toFixed(1)} · ${wavelengths(1250, .1).toFixed(1)}`);
  assert.equal(await out('hall-twin', 2), '13.1 · 13.1', 'the same number of wavelengths');
  assert.equal(await out('hall-twin', 3), '1/10');
  assert.ok(await ink('#hall-twin canvas') > 20000, 'the two rooms are drawn');
  await setIn('hall-twin', '1 : 2'); assert.equal(await out('hall-twin', 1), '250 Hz = 2 × 125 Hz'); assert.equal(await out('hall-twin', 3), '1/2');
  await setIn('hall-twin', '1 : 50'); assert.equal(await out('hall-twin', 1), '6.25 kHz = 50 × 125 Hz'); assert.equal(await out('hall-twin', 2), '13.1 · 13.1');
  await setIn('hall-twin', '1 : 10');
  const scaled = await picture('#hall-twin canvas');
  await setIn('hall-twin', 'Keep the frequency');
  assert.equal(await out('hall-twin', 1), '125 Hz, not scaled');
  assert.equal(await out('hall-twin', 2), `13.1 · ${wavelengths(125, .1).toFixed(1)}`); assert.equal(await out('hall-twin', 2), '13.1 · 1.3');
  assert.match(await pressed('hall-twin'), /keep/);
  assert.notEqual(await picture('#hall-twin canvas'), scaled, 'without scaling the frequency the model looks different');
  await page.locator('#hall-twin .fig-buttons button', {hasText: 'scale the frequency'}).click(); await pause(60);
  assert.equal(await out('hall-twin', 2), '13.1 · 13.1');
  await page.locator('#hall-twin input[type=range]').fill('20'); await pause(60);
  assert.equal(await out('hall-twin', 3), '1/20'); assert.equal(await out('hall-twin', 1), '2.5 kHz = 20 × 125 Hz');

  // 2. Image sources: the echoes that have arrived by the time t.
  await visit('#hall-mirror');
  const seen = (order, t) => paths(1e3).filter(p => Math.abs(p.i) <= 1 && Math.abs(p.j) <= 1 && p.bounces <= order);
  const got = (order, t) => { const list = seen(order), done = list.filter(p => p.d <= c * t); return [`${done.length} of ${list.length}`, done.at(-1)]; };
  const lastText = p => p ? `d = ${p.d.toFixed(1)} m, at d/c = ${(p.d / c * 1000).toFixed(1)} ms` : 'none yet';
  let [g, last] = got(1, .1);
  assert.equal(await out('hall-mirror', 1), g); assert.equal(g, '4 of 5'); assert.equal(await out('hall-mirror', 2), lastText(last));
  for (const [label, order, t, expect] of [['the direct path', 0, .06, '1 of 1'], ['one wall', 1, .12, '5 of 5'], ['two walls', 2, .18, '9 of 9']]) {
    await setIn('hall-mirror', label);
    [g, last] = got(order, t);
    assert.equal(await out('hall-mirror', 1), expect); assert.equal(g, expect); assert.equal(await out('hall-mirror', 2), lastText(last));
  }
  await page.locator('#hall-mirror input[type=range]').fill('40'); await pause(60);
  assert.equal(await out('hall-mirror', 1), '0 of 9'); assert.equal(await out('hall-mirror', 2), 'none yet');
  await page.locator('#hall-mirror .fig-buttons button', {hasText: '+ 1 wall'}).click(); await pause(60);
  assert.equal(await out('hall-mirror', 1), '0 of 5');
  assert.ok(await ink('#hall-mirror canvas') > 3000, 'the plan is drawn');

  // 3. The echograms on one clock: the stretch k = 1/s puts the model's last echo on the hall's.
  await visit('#hall-echo');
  const c10 = compare({n: 10, f: 2000, air: 'ideal'}), tm = c10.model.arrivals.at(-1).t, th = c10.hall.arrivals.at(-1).t;
  const ms = (t, d) => `${(t * 1000).toFixed(d)} ms`;
  assert.equal(await out('hall-echo', 2), ms(th, 0)); assert.equal(await out('hall-echo', 2), '399 ms');
  assert.equal(await out('hall-echo', 1), `${ms(tm, 1)} × 10.0 = ${ms(tm * 10, 0)}`, 'under reduced motion the stretch ends at 1/s');
  await setIn('hall-echo', '1'); assert.equal(await out('hall-echo', 1), `${ms(tm, 1)} × 1.00 = ${ms(tm, 0)}`);
  await setIn('hall-echo', '3'); assert.equal(await out('hall-echo', 1), `${ms(tm, 1)} × 3.00 = ${ms(tm * 3, 0)}`);
  await setIn('hall-echo', '10'); assert.equal(await out('hall-echo', 1), `${ms(tm, 1)} × 10.0 = ${ms(th, 0)}`);
  await page.locator('#hall-echo input[type=range]').first().fill('20'); await pause(60);
  const tm20 = compare({n: 20, f: 2000, air: 'ideal'}).model.arrivals.at(-1).t;
  assert.equal(await out('hall-echo', 1), `${ms(tm20, 1)} × 20.0 = ${ms(th, 0)}`, 'the stretch follows the scale');
  await page.locator('#hall-echo input[type=range]').nth(1).fill('0'); await pause(60);
  assert.equal(await out('hall-echo', 1), `${ms(tm20, 1)} × 1.00 = ${ms(tm20, 0)}`);
  assert.ok(await ink('#hall-echo canvas') > 3000);

  // 4. The air: what the model needs against what its air gives.
  await visit('#hall-air');
  const pm = m => m >= .1 ? m.toFixed(2) : m.toPrecision(2);
  const airOf = {room: f => absorption(f, HALL_AIR), dry: f => absorption(f, DRY_AIR), still: f => classical(f)};
  const airCheck = async (n, f, air, fText) => {
    const need = absorption(f, HALL_AIR) * n, have = airOf[air](n * f);
    assert.equal(await out('hall-air', 1), `${pm(need)} dB/m at ${fText}`);
    assert.equal(await out('hall-air', 2), `${pm(have)} dB/m`);
    assert.equal(await out('hall-air', 3), `× ${(have / need).toFixed(2)}`);
  };
  await airCheck(10, 2000, 'room', '20 kHz');
  assert.equal(await out('hall-air', 1), '0.099 dB/m at 20 kHz'); assert.equal(await out('hall-air', 2), '0.52 dB/m');
  await setIn('hall-air', 'dried air'); await airCheck(10, 2000, 'dry', '20 kHz'); assert.equal(await pressed('hall-air'), 'dried air');
  await setIn('hall-air', 'no relaxation at 1 : 50'); await airCheck(50, 4000, 'still', '200 kHz');
  assert.equal(await out('hall-air', 1), '1.48 dB/m at 200 kHz');
  assert.ok(Math.abs(classical(200000) - 6.4) < .05 && await out('hall-air', 2) === '6.39 dB/m', 'the classical part alone at 200 kHz');
  await setIn('hall-air', 'room air');
  await page.locator('#hall-air input[type=range]').nth(0).fill('20'); await pause(40);
  await page.locator('#hall-air input[type=range]').nth(1).fill('2'); await pause(40);
  await airCheck(20, BANDS[2], 'room', '10 kHz');
  await page.locator('#hall-air .fig-buttons button', {hasText: 'no relaxation'}).click(); await pause(40);
  await airCheck(20, BANDS[2], 'still', '10 kHz');
  assert.ok(await ink('#hall-air canvas') > 3000);

  // 5. Dried air and nitrogen: the last echo against the hall's.
  await visit('#hall-dry');
  const gapOf = (n, air) => { const r = compare({n, f: 2000, air}), i = r.hall.arrivals.length - 1; return [minus((Math.round((r.model.arrivals[i].level - r.hall.arrivals[i].level) * 10) / 10 || 0).toFixed(1)) + ' dB', `${r.hall.arrivals[i].air.toFixed(2)} dB · ${r.model.arrivals[i].air.toFixed(2)} dB`]; };
  let [gap, loss] = gapOf(10, 'room');
  assert.equal(await out('hall-dry', 1), gap); assert.equal(gap, '−5.8 dB'); assert.equal(await out('hall-dry', 2), loss);
  for (const [label, air] of [['dried air', 'dry'], ['corrected', 'ideal'], ['room air', 'room']]) {
    await setIn('hall-dry', label); [gap, loss] = gapOf(10, air);
    assert.equal(await out('hall-dry', 1), gap); assert.equal(await out('hall-dry', 2), loss);
  }
  await page.locator('#hall-dry input[type=range]').fill('50'); await pause(40);
  assert.equal(await out('hall-dry', 1), gapOf(50, 'room')[0]);
  await page.locator('#hall-dry .fig-buttons button', {hasText: 'corrected'}).click(); await pause(40);
  assert.equal(await out('hall-dry', 1), '0.0 dB');

  // 6. The table of numbers without units agrees with the engine.
  const hg = groups({f: 2000, t: c10.hall.arrivals[0].t}), mg = groups({scale: .1, f: 20000, t: c10.model.arrivals[0].t});
  const cells = await page.locator('#hall-groups tbody td').allTextContents();
  assert.deepEqual(cells, [hg.time.toFixed(3), mg.time.toFixed(3), hg.waves.toFixed(1), mg.waves.toFixed(1), hg.air.toFixed(2), mg.air.toFixed(2)]);

  // 7. Laws under a change of unit.
  await visit('#hall-form');
  assert.equal(await out('hall-form', 1), (2 ** 1.5).toFixed(3)); assert.equal(await out('hall-form', 2), '0.000 decades: same form');
  for (const [label, law, k] of [['an exponential', 'exponential', 2], ['a wave, k = 3', 'wiggle', 3], ['a wave, k = 2', 'wiggle', 2], ['a power law', 'power', 2]]) {
    await setIn('hall-form', label);
    const gapK = unitMismatch(LAWS[law], k);
    assert.equal(await out('hall-form', 2), gapK < 5e-4 ? '0.000 decades: same form' : `${gapK.toFixed(3)} decades`, `${law}, k = ${k}`);
    assert.equal(await out('hall-form', 1), (LAWS[law](k) / LAWS[law](1)).toFixed(3));
  }
  await page.locator('#hall-form .fig-buttons button', {hasText: 'power law × wave'}).click(); await pause(40);
  await page.locator('#hall-form input[type=range]').fill(String(Math.log(3) / Math.log(4))); await pause(40);
  assert.equal(await out('hall-form', 2), '0.000 decades: same form', 'the wave keeps its form for k = 3');
  await page.locator('#hall-form input[type=range]').fill('0.5'); await pause(40);
  assert.equal(await out('hall-form', 2), `${unitMismatch(LAWS.wiggle, 2).toFixed(3)} decades`);
  await page.locator('#hall-form .fig-buttons button', {hasText: 'exponential'}).click(); await pause(40);
  assert.notEqual(await out('hall-form', 2), '0.000 decades: same form');

  // 8. A symbol in a formula lights the figure that shows it.
  await visit('#hall-air');
  const before = await picture('#hall-air canvas');
  await page.locator('#hall .display-math [data-hl="need"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#hall-air canvas'), before, 'pointing at m′ lights the curve of the need');
  assert.ok(await page.locator('#hall [data-hl="need"].is-lit').count() > 0);
  await page.mouse.move(2, 2); await pause(40);

  // 9. The derivations open.
  for (const d of await page.locator('#hall details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
  assert.equal(HALL.Lx, 36);
}
