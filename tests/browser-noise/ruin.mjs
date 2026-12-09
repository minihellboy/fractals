// Browser check of the chapter "A walk hits a wall": every control and every value in the text once, and the readings
// against the engine. The walks come from fixed seeds, so the numbers repeat. The harness runs with reduced motion,
// so every animation jumps to its end.
import {sampleWalks, ruinExact, passesTo, maxError, afterPasses, runDurations, durationExact, WALKS, DURATIONS, ITERATION, BIAS} from '../../memory-lab/noise/engine-ruin.mjs';

export async function check({page, assert, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, set) => page.locator(`#ruin button.set[data-for="${fig}"][data-set='${set}']`).click();
  const done = fig => page.waitForFunction(id => document.getElementById(id).dataset.done === 'true', fig, {timeout: 20000});
  const pressed = fig => page.locator(`#${fig} .fig-buttons button[aria-pressed="true"]`).getAttribute('data-value');

  // the walks: the count at 0 against the engine, the fraction, and the exact u_k
  await visit('#ruin-walks');
  const walks = async (k, seed, what) => {
    await done('ruin-walks');
    const s = sampleWalks(k, WALKS.N, WALKS.p, WALKS.count, seed);
    assert.equal(await out('ruin-walks', 0), `${s.ruined} of ${WALKS.count}`, `${what}: walks that ended at 0`);
    near(await num('ruin-walks', 1), s.fraction, 5e-4, `${what}: fraction`);
    near(await num('ruin-walks', 2), ruinExact(k, WALKS.N, WALKS.p), 5e-4, `${what}: exact u_k`);
  };
  await walks(13, 1, 'first view');
  assert.equal(await out('ruin-walks', 0), '142 of 200', 'the text: 142 of 200 from k = 13, seed 1');
  assert.ok(await ink('#ruin-walks canvas') > 20000, 'the walks are drawn');
  for (const k of [24, 40, 13]) { await setButton('ruin-walks', `{"k":${k}}`); await pause(60); await walks(k, 1, `k = ${k}`); }
  await page.locator('#ruin-walks .fig-step', {hasText: 'New sample'}).click(); await pause(60);
  await walks(13, 2, 'seed 2');
  await page.locator('#ruin-walks input[type=range]').fill('30'); await pause(60);
  await walks(30, 2, 'k = 30 from the slider');
  let before = await picture('#ruin-walks canvas');
  await page.locator('#ruin [data-hl="k"]').first().hover(); await pause(60);
  assert.ok(await picture('#ruin-walks canvas') !== before, 'pointing at k lights the walks');
  await page.mouse.move(5, 5); await pause(40);
  before = await picture('#ruin-walks canvas');
  await page.locator('#ruin [data-hl="N"]').first().hover(); await pause(60);
  assert.ok(await picture('#ruin-walks canvas') !== before, 'pointing at the walls lights them');
  await page.mouse.move(5, 5); await pause(40);

  // value iteration: it stops at the first pass with an error below 0.0001
  await visit('#ruin-iterate');
  const iterate = async (p, what) => {
    await done('ruin-iterate');
    const n = passesTo(ITERATION.N, p, ITERATION.tol);
    assert.equal(await num('ruin-iterate', 0), n, `${what}: passes`);
    const e = maxError(afterPasses(ITERATION.N, p, n), p);
    const [m, x] = (await out('ruin-iterate', 1)).split(' · 10⁻');
    const shown = Number(m) * 10 ** -Number([...x].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'.indexOf(c)).join(''));
    assert.ok(shown < ITERATION.tol, `${what}: the error shown is below 0.0001`);
    near(shown, e, 1e-3 * e, `${what}: largest error`);
    assert.equal(await pressed('ruin-iterate'), String(p));
  };
  await iterate(.5, 'first view');
  assert.equal(await num('ruin-iterate', 0), 2032, 'the text: 2,032 passes');
  for (const p of [.49, .47, .5]) { await setButton('ruin-iterate', `{"p":${p}}`); await pause(60); await iterate(p, `p = ${p} from the text`); }
  for (const p of [.47, .49]) { await page.locator(`#ruin-iterate .fig-buttons button[data-value="${p}"]`).click(); await pause(60); await iterate(p, `p = ${p} from the buttons`); }
  await page.locator('#ruin-iterate .fig-step', {hasText: 'Run again'}).click(); await pause(60);
  await iterate(.49, 'run again');
  before = await picture('#ruin-iterate canvas');
  await page.locator('#ruin [data-hl="e"]').first().hover(); await pause(60);
  assert.ok(await picture('#ruin-iterate canvas') !== before, 'pointing at the error lights it');
  await page.mouse.move(5, 5); await pause(40);

  // the small multiples: the value at equal money
  const heads = {'ruin-bias-50': '0.500', 'ruin-bias-49': '0.982', 'ruin-bias-45': '1 − 1.9 · 10⁻⁹'};
  for (const [id, want] of Object.entries(heads)) {
    await visit(`#${id}`);
    assert.equal(await page.locator(`#${id} .fig-head output`).textContent(), want, id);
    assert.ok(await ink(`#${id} canvas`) > 1500, `${id} is drawn`);
  }
  near(ruinExact(BIAS.k, BIAS.N, .49), .982, 5e-4, 'engine: 0.982');
  before = await picture('#ruin-bias-49 canvas');
  await page.locator('#ruin [data-hl="u"]').first().hover(); await pause(60);
  assert.ok(await picture('#ruin-bias-49 canvas') !== before, 'pointing at u lights the green curve');
  await page.mouse.move(5, 5); await pause(40);

  // the stopping times: mean, k(N − k) and the longest walk
  await visit('#ruin-durations');
  const durations = async (k, seed, what) => {
    await done('ruin-durations');
    const d = runDurations(k, DURATIONS.N, DURATIONS.p, DURATIONS.count, seed);
    near(await num('ruin-durations', 0), d.mean, .051, `${what}: mean`);
    assert.equal(await num('ruin-durations', 1), durationExact(k, DURATIONS.N, DURATIONS.p), `${what}: k(N − k)`);
    assert.equal(await num('ruin-durations', 2), d.longest, `${what}: longest`);
  };
  await durations(24, 1, 'first view');
  assert.equal(await num('ruin-durations', 2), 3784, 'the text: the longest takes 3,784');
  assert.ok(await ink('#ruin-durations canvas') > 8000, 'the histogram is drawn');
  await setButton('ruin-durations', '{"k":6}'); await pause(60); await durations(6, 1, 'k = 6');
  assert.equal(await num('ruin-durations', 2), 2904, 'the text: 2,904 from k = 6');
  await setButton('ruin-durations', '{"k":24}'); await pause(60); await durations(24, 1, 'k = 24');
  before = await picture('#ruin-durations canvas');
  await setButton('ruin-durations', '{"log":true}'); await pause(60);
  assert.equal(await pressed('ruin-durations'), 'log');
  assert.ok(await picture('#ruin-durations canvas') !== before, 'the log scale changes the picture');
  await page.locator('#ruin-durations .fig-buttons button[data-value="lin"]').click(); await pause(40);
  assert.equal(await pressed('ruin-durations'), 'lin');
  await page.locator('#ruin-durations .fig-step', {hasText: 'New sample'}).click(); await pause(60);
  await durations(24, 2, 'seed 2');
  await page.locator('#ruin-durations input[type=range]').fill('13'); await pause(60);
  await durations(13, 2, 'k = 13 from the slider');
  before = await picture('#ruin-durations canvas');
  await page.locator('#ruin [data-hl="D"]').first().hover(); await pause(60);
  assert.ok(await picture('#ruin-durations canvas') !== before, 'pointing at D lights the exact mean');
  await page.mouse.move(5, 5);

  // the derivations open
  for (const d of await page.locator('#ruin details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
