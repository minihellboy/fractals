// Browser check of the chapter "Avalanches": every control and every value in the text once, and the readings
// against the engine. The harness asks for reduced motion, so each figure jumps to its end state.
import {SIDE, criticalPile, dropUntil, makePile, createRelaxer, avalancheRun, logHistogram, fitSizes, pointPile, pileRadius, toppleSignal, signalSpectrum} from '../../memory-lab/noise/engine-sandpile.mjs';

export async function check({page, assert, pause, visit, ink, picture}) {
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?/)[0]);
  const int = v => v.toLocaleString('en-US');
  const fix = v => v.toFixed(2).replace('-', '−');
  const done = fig => page.waitForFunction(id => document.getElementById(id).dataset.done === 'true', fig, {timeout: 60000});
  const setButton = (fig, label) => page.locator(`#sandpile button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const figButton = (fig, label) => page.locator(`#${fig} .fig-buttons button`, {hasText: label}).first().click();
  const step = (fig, label) => page.locator(`#${fig} .fig-step`, {hasText: label}).click();

  // 1. dropping grains: under reduced motion each request drops grains until an avalanche of 300 topplings or more
  await visit('#sandpile-drop');
  const {pile, random} = criticalPile(SIDE, 1);
  const a1 = dropUntil(pile, random, 300);
  assert.equal(await num('sandpile-drop', 0), a1.grains, 'grains dropped');
  assert.equal(await out('sandpile-drop', 1), `${int(a1.size)} topplings`);
  assert.equal(await num('sandpile-drop', 2), a1.size);
  assert.ok(await ink('#sandpile-drop .sandpile-grid canvas') > 20000 && await ink('#sandpile-drop .sandpile-strip canvas') > 30, 'grid and strip are drawn');
  await figButton('sandpile-drop', '100/s'); await pause(150);
  const a2 = dropUntil(pile, random, 300);
  assert.equal(await num('sandpile-drop', 0), a1.grains + a2.grains);
  assert.equal(await num('sandpile-drop', 2), Math.max(a1.size, a2.size));
  await figButton('sandpile-drop', 'Pause'); await pause(150);
  assert.equal(await num('sandpile-drop', 0), a1.grains + a2.grains, 'paused: nothing more');
  await setButton('sandpile-drop', '2 grains/s'); await pause(150);
  const a3 = dropUntil(pile, random, 300);
  assert.equal(await num('sandpile-drop', 0), a1.grains + a2.grains + a3.grains);
  assert.equal(await page.locator('#sandpile-drop .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), '2');
  await setButton('sandpile-drop', '100/s'); await pause(150);
  const a4 = dropUntil(pile, random, 300);
  assert.equal(await num('sandpile-drop', 1), a4.size);
  await step('sandpile-drop', 'New sample'); await pause(150);
  const two = criticalPile(SIDE, 2), b1 = dropUntil(two.pile, two.random, 300);
  assert.equal(await num('sandpile-drop', 0), b1.grains, 'seed 2'); assert.equal(await num('sandpile-drop', 1), b1.size);
  let before = await picture('#sandpile-drop .sandpile-grid canvas');
  await page.locator('#sandpile [data-hl="h"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#sandpile-drop .sandpile-grid canvas'), before, 'pointing at h hides the purple and shows the heights');
  await page.mouse.move(5, 5);

  // 2. the sizes of 100,000 avalanches and the fitted slope
  await visit('#sandpile-sizes'); await done('sandpile-sizes');
  const run = avalancheRun(SIDE, 1);
  assert.equal(await out('sandpile-sizes', 0), '−1.07');
  assert.equal(await out('sandpile-sizes', 1), '43,743 from 100,000 grains');
  assert.equal(await num('sandpile-sizes', 2), 14988);
  assert.ok(await ink('#sandpile-sizes canvas') > 3000);
  await setButton('sandpile-sizes', 'Count cells'); await pause(100);
  assert.equal(await out('sandpile-sizes', 0), fix(fitSizes(logHistogram(run.areas)).slope));
  assert.equal(await out('sandpile-sizes', 0), '−1.06');
  assert.equal(await num('sandpile-sizes', 2), Math.max(...run.areas));
  await figButton('sandpile-sizes', 'Count topplings'); await pause(100);
  assert.equal(await out('sandpile-sizes', 0), '−1.07');
  await step('sandpile-sizes', 'New sample'); await pause(100); await done('sandpile-sizes');
  const run2 = avalancheRun(SIDE, 2);
  assert.equal(await out('sandpile-sizes', 0), fix(fitSizes(logHistogram(run2.sizes)).slope));
  assert.equal(await num('sandpile-sizes', 2), Math.max(...run2.sizes));
  before = await picture('#sandpile-sizes canvas');
  await page.locator('#sandpile [data-hl="tau"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#sandpile-sizes canvas'), before, 'pointing at τ lights the green line');
  await page.mouse.move(5, 5);

  // 3. queue and stack: the same grid and the same counts
  await visit('#sandpile-order'); await done('sandpile-order');
  const expect = (seed, extra) => { const {pile} = criticalPile(32, seed), h = Int32Array.from(pile.h); h[16 * 32 + 16] += extra; return createRelaxer(makePile(32, h), 'queue').run().topplings; };
  const order = async (seed, extra, what) => {
    await done('sandpile-order');
    const t = expect(seed, extra);
    assert.equal(await num('sandpile-order', 0), t, `${what}: queue`); assert.equal(await num('sandpile-order', 1), t, `${what}: stack`);
    assert.equal(await out('sandpile-order', 2), 'yes', `${what}: equal`);
  };
  await order(1, 16, 'first view');
  assert.equal(expect(1, 16), 1833);
  await setButton('sandpile-order', '64'); await order(1, 64, '+64');
  await setButton('sandpile-order', '256'); await order(1, 256, '+256');
  await figButton('sandpile-order', '+16'); await order(1, 16, '+16 button');
  await figButton('sandpile-order', '+64'); await order(1, 64, '+64 button');
  await step('sandpile-order', 'New sample'); await order(2, 64, 'seed 2');
  await step('sandpile-order', 'Run again'); await order(2, 64, 'again');
  await setButton('sandpile-order', '16'); await order(2, 16, 'set 16');
  assert.ok(await ink('#sandpile-order canvas') > 20000);

  // the proof opens
  for (const d of await page.locator('#sandpile details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // 4. the pile from one point
  await visit('#sandpile-point'); await done('sandpile-point');
  const point = async k => {
    await page.waitForFunction(k => { const e = document.getElementById('sandpile-point'); return e.dataset.k === String(k) && e.dataset.done === 'true'; }, k, {timeout: 60000});
    const p = pointPile(2 ** k);
    assert.equal(await num('sandpile-point', 0), 2 ** k); assert.equal(await num('sandpile-point', 1), p.topplings, `topplings for 2^${k}`);
    assert.equal(await num('sandpile-point', 2), pileRadius(p));
  };
  await point(14);
  assert.equal(await out('sandpile-point', 1), '4,900,462');
  for (const k of [10, 12, 16, 14]) { await setButton('sandpile-point', String(k)); await point(k); }
  for (const k of [12, 16]) { await page.locator(`#sandpile-point .fig-buttons button[data-value="${k}"]`).click(); await point(k); }
  assert.ok(await ink('#sandpile-point canvas') > 20000);

  // 5. the signal and its spectrum
  await visit('#sandpile-signal');
  const signal = async (L, seed) => {
    await page.waitForFunction(([L, s]) => { const e = document.getElementById('sandpile-signal'); return e.dataset.side === String(L) && e.dataset.seed === String(s); }, [L, seed]);
    const V = toppleSignal(L, seed, 1 << 16);
    assert.equal(await out('sandpile-signal', 0), fix(signalSpectrum(V).slope), `slope for L = ${L}, seed ${seed}`);
    assert.equal(await num('sandpile-signal', 1), V.avalanches);
  };
  await signal(64, 1);
  assert.equal(await out('sandpile-signal', 0), '−1.67');
  await setButton('sandpile-signal', '32 × 32'); await signal(32, 1);
  await setButton('sandpile-signal', '128 × 128'); await signal(128, 1);
  await figButton('sandpile-signal', '64 × 64'); await signal(64, 1);
  await step('sandpile-signal', 'New sample'); await signal(64, 2);
  assert.ok(await ink('#sandpile-signal .sandpile-trace canvas') > 1500 && await ink('#sandpile-signal .sandpile-spectrum canvas') > 1500);
  before = await picture('#sandpile-signal .sandpile-spectrum canvas');
  await page.locator('#sandpile [data-hl="beta"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#sandpile-signal .sandpile-spectrum canvas'), before, 'pointing at β lights the fitted line');
  await page.mouse.move(5, 5);
}
