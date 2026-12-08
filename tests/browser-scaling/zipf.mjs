// Browser check of the chapter "Rank and frequency": every control and every value in the text drives its figure,
// and the readings agree with the engine.
import {wordsOf, rankSteps, fitSlope, exponent, createTypist, wordsFor, modelFit, envelope} from '../../memory-lab/scaling/engine-zipf.mjs';
import {TEXT} from '../../memory-lab/scaling/figs/zipf-text.mjs';

export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  const set = (fig, label) => page.locator(`#zipf button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const pressed = fig => page.locator(`#${fig} .fig-buttons button[aria-pressed="true"]`).textContent();
  const fmt = x => x.toFixed(3).replace('-', '−');

  // 1. The counting program on Alice. Under reduced motion it reads the whole text at once.
  await visit('#zipf-count');
  const words = wordsOf(TEXT), counts = new Map();
  for (const w of words) counts.set(w, (counts.get(w) || 0) + 1);
  assert.equal(await out('zipf-count', 1), '26,689'); assert.equal(await out('zipf-count', 2), '2,628');
  assert.equal(await out('zipf-count', 3), fitSlope(rankSteps(counts), words.length).slope.toFixed(2).replace('-', '−'));
  assert.match(await text('#zipf-count .zipf-table tbody tr:first-child'), /1the1,6431,643/);
  assert.match(await text('#zipf-count .zipf-trace'), /word 26,689 of 26,689/);
  const log = await picture('#zipf-count canvas');
  await set('zipf-count', 'linear axes'); await pause(50);
  assert.equal(await pressed('zipf-count'), 'linear axes'); assert.notEqual(await picture('#zipf-count canvas'), log, 'linear axes change the plot');
  await set('zipf-count', 'log–log axes'); await pause(50);
  assert.equal(await pressed('zipf-count'), 'log–log axes'); assert.equal(await picture('#zipf-count canvas'), log, 'back to the same log–log plot');
  await page.locator('#zipf-count .fig-buttons button', {hasText: 'linear'}).click(); await pause(50);
  assert.notEqual(await picture('#zipf-count canvas'), log);
  await page.locator('#zipf-count .fig-buttons button', {hasText: 'log–log'}).click();
  await page.locator('#zipf-count .fig-step').click(); await pause(80);
  assert.equal(await out('zipf-count', 1), '26,689', 'read again: the whole text again');
  assert.equal(await picture('#zipf-count canvas'), log);
  await page.locator('#zipf [data-hl="U"]').first().hover(); await pause(50);
  assert.notEqual(await picture('#zipf-count canvas'), log, 'pointing at the purple points enlarges them');
  await page.mouse.move(0, 0); await pause(50);
  assert.ok(await ink('#zipf-count canvas') > 3000, 'the counts are drawn');

  // 2. The monkey: first view M = 5, q = 0.2, 100,000 words, seed 1.
  await visit('#zipf-monkey');
  const done = () => page.waitForSelector('#zipf-monkey[data-done="true"]');
  const typed = (M, q, N, seed = 1) => { const t = createTypist(M, q, seed); t.type(N); return {fit: fitSlope(rankSteps(t.counts), t.words), size: t.counts.size}; };
  const monkey = async (M, q, N, seed) => {
    await done();
    const want = typed(M, q, N, seed);
    assert.equal(await out('zipf-monkey', 1), exponent(M, q).toFixed(4), `a for M = ${M}, q = ${q}`);
    assert.equal(await out('zipf-monkey', 3), want.size.toLocaleString('en-US'), `different words for M = ${M}, q = ${q}, N = ${N}`);
    assert.equal(await out('zipf-monkey', 2), want.fit ? fmt(want.fit.slope) : 'too few repeats');
  };
  await monkey(5, .2, 1e5, 1);
  assert.equal(await pressed('zipf-monkey'), '5');
  assert.match(await text('#zipf-monkey .zipf-typed'), /^[a-e ]+ …$/);
  assert.match(await text('#zipf-monkey .zipf-table tbody tr:first-child td:nth-child(2)'), /^[a-e]$/, 'the most frequent word has one letter');
  await set('zipf-monkey', 'M = 26'); await monkey(26, .18, 1e5, 1);
  assert.equal(await pressed('zipf-monkey'), '26'); assert.equal(await out('zipf-monkey', 1), '1.0609');
  await set('zipf-monkey', 'q = 1/3'); await monkey(2, 1 / 3, 1e5, 1);
  assert.equal(await text('#zipf-monkey .fig-slider output'), '1/3');
  await set('zipf-monkey', 'M = 5, q = 0.2'); await monkey(5, .2, 1e5, 1);
  await set('zipf-monkey', '1,000 words'); await monkey(5, .2, 1000, 1);
  assert.equal(await text('#zipf-monkey .fig-slider:nth-child(2) output'), '1,000');
  await page.locator('#zipf-monkey input[type=range]').nth(1).fill('4.25'); await monkey(5, .2, wordsFor(4.25), 1);
  await page.locator('#zipf-monkey input[type=range]').nth(0).fill('0.3'); await monkey(5, .3, 18000, 1);
  await page.locator('#zipf-monkey .fig-buttons button', {hasText: '3'}).click(); await monkey(3, .3, 18000, 1);
  await page.locator('#zipf-monkey .fig-buttons button', {hasText: '10'}).click(); await monkey(10, .3, 18000, 1);
  await page.locator('#zipf-monkey .fig-step').click(); await monkey(10, .3, 18000, 2);
  assert.equal(await page.locator('#zipf-monkey').getAttribute('data-seed'), '2');
  await page.locator('#zipf-monkey .play-button').click(); await monkey(10, .5, 18000, 2);

  // 3. Three typists, side by side.
  for (let i = 1; i <= 3; i++) {
    const fig = `#zipf .trio figure:nth-child(${i})`;
    await visit(fig); await page.waitForSelector(`${fig}[data-done="true"]`);
    assert.ok(await ink(`${fig} canvas`) > 2500, `small plot ${i} is drawn`);
  }

  // 4. The exact steps: run, fall and a.
  await visit('#zipf-steps');
  const steps = async (M, q) => {
    assert.equal(await out('zipf-steps', 1), Math.log(M).toFixed(3));
    assert.equal(await out('zipf-steps', 2), (Math.log(M) - Math.log(1 - q)).toFixed(3));
    assert.equal(await out('zipf-steps', 3), exponent(M, q).toFixed(3));
  };
  await steps(3, .2);
  await set('zipf-steps', 'q = 0.05'); await steps(3, .05);
  await set('zipf-steps', 'q = 0.5'); await steps(3, .5);
  await page.locator('#zipf-steps .fig-buttons button', {hasText: '5'}).click(); await steps(5, .5);
  await page.locator('#zipf-steps .fig-buttons button', {hasText: 'M = 2'}).click(); await steps(2, .5);
  await page.locator('#zipf-steps input[type=range]').fill('0.3'); await steps(2, .3);
  await page.locator('#zipf-steps .play-button').click(); await pause(50); await steps(2, .5);
  const before = await picture('#zipf-steps canvas');
  await page.locator('#zipf [data-hl="R"]').first().hover(); await pause(50);
  assert.notEqual(await picture('#zipf-steps canvas'), before, 'pointing at the corners enlarges them');
  await page.mouse.move(0, 0);

  // 5. The fitted slope against −a.
  await visit('#zipf-fit');
  const fit = async (M, q, W) => {
    const s = modelFit(M, q, Math.round(10 ** W)).slope, a = envelope(M, q).a;
    assert.equal(await out('zipf-fit', 1), fmt(s), `fitted slope for M = ${M}, W = ${W}`);
    assert.equal(await out('zipf-fit', 2), fmt(-a)); assert.equal(await out('zipf-fit', 3), Math.abs(s + a).toFixed(3));
    return Math.abs(s + a);
  };
  await fit(2, 1 / 3, 2);
  const e1 = (await set('zipf-fit', '1 decade'), await fit(2, 1 / 3, 1));
  const e3 = (await set('zipf-fit', '3 decades'), await fit(2, 1 / 3, 3));
  const e7 = (await set('zipf-fit', '7 decades'), await fit(2, 1 / 3, 7));
  assert.ok(e1 > e3 && e3 > e7, 'the error shrinks with more decades');
  await set('zipf-fit', 'M = 26 over 1.4 decades'); await fit(26, .18, 1.4);
  assert.equal(await out('zipf-fit', 1), '0.000', 'one step: the fitted slope is 0');
  await page.locator('#zipf-fit .fig-buttons button', {hasText: '5, 0.2'}).click(); await fit(5, .2, 1.4);
  await page.locator('#zipf-fit input[type=range]').fill('4.5'); await fit(5, .2, 4.5);
  await page.locator('#zipf-fit .play-button').click(); await pause(50); await fit(5, .2, 7);

  // 6. The derivations open.
  for (const d of await page.locator('#zipf details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(x => x.open)); }
}
