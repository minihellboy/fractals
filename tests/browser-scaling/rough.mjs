// Browser check of the chapter "A curve rough at every scale": every value in the text and every control sets its
// figure, and the readings agree with the engine.
import {halfWidth, heightScale, dimension, boxEstimate, aliasFrequency, termsResolved} from '../../memory-lab/scaling/engine-rough.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const set = async (fig, label) => { await page.locator(`#rough button.set[data-for="${fig}"]`, {hasText: label}).first().click(); await pause(80); };

  // 1. the loop: N waves; the readings give the height aⁿ and the steepest slope π(ab)ⁿ of the last wave
  await visit('#rough-sum');
  for (const N of [1, 2, 4, 8]) {
    await set('rough-sum', `N = ${N}`);
    assert.equal(await out('rough-sum', 1), String(N), `the loop adds ${N} waves`);
    assert.equal(await out('rough-sum', 2), (.7 ** (N - 1)).toFixed(3));
    assert.equal(await out('rough-sum', 3), (Math.PI * 2.1 ** (N - 1)).toFixed(1));
    assert.match(await text('#rough-sum .rough-code'), new RegExp(`for n in 0 … ${N - 1}:`));
  }
  await page.locator('#rough-sum .fig-buttons button', {hasText: '12'}).click(); await pause(80);
  assert.equal(await out('rough-sum', 1), '12');
  await page.locator('#rough-sum .fig-step').click(); await pause(80);
  assert.equal(await out('rough-sum', 1), '12', 'run again ends at the same N');
  assert.ok(await ink('#rough-sum canvas') > 3000, 'the wave and the sum are drawn');
  // pointing at a symbol in the text lights it in the figure
  const plain = await picture('#rough-sum canvas');
  await page.locator('#rough [data-hl="slope"]').first().hover(); await pause(80);
  assert.notEqual(await picture('#rough-sum canvas'), plain, 'the steepest slope is drawn when pointed at');
  await page.mouse.move(2, 2);

  // 2. the four sums and their boxes
  await visit('#rough-steps');
  assert.ok(await ink('#rough-steps canvas') > 6000, 'the four sums are drawn');

  // 3. the zoom: the window shrinks by b per step, the heights grow by 1/a
  await visit('#rough-zoom');
  for (const z of [0, .5, 1, 2]) {
    await set('rough-zoom', String(z));
    const w = halfWidth(3, z);
    assert.equal(await out('rough-zoom', 1), w >= .1 ? w.toFixed(3) : w.toPrecision(3), `window at z = ${z}`);
    assert.equal(await out('rough-zoom', 2), String(Math.floor(z)));
    assert.equal(await out('rough-zoom', 3), (1 / heightScale(.7, z)).toFixed(3));
  }
  await set('rough-zoom', 'b = 2'); assert.equal(await out('rough-zoom', 1), '0.500');
  await set('rough-zoom', 'b = 5'); assert.equal(await out('rough-zoom', 1), '0.200');
  const before = await picture('#rough-zoom canvas');
  await page.locator('#rough-zoom .fig-buttons button', {hasText: '3'}).click(); await pause(60);
  await page.locator('#rough-zoom input[type=range]').fill('1.5'); await pause(80);
  assert.equal(await out('rough-zoom', 1), halfWidth(3, 1.5).toPrecision(3));
  assert.notEqual(await picture('#rough-zoom canvas'), before, 'the zoom and b change the picture');

  // 4. box counting: the readings are the engine's counts and estimate, and the formula
  await visit('#rough-boxes');
  await set('rough-boxes', 'a = 0.3');
  assert.equal(await out('rough-boxes', 3), '1 (ab ≤ 1)');
  for (const a of [.5, .7, .9]) {
    await set('rough-boxes', a === .5 ? 'a = 0.5' : String(a));
    const e = boxEstimate(a, 3);
    assert.equal(await out('rough-boxes', 3), dimension(a, 3).toFixed(3));
    assert.equal(await out('rough-boxes', 2), e.slope.toFixed(2));
    assert.equal(await out('rough-boxes', 1), e.counts[2].toLocaleString('en'));
  }
  const sliders = page.locator('#rough-boxes input[type=range]');
  await sliders.nth(0).fill('0.8'); await pause(80);
  assert.equal(await out('rough-boxes', 3), dimension(.8, 3).toFixed(3));
  await sliders.nth(1).fill('5'); await pause(80);
  assert.equal(await out('rough-boxes', 1), boxEstimate(.8, 3).counts[4].toLocaleString('en'));
  assert.ok(await ink('#rough-boxes canvas') > 6000, 'the boxes and the dots are drawn');

  // 5. one wave and its samples: the seen frequency folds at m/2
  await visit('#rough-alias');
  for (const f of [3, 9, 11, 19]) {
    await set('rough-alias', String(f));
    assert.equal(await out('rough-alias', 3), String(aliasFrequency(f, 10)), `f = ${f} with m = 10`);
  }
  const aliasSliders = page.locator('#rough-alias input[type=range]');
  await aliasSliders.nth(0).fill('23'); await aliasSliders.nth(1).fill('16'); await pause(80);
  assert.equal(await out('rough-alias', 2), '8');
  assert.equal(await out('rough-alias', 3), String(aliasFrequency(23, 16)));

  // 6. the samples of W: how many waves the samples follow
  await visit('#rough-sampled');
  for (const [label, b, m] of [['b = 2, m = 64', 2, 64], ['b = 3, m = 64', 3, 64], ['m = 12', 3, 12]]) {
    await set('rough-sampled', label);
    assert.equal(await out('rough-sampled', 1), `${termsResolved(b, 10, m)} of 10`, label);
    assert.equal(await out('rough-sampled', 2), String(10 - termsResolved(b, 10, m)));
  }
  await page.locator('#rough-sampled .fig-buttons button', {hasText: 'b = 2'}).click();
  await page.locator('#rough-sampled input[type=range]').fill('100'); await pause(80);
  assert.equal(await out('rough-sampled', 1), `${termsResolved(2, 10, 100)} of 10`);
  assert.ok(await ink('#rough-sampled canvas') > 5000, 'the curve, the samples and the bars are drawn');

  // the derivations open
  for (const d of await page.locator('#rough details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
