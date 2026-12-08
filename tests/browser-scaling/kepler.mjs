// Browser check of the chapter "How periods scale": every control and every value in the text drives its figure,
// and the readings agree with the engine.
import {race, similarity, RADII, measuredPeriod, logSlope, exponent, virialOrbit, averages, virialLimit} from '../../memory-lab/scaling/engine-kepler.mjs';

const sci = g => { if (g < 1e-12) return 'below 10⁻¹²'; const [m, e] = g.toExponential(1).split('e'); return `${m} × 10${e.replace('-', '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d])}`; };
const minus = s => s.replace('-', '−');

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const out = (fig, n) => text(`#${fig} .fig-readout span:nth-child(${n}) output`);

  // the race: no guess at first, then each guess reveals the measured ratio
  await visit('#kepler-race');
  assert.equal(await out('kepler-race', 1), 'none yet');
  assert.ok(await ink('#kepler-race canvas') > 1500, 'the orbits are drawn');
  const before = await picture('#kepler-race .fig-canvas:nth-child(2) canvas');
  const measured = race(-1, 2).measured;
  for (const [i, g] of [[0, 1], [1, Math.SQRT2], [2, 2], [3, 2 ** 1.5]]) {
    await page.locator('#kepler-race .fig-buttons button').nth(i).click(); await pause(80);
    assert.equal(await out('kepler-race', 1), g.toFixed(3));
    assert.equal(await out('kepler-race', 2), measured.toFixed(3));
    assert.match(await out('kepler-race', 3), i === 3 ? /^right/ : new RegExp(`${(measured / g).toFixed(2)} times your guess`));
  }
  assert.equal(measured.toFixed(3), '2.828');
  assert.notEqual(await picture('#kepler-race .fig-canvas:nth-child(2) canvas'), before, 'the guess shows the outer body on the time line');

  // the three small races are drawn
  for (const id of ['kepler-gravity', 'kepler-constant', 'kepler-spring']) { await visit(`#${id}`); assert.ok(await ink(`#${id} canvas`) > 2000, `${id} is drawn`); }

  // the scaled run: the values in the text, the figure's buttons and its slider
  await visit('#kepler-similar');
  const checkSimilar = async (k, lambda) => {
    const s = similarity(k, lambda);
    assert.equal(await out('kepler-similar', 1), s.tau.toFixed(3), `τ for k=${k}, λ=${lambda}`);
    assert.equal(await out('kepler-similar', 2), sci(s.gap), `gap for k=${k}, λ=${lambda}`);
    assert.ok(s.gap < 3e-4);
  };
  await checkSimilar(-1, 2);
  await page.locator('button.set[data-for="kepler-similar"]', {hasText: '0.5'}).click(); await pause(80); await checkSimilar(-1, .5);
  await page.locator('button.set[data-for="kepler-similar"]', {hasText: '3'}).click(); await pause(80); await checkSimilar(-1, 3);
  await page.locator('button.set[data-for="kepler-similar"]', {hasText: '2'}).click(); await pause(80); await checkSimilar(2, 3);
  assert.equal(await out('kepler-similar', 1), '1.000', 'the spring keeps its clock');
  await page.locator('button.set[data-for="kepler-similar"]', {hasText: '−1'}).click(); await pause(80); await checkSimilar(-1, 3);
  await page.locator('#kepler-similar .fig-buttons button', {hasText: /^1$/}).click(); await pause(80); await checkSimilar(1, 3);
  await page.locator('#kepler-similar input[type=range]').fill('1.5'); await pause(80); await checkSimilar(1, 1.5);
  // pointing at "purple dots" in the text emphasises the prediction
  const plain = await picture('#kepler-similar .fig-canvas:nth-child(2) canvas');
  await page.locator('#kepler [data-hl="pred"]').hover(); await pause(80);
  assert.notEqual(await picture('#kepler-similar .fig-canvas:nth-child(2) canvas'), plain, 'the highlight changes the plot');
  await page.mouse.move(0, 0);

  // the log–log plot: the fitted slope is that of the engine's measurements
  await visit('#kepler-loglog');
  const checkSlope = async k => {
    const ms = RADII.map(r => measuredPeriod(k, r));
    assert.equal(await out('kepler-loglog', 1), minus(logSlope(RADII, ms.map(m => m.period)).toFixed(4)), `fitted slope, k=${k}`);
    assert.equal(await out('kepler-loglog', 2), minus(exponent(k).toFixed(4)));
    assert.equal(await out('kepler-loglog', 3), ms.reduce((a, m) => a + m.steps, 0).toLocaleString('en-US'));
  };
  for (const [label, k] of [['k = 1', 1], ['k = 2', 2], ['k = −1', -1]]) {
    await page.locator('button.set[data-for="kepler-loglog"]', {hasText: label}).click(); await pause(150); await checkSlope(k);
  }
  assert.equal(await out('kepler-loglog', 1), '1.5000');
  await page.locator('#kepler-loglog input[type=range]').fill('0.5'); await pause(150); await checkSlope(.5);
  await page.locator('#kepler-loglog .fig-buttons button', {hasText: '2'}).click(); await pause(150); await checkSlope(2);
  assert.ok(await ink('#kepler-loglog canvas') > 3000, 'the plot is drawn');

  // the virial theorem: under reduced motion the figure shows the end of the ten laps
  await visit('#kepler-virial');
  const checkVirial = async (k, s) => {
    const o = virialOrbit(k, s), a = averages(o, o.length - 1);
    assert.equal(await out('kepler-virial', 1), a.twoK.toFixed(3), `mean of 2K, k=${k}, s=${s}`);
    assert.equal(await out('kepler-virial', 2), a.kV.toFixed(3));
    assert.equal(await out('kepler-virial', 3), virialLimit(k, o.energy).toFixed(3));
    assert.ok(Math.abs(a.twoK - a.kV) < .05 * virialLimit(k, o.energy), 'the two means meet');
  };
  await checkVirial(-1, .7);
  for (const s of [.5, 1, 1.2]) { await page.locator('button.set[data-for="kepler-virial"]', {hasText: s.toFixed(1)}).click(); await pause(100); await checkVirial(-1, s); }
  await page.locator('button.set[data-for="kepler-virial"]', {hasText: 'k = 1'}).click(); await pause(100); await checkVirial(1, .7);
  await page.locator('#kepler-virial .fig-buttons button', {hasText: '2, spring'}).click(); await pause(100); await checkVirial(2, .7);
  await page.locator('#kepler-virial input[type=range]').fill('0.9'); await pause(100); await checkVirial(2, .9);
  await page.locator('#kepler-virial .fig-step').click(); await pause(100); await checkVirial(2, .9);
  assert.ok(await ink('#kepler-virial .fig-canvas:nth-child(2) canvas') > 3000, 'the means are drawn');

  // the derivations open
  for (const d of await page.locator('#kepler details.derive summary').all()) await d.click();
  assert.equal(await page.locator('#kepler details.derive[open]').count(), 2);
}
