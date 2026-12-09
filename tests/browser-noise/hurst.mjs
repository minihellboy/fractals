// Browser check of the chapter "Zoom into a random path": every control and every value in the text once, and the
// readings against the engine. Every sample comes from a fixed seed, so the numbers repeat.
import {fractionalPath, fractionalNoise, zoomWindow, stepRatio, expectedRatio, stepCovariance, sampleCovariance, circulantEigenvalues,
  adjacentCorrelation, measuredAdjacent, estimateHurst, fieldHurst, rowHurst, FIELD_LAGS, surface} from '../../memory-lab/noise/engine-hurst.mjs';

export async function check({page, assert, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, set) => page.locator(`#hurst button.set[data-for="${fig}"][data-set='${JSON.stringify(set)}']`).click();
  const N = 1 << 14;

  // the zoom: first view, the depth buttons, the two rules, the slider, a drag and a new sample
  await visit('#hurst-zoom');
  const zoomReads = async (H, depth, exponent, seed, start, what) => {
    const p = fractionalPath(N, H, seed), z = zoomWindow(p, start * N, depth, exponent);
    near(await num('hurst-zoom', 1), stepRatio(p, z.window), .005, `${what}: step-size ratio`);
    near(await num('hurst-zoom', 2), expectedRatio(depth, exponent, H), .005, `${what}: expected ratio`);
    assert.match(await out('hurst-zoom', 0), new RegExp(`time × ${4 ** depth}, height × ${z.height.toFixed(2)}`));
  };
  await zoomReads(.7, 1, .7, 1, .42, 'first view');
  assert.ok(await ink('#hurst-zoom [data-panel=whole] canvas') > 1500 && await ink('#hurst-zoom [data-panel=stretched] canvas') > 1500, 'both panels are drawn');
  for (const depth of [2, 3, 1]) { await setButton('hurst-zoom', {depth}); await pause(60); await zoomReads(.7, depth, .7, 1, .42, `depth ${depth}`); }
  await setButton('hurst-zoom', {H: .75, depth: 2, rule: 'half'}); await pause(60);
  await zoomReads(.75, 2, .5, 1, .42, 'Brownian rule at H = 0.75');
  near(await num('hurst-zoom', 2), .5, 1e-9, 'the text: half as large');
  assert.equal(await page.locator('#hurst-zoom .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), 'half');
  await setButton('hurst-zoom', {H: .25, depth: 2, rule: 'half'}); await pause(60);
  near(await num('hurst-zoom', 2), 2, 1e-9, 'the text: twice too large');
  await zoomReads(.25, 2, .5, 1, .42, 'Brownian rule at H = 0.25');
  await page.locator('#hurst-zoom .fig-buttons button[data-value="H"]').click(); await pause(60);
  await zoomReads(.25, 2, .25, 1, .42, 'the right rule at H = 0.25');
  await page.locator('#hurst-zoom input[type=range]').nth(0).fill('0.6'); await pause(60);
  await zoomReads(.6, 2, .6, 1, .42, 'H = 0.6 from the slider');
  await page.locator('#hurst-zoom input[type=range]').nth(1).fill('3'); await pause(60);
  await zoomReads(.6, 3, .6, 1, .42, 'depth 3 from the slider');
  await page.locator('#hurst-zoom .fig-step', {hasText: 'New sample'}).click(); await pause(60);
  await zoomReads(.6, 3, .6, 2, .42, 'seed 2');
  let before = await picture('#hurst-zoom [data-panel=whole] canvas');
  const box = await page.locator('#hurst-zoom [data-panel=whole] canvas').boundingBox();
  await page.mouse.click(box.x + box.width * .15, box.y + box.height * .5); await pause(60);
  assert.notEqual(await picture('#hurst-zoom [data-panel=whole] canvas'), before, 'a click moves the window');
  const ratio = Number(await page.locator('#hurst-zoom').getAttribute('data-ratio'));
  assert.ok(ratio > .5 && ratio < 2, 'the ratio after the drag');
  before = await picture('#hurst-zoom [data-panel=whole] canvas');
  await page.locator('#hurst [data-hl="window"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#hurst-zoom [data-panel=whole] canvas'), before, 'pointing at the window lights it');
  await page.mouse.move(5, 5);

  // the generator: γ(1) exact and measured, the smallest eigenvalue, the three values in the text, the slider and a new sample
  await visit('#hurst-steps');
  const gen = async (H, seed, what) => {
    near(await num('hurst-steps', 0), stepCovariance(1, H), .0005, `${what}: exact γ(1)`);
    near(await num('hurst-steps', 1), sampleCovariance(fractionalNoise(4096, H, seed), 1), .0005, `${what}: γ̂(1)`);
    near(await num('hurst-steps', 2), Math.min(...circulantEigenvalues(4096, H)), .00005, `${what}: smallest λ`);
    assert.ok(await num('hurst-steps', 2) > 0, `${what}: the eigenvalues are positive`);
  };
  await gen(.75, 1, 'first view');
  assert.ok(await ink('#hurst-steps canvas') > 5000, 'the generator is drawn');
  for (const H of [.25, .5, .75]) { await setButton('hurst-steps', {H}); await pause(60); await gen(H, 1, `H = ${H}`); }
  await page.locator('#hurst-steps input[type=range]').fill('0.1'); await pause(60); await gen(.1, 1, 'H = 0.1');
  await page.locator('#hurst-steps .fig-step').click(); await pause(60); await gen(.1, 2, 'seed 2');
  before = await picture('#hurst-steps canvas');
  await page.locator('#hurst [data-hl="lambda"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#hurst-steps canvas'), before, 'pointing at the weights lights them');
  await page.mouse.move(5, 5);

  // the trio: exact and measured ρ₁ on seed 1
  for (const [id, H] of [['hurst-low', .25], ['hurst-half', .5], ['hurst-high', .75]]) {
    await visit(`#${id}`);
    near(await num(id, 0), adjacentCorrelation(H), .0005, `${id}: ρ₁`);
    near(await num(id, 1), measuredAdjacent(fractionalPath(2048, H, 1)), .0005, `${id}: measured`);
    assert.ok(await ink(`#${id} canvas`) > 1000, `${id} is drawn`);
  }

  // the derivation opens
  for (const d of await page.locator('#hurst details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // the estimate: the first view (0.677 in the text), the three values, the slider and new samples
  await visit('#hurst-estimate');
  const est = async (H, seed, what) => {
    const e = estimateHurst(fractionalPath(4096, H, seed));
    near(await num('hurst-estimate', 0), H, 1e-9, `${what}: true H`);
    near(await num('hurst-estimate', 1), e.slope, .0005, `${what}: slope`);
    near(await num('hurst-estimate', 2), e.H, .0005, `${what}: Ĥ`);
    return e.H;
  };
  assert.equal(await out('hurst-estimate', 2), '0.677');
  await est(.7, 1, 'first view');
  assert.ok(await ink('#hurst-estimate [data-panel=fit] canvas') > 2000, 'the fit is drawn');
  for (const H of [.2, .5, .8]) { await setButton('hurst-estimate', {H, seed: 1}); await pause(60); await est(H, 1, `H = ${H}`); }
  await page.locator('#hurst-estimate input[type=range]').fill('0.7'); await pause(60);
  for (let seed = 2; seed <= 4; seed++) {
    await page.locator('#hurst-estimate .fig-step').click(); await pause(60);
    const h = await est(.7, seed, `seed ${seed}`); assert.ok(h > .66 && h < .75);
  }
  before = await picture('#hurst-estimate [data-panel=fit] canvas');
  await page.locator('#hurst [data-hl="slope"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#hurst-estimate [data-panel=fit] canvas'), before, 'pointing at the slope lights the green line');
  await page.mouse.move(5, 5);

  // the surface: the estimates of the cut and of all rows, the two values in the text, both sliders, a drag and a new sample
  await visit('#hurst-surface');
  const surf = async (H, seed, row, what) => {
    const {heights, size} = surface(H, seed), r = Math.round(row * (size - 1));
    near(await num('hurst-surface', 0), rowHurst(heights, size, r, FIELD_LAGS), .005, `${what}: Ĥ of the cut`);
    near(await num('hurst-surface', 1), fieldHurst(heights, size), .005, `${what}: Ĥ of all rows`);
    assert.equal(await out('hurst-surface', 2), `${(2 - H).toFixed(2)}, ${(3 - H).toFixed(2)}`);
    near(await num('hurst-surface', 1), H, .1, `${what}: Ĥ near H`);
  };
  await surf(.7, 5, .5, 'first view');
  assert.ok(await ink('#hurst-surface [data-panel=map] canvas') > 20000, 'the map is drawn');
  await setButton('hurst-surface', {H: .3}); await pause(150); await surf(.3, 5, .5, 'H = 0.3');
  await setButton('hurst-surface', {H: .8}); await pause(150); await surf(.8, 5, .5, 'H = 0.8');
  await page.locator('#hurst-surface input[type=range]').nth(1).fill('0.2'); await pause(60); await surf(.8, 5, .2, 'cut at 20 %');
  await page.locator('#hurst-surface input[type=range]').nth(0).fill('0.5'); await pause(200); await surf(.5, 5, .2, 'H = 0.5 from the slider');
  await page.locator('#hurst-surface .fig-step').click(); await pause(150); await surf(.5, 6, .2, 'seed 6');
  before = await picture('#hurst-surface [data-panel=profile] canvas');
  const mb = await page.locator('#hurst-surface [data-panel=map] canvas').boundingBox();
  await page.mouse.click(mb.x + mb.width / 2, mb.y + mb.height * .8); await pause(60);
  assert.notEqual(await picture('#hurst-surface [data-panel=profile] canvas'), before, 'a click on the map moves the cut');
  near(Number(await page.locator('#hurst-surface input[type=range]').nth(1).inputValue()), .8, .02, 'the slider follows the cut');
  await surf(.5, 6, Number(await page.locator('#hurst-surface input[type=range]').nth(1).inputValue()), 'after the click');
}
