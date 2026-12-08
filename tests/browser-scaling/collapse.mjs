// Browser check of the chapter "One curve from many". It uses every control and every value in the text once, and
// tests the readings against the engine, run here in Node: the simulation and the grids use fixed seeds, so both
// give the same numbers.
import {P_C, SIZES, TRIALS, WARM, createSpanRun, curveOf, warmCurve, mismatch, bestFit, valuesAt,
  cellValues, openingOrder, openCount, clustersAfter, firstSpan, shuffledOrder} from '../../memory-lab/scaling/engine-collapse.mjs';

export async function check({page, assert, text, number, pause, until, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const set = (fig, has) => page.locator(`button.set[data-for="${fig}"]`, {hasText: has}).first().click().then(() => pause(80));
  const sliderOut = (fig, i) => page.locator(`#${fig} .fig-slider output`).nth(i).textContent();
  const range = (fig, i) => page.locator(`#${fig} .fig-slider input[type=range]`).nth(i);
  const mis = (curves, c, a) => mismatch(curves, c, a).toFixed(4);
  const attr = (sel, name) => page.locator(sel).getAttribute(name);

  // The three grids: the same random numbers at p = 0.5, 0.59, 0.7.
  for (const [id, p] of [['collapse-low', .5], ['collapse-mid', .59], ['collapse-high', .7]]) {
    const v = cellValues(48, 12), c = clustersAfter(48, openingOrder(v), openCount(v, p));
    assert.equal(await attr(`#${id}`, 'data-spans'), String(c.spans), `${id} spans as in the engine`);
    assert.equal(await attr(`#${id}`, 'data-open'), String(openCount(v, p)));
    assert.ok(await ink(`#${id} canvas`) > 3000, `${id} is drawn`);
  }
  assert.equal(await attr('#collapse-low', 'data-spans'), 'false'); assert.equal(await attr('#collapse-mid', 'data-spans'), 'true');

  // One sample: with reduced motion it jumps to its threshold n*.
  await visit('#collapse-order'); await pause(100);
  let order = shuffledOrder(32, 7001), star = firstSpan(32, order);
  assert.equal(await attr('#collapse-order', 'data-star'), String(star)); assert.equal(await attr('#collapse-order', 'data-n'), String(star));
  assert.equal(await out('collapse-order', 2), 'yes'); assert.equal(await out('collapse-order', 3), `${star} (${(star / 1024).toFixed(3)})`);
  await set('collapse-order', 'n = 500');
  assert.equal(await out('collapse-order', 1), `500 of 1024 = ${(500 / 1024).toFixed(3)}`);
  assert.equal(await out('collapse-order', 2), clustersAfter(32, order, 500).spans ? 'yes' : 'no');
  assert.equal(await out('collapse-order', 3), star > 500 ? 'not yet' : `${star} (${(star / 1024).toFixed(3)})`);
  await set('collapse-order', 'n*');
  assert.equal(await attr('#collapse-order', 'data-n'), String(star));
  await range('collapse-order', 0).fill(String(star - 1)); await pause(60);
  assert.equal(await out('collapse-order', 2), 'no', 'one cell before n* the grid does not span');
  await page.locator('#collapse-order .fig-buttons button', {hasText: '+ 50 samples'}).click(); await pause(80);
  assert.equal(await attr('#collapse-order', 'data-samples'), '51');
  assert.equal(await attr('#collapse-order', 'data-star'), String(firstSpan(32, shuffledOrder(32, 7051))));
  await page.locator('#collapse-order .fig-buttons button', {hasText: 'Next sample'}).click(); await pause(80);
  star = firstSpan(32, shuffledOrder(32, 7052));
  assert.equal(await attr('#collapse-order', 'data-samples'), '52'); assert.equal(await attr('#collapse-order', 'data-n'), String(star));

  // The curves: wait for all samples, then compare with the engine.
  await visit('#collapse-curves');
  await until('#collapse-curves .fig-readout span:nth-child(1) output', '^10,000$');
  const curves = SIZES.map(L => curveOf(createSpanRun(L, 2026 + L).step(TRIALS)));
  assert.equal(await out('collapse-curves', 2), valuesAt(curves, P_C).map(v => v.toFixed(3)).join(', '));
  assert.ok(await ink('#collapse-curves canvas') > 3000);
  // Pointing at p_c in the text thickens its line.
  let before = await picture('#collapse-curves canvas');
  await page.locator('#collapse [data-hl="pc"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#collapse-curves canvas'), before, 'p_c is lit');
  await page.mouse.move(0, 0);

  // The warm-up: with reduced motion 1/ν is already 0.5, and the curves collapse.
  const warm = SIZES.map(warmCurve);
  await visit('#collapse-warm'); await pause(100);
  assert.equal(await sliderOut('collapse-warm', 0), '0.500'); assert.equal(await out('collapse-warm', 1), '0.0000');
  await set('collapse-warm', '1/ν = 0');
  assert.equal(await sliderOut('collapse-warm', 0), '0.000'); assert.equal(await out('collapse-warm', 1), mis(warm, .6, 0));
  await set('collapse-warm', '1/ν = 0.5'); assert.equal(await out('collapse-warm', 1), '0.0000');
  await set('collapse-warm', 'pc = 0.58');
  assert.equal(await sliderOut('collapse-warm', 1), '0.5800'); assert.equal(await out('collapse-warm', 1), mis(warm, .58, .5));
  await set('collapse-warm', '1/ν = 0.75'); assert.equal(await out('collapse-warm', 1), mis(warm, .6, .75));
  assert.ok(Number(await out('collapse-warm', 1)) > .005, 'the wrong exponent leaves a mismatch');
  await range('collapse-warm', 1).fill('0.62'); await pause(40);
  assert.equal(await out('collapse-warm', 1), mis(warm, .62, .75));
  await page.locator('#collapse-warm .play-button').click(); await pause(60);
  assert.equal(await sliderOut('collapse-warm', 0), '1.000'); assert.equal(await out('collapse-warm', 1), mis(warm, .62, 1));
  await range('collapse-warm', 0).fill('0.5'); await range('collapse-warm', 1).fill('0.6'); await pause(40);
  assert.equal(await out('collapse-warm', 1), mis(warm, WARM.centre, WARM.exponent));

  // The percolation collapse with its map.
  await visit('#collapse-fit'); await pause(100);
  assert.equal(await out('collapse-fit', 3), '10,000');
  assert.equal(await sliderOut('collapse-fit', 0), '0.750'); assert.equal(await sliderOut('collapse-fit', 1), '0.5927');
  assert.equal(await out('collapse-fit', 1), mis(curves, .5927, .75));
  const best = bestFit(curves), best16 = bestFit(curves.slice(1));
  assert.equal(await out('collapse-fit', 2), `${best.c.toFixed(4)}, ${best.a.toFixed(3)}`);
  near(best.c, .595, .002, 'best centre'); near(best.a, .72, .01, 'best exponent');
  await set('collapse-fit', 'the known values');
  assert.equal(await out('collapse-fit', 1), mis(curves, P_C, .75));
  const known = await number('#collapse-fit .fig-readout span:nth-child(1) output');
  await page.locator('button.set[data-for="collapse-fit"]', {hasText: /^the least mismatch$/}).click(); await pause(80);
  assert.equal(await sliderOut('collapse-fit', 1), best.c.toFixed(4)); assert.equal(await sliderOut('collapse-fit', 0), best.a.toFixed(3));
  assert.equal(await out('collapse-fit', 1), mis(curves, best.c, best.a));
  assert.ok(await number('#collapse-fit .fig-readout span:nth-child(1) output') < known / 2, 'the least mismatch is less than half the mismatch at the known values');
  await set('collapse-fit', 'without');
  assert.equal(await page.locator('#collapse-fit .fig-buttons button[aria-pressed="true"]').textContent(), 'L = 16 to 64');
  assert.equal(await out('collapse-fit', 2), `${best16.c.toFixed(4)}, ${best16.a.toFixed(3)}`);
  assert.ok(Math.abs(best16.c - P_C) < Math.abs(best.c - P_C) && Math.abs(best16.a - .75) < Math.abs(best.a - .75), 'without L = 8 the best point moves toward the known values');
  await page.locator('#collapse-fit .fig-buttons button', {hasText: 'L = 8 to 64'}).click(); await pause(60);
  assert.equal(await out('collapse-fit', 2), `${best.c.toFixed(4)}, ${best.a.toFixed(3)}`);
  // the sliders and a click on the map
  await range('collapse-fit', 0).fill('0.9'); await range('collapse-fit', 1).fill('0.6'); await pause(60);
  assert.equal(await out('collapse-fit', 1), mis(curves, .6, .9));
  const map = page.locator('#collapse-fit canvas').nth(1), box = await map.boundingBox();
  await map.click({position: {x: box.width * .5, y: box.height * .5}}); await pause(80);
  assert.notEqual(await sliderOut('collapse-fit', 0), '0.900', 'a click on the map moves 1/ν'); assert.notEqual(await sliderOut('collapse-fit', 1), '0.6000');

  // New samples: another seed, the same kind of result. Every figure of the simulation follows.
  await visit('#collapse-curves');
  await page.locator('#collapse-curves .fig-step', {hasText: 'New samples'}).click(); await pause(50);
  await until('#collapse-curves .fig-readout span:nth-child(1) output', '^10,000$');
  const other = SIZES.map(L => curveOf(createSpanRun(L, 3026 + L).step(TRIALS)));
  assert.equal(await out('collapse-curves', 2), valuesAt(other, P_C).map(v => v.toFixed(3)).join(', '));
  await visit('#collapse-fit'); await pause(100);
  const b2 = bestFit(other);
  assert.equal(await out('collapse-fit', 2), `${b2.c.toFixed(4)}, ${b2.a.toFixed(3)}`);

  // the derivation opens
  await page.locator('#collapse details.derive summary').click();
  assert.ok(await page.locator('#collapse details.derive').evaluate(d => d.open));
}
