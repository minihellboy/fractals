// Browser checks for the exhibit "Finding the nearest point". Run by tests/browser-data.mjs.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const canvas = page.locator('#search-canvas'), slider = page.locator('#search-level'), set = kind => page.locator(`[data-search-set="${kind}"]`);
  // the colour of the canvas at a point of the picture, given in the coordinates of the data (0 to 1, y upwards)
  const colour = (x, y) => canvas.evaluate((c, [x, y]) => { const s = c.width / 1.12; return [...c.getContext('2d').getImageData(Math.round((x + .06) * s), Math.round(c.width - (y + .06) * s), 1, 1).data.slice(0, 3)]; }, [x, y]);
  const red = c => c[0] > 150 && c[1] < 100 && c[2] < 90;
  // puts the pointer on a point of the picture, in the same coordinates
  const point = async (x, y) => { const b = await canvas.boundingBox(); await canvas.hover({position: {x: (x + .06) / 1.12 * b.width, y: (1 - (y + .06) / 1.12) * b.height}}); };

  // 1. The gasket: a finished search, far fewer distances than a full scan, and a measured dimension near log 3 / log 2.
  await visit('#search'); await until('#search-cost', '\\d'); await until('#search-mean', '\\d');
  assert.equal(await set('gasket').getAttribute('aria-pressed'), 'true');
  assert.equal(await text('#search-full'), '8,000'); assert.equal(await text('#search-exact'), '≈ 1.585');
  const first = await number('#search-cost'); assert.ok(first > 20 && first < 400, `the first query computes ${first} distances`);
  const mean = await number('#search-mean'); assert.ok(mean > 50 && mean < 8000 / 70, `mean ${mean}`);
  const gasket = await number('#search-dim'); assert.ok(Math.abs(gasket - Math.log2(3)) < .16, `gasket ${gasket}`);
  assert.match(await text('#search-level-value'), /^16 of 16 · radius 1\/65,536$/); assert.equal(await number('#search-so-far'), first); assert.equal(await text('#search-kept'), '1');
  assert.ok(await ink('#search-canvas') > 8000, 'the set is drawn'); assert.ok(red(await colour(.625, .3125)), 'the query is drawn in red');

  // 2. The slider steps through the levels of one search. The play button runs it to the last level.
  await slider.fill('0'); assert.match(await text('#search-level-value'), /^0 of 16 · radius 1$/); assert.equal(await text('#search-net'), '1 point'); assert.equal(await number('#search-so-far'), 1); assert.equal(await number('#search-cost'), first);
  const coarse = await ink('#search-canvas');
  await slider.fill('6'); assert.match(await text('#search-level-value'), /^6 of 16 · radius 1\/64$/);
  const net = (await text('#search-net')).match(/^([\d,]+) points · × ([\d.]+)$/); assert.ok(net, await text('#search-net'));
  assert.ok(Number(net[1]) > 300 && Number(net[1]) < 900 && Number(net[2]) > 2.4 && Number(net[2]) < 3.4, `the net grows about three times for each level: ${net[0]}`);
  const midway = await number('#search-so-far'), kept = await number('#search-kept'); assert.ok(midway > 1 && midway < first && kept >= 1 && kept <= 40, `${midway} distances and ${kept} candidates at level 6`);
  assert.notEqual(await ink('#search-canvas'), coarse, 'the picture changes with the level');
  await page.locator('#fig-search .play-button').click(); assert.match(await text('#search-level-value'), /^16 of 16/); assert.equal(await number('#search-so-far'), first);

  // 3. The pointer and the arrow keys move the query. The answer stays cheap, and the red mark follows.
  await point(.25, .2); assert.ok(red(await colour(.25, .2)), 'the query follows the pointer'); assert.ok(!red(await colour(.625, .3125)));
  const moved = await number('#search-cost'); assert.ok(moved > 20 && moved < 400, `${moved}`);
  await canvas.focus(); for (let k = 0; k < 4; k++) await page.keyboard.press('ArrowRight'); for (let k = 0; k < 8; k++) await page.keyboard.press('ArrowUp');
  assert.ok(red(await colour(.25 + 4 / 64, .2 + 8 / 64)), 'the arrow keys move the query'); assert.ok(!red(await colour(.25, .2)));
  await page.keyboard.press('ArrowLeft'); await page.keyboard.press('ArrowDown'); assert.ok(red(await colour(.25 + 3 / 64, .2 + 7 / 64)));

  // 4. The circle: fast near the curve. At the centre every point is a candidate and the search computes all n distances.
  await set('circle').click(); await until('#search-cost', '\\d'); await until('#search-mean', '\\d');
  assert.equal(await set('circle').getAttribute('aria-pressed'), 'true'); assert.equal(await set('gasket').getAttribute('aria-pressed'), 'false');
  assert.ok(await number('#search-mean') < 8000 / 150); assert.ok(Math.abs(await number('#search-dim') - 1) < .06); assert.equal(await text('#search-exact'), '1');
  await point(.9, .5); const onCurve = await number('#search-cost'); assert.ok(onCurve < 100, `near the circle: ${onCurve}`);
  await page.locator('#search-centre').click(); assert.equal(await text('#search-cost'), '8,000'); assert.equal(await text('#search-kept'), '8,000'); assert.ok(red(await colour(.5, .5)));
  await canvas.focus(); await page.keyboard.press('ArrowRight'); const off = await number('#search-cost'); assert.ok(off < 4000 && off > onCurve, `one step from the centre: ${off}`);

  // 5. The square: more distances than for the gasket, still few. The measured dimension is below 2.
  await set('square').click(); await until('#search-cost', '\\d'); await until('#search-mean', '\\d');
  const square = await number('#search-mean'); assert.ok(square > mean && square < 8000 / 45, `square ${square}, gasket ${mean}`);
  const D = await number('#search-dim'); assert.ok(D > 1.7 && D < 2, `square ${D}`); assert.equal(await text('#search-exact'), '2');

  // 6. Eight dimensions: the search computes most of the distances, and the nets cannot show the dimension.
  await set('cube').click(); await until('#search-cost', '\\d'); await until('#search-mean', '\\d');
  assert.equal(await text('#search-full'), '4,000'); assert.equal(await text('#search-dim'), 'no fit'); assert.equal(await text('#search-exact'), '8');
  assert.ok(await number('#search-cost') > 2000); assert.ok(await number('#search-mean') > .8 * 4000);
  assert.match(await text('#search-level-value'), /^5 of 5/); await slider.fill('2'); assert.match(await text('#search-net'), /^673 points · × 22\.4$/);
  // the plot: six sizes for the cube, close to the line of the full scan; seven sizes for the gasket, far below it
  await page.waitForFunction(() => document.querySelectorAll('#search-plot circle').length === 6);
  const heights = () => page.locator('#search-plot circle').evaluateAll(cs => cs.map(c => Number(c.getAttribute('cy'))));
  const cube = await heights();
  await set('gasket').click(); await page.waitForFunction(() => document.querySelectorAll('#search-plot circle').length === 7);
  const low = await heights(); assert.ok(Math.min(...low) > Math.min(...cube) + 40, 'on the plot the gasket lies far below the cube');
  assert.match(await text('#search-level-value'), /^16 of 16/, 'each set keeps its own level'); assert.ok(red(await colour(.25 + 3 / 64, .2 + 7 / 64)), 'and its own query');
}
