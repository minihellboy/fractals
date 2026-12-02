// Browser checks for the exhibit "Many dimensions in one measure". Run by tests/browser-data.mjs.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-spectrum', slider = id => page.locator(`#spectrum-${id}`), kind = name => page.locator(`${fig} [data-cascade="${name}"]`), scale = name => page.locator(`${fig} [data-bars="${name}"]`);
  // the two numbers of a reading: the measured value, then the value of the curve
  const pair = async id => (await text(`#spectrum-${id}`)).replace(/−/g, '-').match(/-?\d+\.\d+/g).map(Number);
  const readings = async () => Object.fromEntries(await Promise.all(['alpha', 'f', 'd0', 'd1', 'd2'].map(async id => [id, await pair(id)])));
  // a number that changes when the picture of a canvas changes, also when the same bars only change places
  const print = id => slider(id).evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let h = 0; for (let i = 0; i < d.length; i += 4) h = (h * 31 + d[i] + 7 * d[i + 2]) % 1000000007; return h; });
  // the number of pixels that are not paper in the part of a canvas between two fractions of its width
  const inkIn = (id, from, to) => slider(id).evaluate((c, [from, to]) => { const x = Math.round(from * c.width), w = Math.round((to - from) * c.width), d = c.getContext('2d').getImageData(x, 0, w, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i] < 215 || d[i + 2] < 215) n++; return n; }, [from, to]);
  const near = (a, b, tolerance, message) => assert.ok(Math.abs(a - b) <= tolerance, `${message}: ${a} is not within ${tolerance} of ${b}`);
  const circles = () => page.locator('#spectrum-plot circle').count(), lines = () => page.locator('#spectrum-plot polyline').count();
  // the colour of one pixel of a canvas
  const colourAt = (id, x, y) => slider(id).evaluate((c, [x, y]) => [...c.getContext('2d').getImageData(x, y, 1, 1).data.slice(0, 3)], [x, y]);
  const ochre = [161, 76, 35], blue = [49, 94, 180];

  // 1. The first state: fixed order, p = 0.7, 8 steps, q = 2. The answers are known in closed form:
  //    t = 0.49 / 0.58, α = −t log₂ 0.7 − (1 − t) log₂ 0.3 = 0.704, f = H(t) = 0.623, D₁ = H(0.7) = 0.881, D₂ = −log₂ 0.58 = 0.786.
  await visit('#spectrum'); await until('#spectrum-alpha', '\\d');
  assert.equal(await kind('fixed').getAttribute('aria-pressed'), 'true'); assert.equal(await scale('linear').getAttribute('aria-pressed'), 'true');
  assert.equal(await text('#spectrum-p-value'), 'p = 0.70'); assert.equal(await text('#spectrum-n-value'), '256 intervals'); assert.equal(await text('#spectrum-q-value'), 'q = 2');
  assert.equal(await text('#spectrum-mass-title'), 'Density of the mass after 8 steps');
  const start = await readings();
  assert.deepEqual(start, {alpha: [.704, .704], f: [.623, .623], d0: [1, 1], d1: [.881, .881], d2: [.786, .786]});
  assert.equal(await text('#spectrum-half'), 'half of it comes from 7 of 256');
  assert.ok(await page.locator('#spectrum-new').isHidden(), 'a fixed cascade has no other sample');
  assert.ok(await ink('#spectrum-mass') > 20000, 'the bars of the mass are drawn'); assert.ok(await ink('#spectrum-share') > 1500, 'the bars of the shares are drawn');
  assert.equal(await circles(), 23, '21 measured points, the point of the curve and the measured point for q');
  assert.equal(await lines(), 3, 'the line f = 0 and the two pieces of the curve');
  assert.match(await text('#spectrum-note'), /measured points lie on the curve/);
  const box = await page.locator(fig).boundingBox(); assert.ok(box.height <= 880, `the figure is ${box.height} pixels high`);
  for (const id of ['mass', 'share']) assert.ok((await slider(id).getAttribute('aria-label')).length > 20);

  // 2. The order q. At q = 1 the point is on the line f = α, and both are D₁. At q = 0 it is the top of the curve.
  await slider('q').fill('1'); assert.equal(await text('#spectrum-q-value'), 'q = 1');
  assert.deepEqual(await pair('alpha'), [.881, .881]); assert.deepEqual(await pair('f'), [.881, .881]); assert.deepEqual(await pair('d1'), [.881, .881]);
  await slider('q').fill('0'); assert.deepEqual(await pair('f'), [1, 1]); assert.deepEqual(await pair('alpha'), [1.126, 1.126]);   // α(0) = −(log₂ 0.7 + log₂ 0.3) / 2
  assert.equal(await text('#spectrum-half'), 'half of it comes from 128 of 256');                                                   // at q = 0 every interval counts the same
  // A large q leaves one interval, the densest, at the left end. A negative q leaves the thinnest, at the right end.
  await slider('q').fill('5'); assert.equal(await text('#spectrum-half'), 'half of it comes from 1 of 256'); assert.deepEqual(await pair('alpha'), [.532, .532]);
  assert.ok(await inkIn('share', 0, .05) > 20 * await inkIn('share', .95, 1), 'at q = 5 the share is at the left end');
  await slider('q').fill('-5'); assert.equal(await text('#spectrum-q-value'), 'q = −5'); assert.equal(await text('#spectrum-half'), 'half of it comes from 1 of 256');
  assert.deepEqual(await pair('alpha'), [1.72, 1.72]); assert.deepEqual(await pair('f'), [.108, .108]);
  assert.ok(await inkIn('share', .95, 1) > 20 * await inkIn('share', 0, .05), 'at q = −5 the share is at the right end');

  // 3. The weight p. With p = 0.5 the mass is even: one point (1, 1), and bars of one height over the whole picture.
  await slider('p').fill('0.5'); assert.equal(await text('#spectrum-p-value'), 'p = 0.50');
  assert.deepEqual(await readings(), {alpha: [1, 1], f: [1, 1], d0: [1, 1], d1: [1, 1], d2: [1, 1]});
  assert.equal(await text('#spectrum-half'), 'half of it comes from 128 of 256');
  assert.equal(await lines(), 1, 'one point and no curve'); assert.equal(await circles(), 23); assert.match(await text('#spectrum-note'), /the one point \(1, 1\)/);
  const canvasArea = await slider('mass').evaluate(c => c.width * c.height); assert.ok(await ink('#spectrum-mass') > .85 * canvasArea, 'even bars fill the picture');
  await slider('p').fill('0.7'); await slider('q').fill('2'); assert.deepEqual(await readings(), start);

  // 4. The steps n. The sums are exact powers, so the readings do not depend on n. The play button runs to the last step.
  await slider('n').fill('5'); assert.equal(await text('#spectrum-n-value'), '32 intervals'); assert.equal(await text('#spectrum-mass-title'), 'Density of the mass after 5 steps');
  assert.deepEqual(await readings(), start);
  // the shares at q = 2 are 0.49^k 0.09^(5 − k) / 0.58^5: 0.430 for the densest interval and 0.079 for each of the next five
  assert.equal(await text('#spectrum-half'), 'half of it comes from 2 of 32');
  await slider('n').fill('1'); assert.equal(await text('#spectrum-n-value'), '2 intervals'); assert.equal(await text('#spectrum-mass-title'), 'Density of the mass after 1 step'); assert.deepEqual(await readings(), start);
  await page.locator(`${fig} .play-button`).click(); await until('#spectrum-n-value', '^4,096 intervals$');
  assert.equal(await slider('n').inputValue(), '12'); assert.deepEqual(await readings(), start); assert.equal(await circles(), 23);
  await slider('n').fill('8'); assert.equal(await text('#spectrum-half'), 'half of it comes from 7 of 256');

  // 5. The scale of the bars changes the upper picture only.
  const linear = await print('mass'), sharePrint = await print('share');
  await scale('log').click(); assert.equal(await scale('log').getAttribute('aria-pressed'), 'true'); assert.equal(await scale('linear').getAttribute('aria-pressed'), 'false');
  const logarithmic = await print('mass'); assert.notEqual(logarithmic, linear); assert.equal(await print('share'), sharePrint); assert.deepEqual(await readings(), start);
  assert.ok(await ink('#spectrum-mass') > 3 * 20000, 'on the logarithmic scale the thin intervals have long bars too');
  // the densest interval is the first one: its bar goes up from the line of density 1 and is ochre. The thinnest is the last one: down and blue.
  assert.deepEqual(await colourAt('mass', 1, 100), ochre); assert.deepEqual(await colourAt('mass', 1022, 500), blue);
  assert.deepEqual(await colourAt('share', 1, 300), ochre, 'at q = 2 the densest interval has the largest share');
  await scale('linear').click(); assert.equal(await print('mass'), linear); assert.equal(await scale('linear').getAttribute('aria-pressed'), 'true');

  // 6. Random order: the same masses in other places. The picture changes, and no reading changes.
  await kind('order').click(); assert.equal(await kind('order').getAttribute('aria-pressed'), 'true'); assert.equal(await kind('fixed').getAttribute('aria-pressed'), 'false');
  assert.ok(await page.locator('#spectrum-new').isVisible());
  const shuffled = await print('mass'); assert.notEqual(shuffled, linear);
  assert.deepEqual(await readings(), start); assert.equal(await text('#spectrum-half'), 'half of it comes from 7 of 256'); assert.match(await text('#spectrum-note'), /Only their places differ/);
  await page.locator('#spectrum-new').click(); assert.notEqual(await print('mass'), shuffled); assert.deepEqual(await readings(), start);

  // 7. Random multiplier: one sample against the curve of the mean. In the middle they agree. Beyond the critical order they do not.
  await kind('multiplier').click(); assert.equal(await kind('multiplier').getAttribute('aria-pressed'), 'true');
  assert.equal(await text('#spectrum-p-value'), 'W between 0.30 and 0.70'); assert.match(await text('#spectrum-note'), /between −5\.5 and 7\.4/);
  await slider('n').fill('12'); await slider('q').fill('1');
  let [measured, curve] = await pair('alpha'); near(measured, curve, .06, 'α at q = 1'); near(curve, .961, .0011, 'the curve at q = 1');
  assert.deepEqual(await pair('d0'), [1, 1]);   // every sample has 2^k intervals with mass at step k
  [measured, curve] = await pair('d2'); near(measured, curve, .06, 'D₂');
  assert.equal(await circles(), 23);
  await slider('p').fill('0.9'); assert.equal(await text('#spectrum-p-value'), 'W between 0.10 and 0.90'); assert.match(await text('#spectrum-note'), /between −1\.9 and 4\.0/);
  await slider('q').fill('-5');
  const [alphaMeasured, alphaCurve] = await pair('alpha'), [fMeasured, fCurve] = await pair('f');
  near(alphaCurve, 2.962, .0011, 'the curve at q = −5'); assert.ok(fCurve < -2, `the curve is far below 0 there: ${fCurve}`);
  assert.ok(alphaMeasured < alphaCurve - .5, `the sample does not reach the exponent of the curve: ${alphaMeasured}`); assert.ok(fMeasured > -.05 && fMeasured < .4, `the measured f stays near 0: ${fMeasured}`);
  assert.ok(await number('#spectrum-half') <= 2, 'one or two intervals carry half of the sum'); assert.match(await text('#spectrum-half'), /of 4,096$/);
  assert.equal(await circles(), 22, 'the point of the curve is below the picture and is not drawn'); assert.match(await text('#spectrum-note'), /below the picture/);
  const sample = await print('mass'); await page.locator('#spectrum-new').click();
  assert.notEqual(await print('mass'), sample); const [other, sameCurve] = await pair('alpha');
  assert.notEqual(other, alphaMeasured, 'another sample gives another measured value'); assert.equal(sameCurve, alphaCurve); assert.ok(other < alphaCurve - .5);

  // 8. Each control answers fast enough: the slowest change, a new weight with 4,096 intervals, takes less than 100 ms.
  const times = await page.evaluate(() => [.8, .85, .9].map(value => { const input = document.querySelector('#spectrum-p'), from = performance.now(); input.value = value; input.dispatchEvent(new Event('input', {bubbles: true})); return performance.now() - from; }));
  assert.ok(Math.min(...times) < 100, `a change of p takes ${times.map(t => Math.round(t)).join(', ')} ms`);

  // 9. Back to the fixed order: exact again, and no other sample.
  await kind('fixed').click(); await slider('p').fill('0.7'); await slider('n').fill('8'); await slider('q').fill('2');
  assert.deepEqual(await readings(), start); assert.ok(await page.locator('#spectrum-new').isHidden()); assert.equal(await print('mass'), linear);
}
