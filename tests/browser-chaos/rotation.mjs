// Browser check of the exhibit "Order without chaos". It uses every control once and tests the readings.
// The page runs with reduced motion, so a play button moves its slider to the end of the range at once.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-rotation', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  // the careful staircase and the part covered by steps are computed over several frames
  const done = () => page.waitForFunction(s => document.querySelector(s).dataset.state === 'done', fig);
  const picture = () => page.locator('#rotation-canvas').evaluate(c => c.toDataURL());
  const set = async (sel, value) => { await page.locator(sel).fill(String(value)); await done(); };
  const playOf = id => page.locator(`${fig} label[for="${id}"] + .play-button`);

  // The first drawing: the rotation by the golden mean, 12 points, K = 0.
  await done();
  assert.equal(await pressedOf('[data-omega="golden"]'), 'true');
  assert.equal(await text('#rotation-omega-value'), 'Ω = 0.618034'); assert.equal(await text('#rotation-n-value'), 'n = 12');
  assert.equal(await text('#rotation-k-value'), 'K = 0.00'); assert.equal(await text('#rotation-zoom-value'), '× 1');
  assert.equal(await text('#rotation-rho'), '0.618034, no cycle up to period 400');
  assert.equal(await text('#rotation-gaps'), '3: 0.0557, 0.0902, 0.1459'); assert.match(await text('#rotation-gaps-label'), /12 points/);
  assert.match(await text('#rotation-step'), /^none: for K = 0/); assert.equal(await text('#rotation-cover'), '0 %');
  assert.equal(await text('#rotation-ratio'), '−2.6180', 'K = 0: the ratio of Fibonacci differences is −φ²');
  assert.ok(await ink('#rotation-canvas') > 8000, 'the canvas shows the circle and the staircase');
  assert.equal(await page.locator('#rotation-tongues polyline').count(), 23, '11 tongues with two sides each, and the dashed line of K');

  // The number of points: 13 is a Fibonacci number, so there are only two gap lengths.
  await set('#rotation-n', 13);
  assert.equal(await text('#rotation-n-value'), 'n = 13'); assert.equal(await text('#rotation-gaps'), '2: 0.0557, 0.0902');
  await playOf('rotation-n').click(); await done();
  assert.equal(await text('#rotation-n-value'), 'n = 300'); assert.equal(await text('#rotation-gaps'), '3: 0.0019, 0.0031, 0.0050');
  const [a, b, c] = (await text('#rotation-gaps')).split(': ')[1].split(', ').map(Number);
  near(c, a + b, 1.5e-4, 'the largest gap is the sum of the other two');

  // A fraction: the orbit has period 3, and the 300 points sit on three places.
  await click('[data-omega="third"]'); await done();
  assert.equal(await pressedOf('[data-omega="third"]'), 'true'); assert.equal(await pressedOf('[data-omega="golden"]'), 'false');
  assert.equal(await text('#rotation-rho'), '1/3 = 0.333333, a cycle of 3'); assert.equal(await text('#rotation-gaps'), '1: 0.3333');
  await click('[data-omega="root2"]'); await done();
  assert.equal(await text('#rotation-omega-value'), 'Ω = 0.414214'); assert.equal(await text('#rotation-rho'), '0.414214, no cycle up to period 400');

  // Bending: K = 0.5. The point 1/3 is now on a step, but not on the step 1/3.
  await click('[data-omega="third"]'); await set('#rotation-k', .5);
  assert.equal(await text('#rotation-k-value'), 'K = 0.50'); assert.equal(await text('#rotation-cover'), '19.2 %');
  assert.equal(await text('#rotation-ratio'), '−2.6180', 'below K = 1 the ratio is still −φ²');
  assert.match(await text('#rotation-gaps'), /^\d+ different lengths$/);
  // the play button of K runs to K = 1
  const before = await picture();
  await playOf('rotation-k').click(); await done();
  assert.equal(await text('#rotation-k-value'), 'K = 1.00'); assert.equal(await text('#rotation-cover'), '65.0 %');
  assert.equal(await text('#rotation-ratio'), '−2.8336');
  assert.equal(await text('#rotation-rho'), '8/25 = 0.320000, a cycle of 25');
  assert.equal(await text('#rotation-step'), '8/25, from 0.33330 to 0.33353, width 0.0002277');
  assert.notEqual(await picture(), before, 'the staircase has changed');

  // The slider for Ω: the middle of the step 1/2.
  await set('#rotation-omega', .5);
  assert.equal(await pressedOf('[data-omega="third"]'), 'false');
  assert.equal(await text('#rotation-rho'), '1/2 = 0.500000, a cycle of 2');
  assert.equal(await text('#rotation-step'), '1/2, from 0.46302 to 0.53698, width 0.07397');
  assert.equal(await page.locator('#rotation-tongues polyline[stroke="var(--ochre)"]').count(), 2, 'the tongue 1/2 is marked');
  await click('[data-omega="twofifths"]'); await done();
  assert.equal(await text('#rotation-omega-value'), 'Ω = 0.400000'); assert.match(await text('#rotation-rho'), /^0\.39\d+, no cycle up to period 400$/);

  // Drag on the staircase: at the far left Ω is on the step 0, which has width K/π.
  const box = await page.locator('#rotation-canvas').boundingBox(), scale = box.width / 640;
  await page.mouse.move(box.x + 80 * scale, box.y + 700 * scale); await page.mouse.down();
  await page.mouse.move(box.x + 100 * scale, box.y + 700 * scale); await page.mouse.up(); await done();
  near(await number('#rotation-omega-value'), 30 / 546, .002, 'Ω follows the pointer');
  assert.equal(await text('#rotation-rho'), '0/1 = 0.000000, a cycle of 1');
  assert.equal(await text('#rotation-step'), '0/1, from −0.15915 to 0.15915, width 0.3183');
  // the arrow keys move Ω by one column, 1/600 of the window
  const omega = await number('#rotation-omega-value');
  await page.locator('#rotation-canvas').focus(); await page.keyboard.press('ArrowRight'); await page.keyboard.press('ArrowRight'); await done();
  near(await number('#rotation-omega-value'), omega + 2 / 600, 2e-6, 'two steps to the right');

  // The golden rotation number at K = 1, and a zoom around it.
  await click('[data-omega="locked"]'); await done();
  assert.equal(await pressedOf('[data-omega="locked"]'), 'true');
  assert.equal(await text('#rotation-omega-value'), 'Ω = 0.606661'); assert.match(await text('#rotation-rho'), /^0\.6180\d+, no cycle up to period 400$/);
  assert.match(await text('#rotation-step'), /^none with period up to 400/);
  const whole = await picture();
  await set('#rotation-zoom', 6);
  assert.equal(await text('#rotation-zoom-value'), '× 64'); assert.notEqual(await picture(), whole, 'the zoomed staircase');
  assert.ok(await ink('#rotation-canvas') > 8000);
  await set('#rotation-zoom', 0); assert.equal(await text('#rotation-zoom-value'), '× 1');
  assert.equal(await page.locator(fig).getAttribute('data-state'), 'done');
}
