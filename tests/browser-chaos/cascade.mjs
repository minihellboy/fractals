// Browser check of the exhibit "Doubling without end". It uses every control once and tests the readings.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-cascade', DELTA = 4.669201609102990, ALPHA = 2.502907875095892;
  const done = () => page.waitForSelector(`${fig}[data-state="done"]`, {timeout: 30000});
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const cell = (n, k) => page.locator(`#cascade-table tbody tr[data-n="${n}"] td`).nth(k).textContent();
  const view = async () => (await text('#cascade-view-p')).split(' to ').map(Number);
  const height = async () => (await text('#cascade-view-x')).split(' to ').map(Number);
  const picture = () => page.locator('#cascade-canvas').evaluate(c => c.toDataURL());
  // the corners of the diagram on the screen; the layout of the figure puts it 40 px from the left, 22 px from the top,
  // and 30 px above the strip, which takes the lowest 16% of the canvas above a band of 24 px
  const box = async () => {
    const b = await page.locator('#cascade-canvas').boundingBox(), left = b.x + 40, right = b.x + b.width - 8, top = b.y + 22, bottom = b.y + b.height - 24 - .16 * b.height - 30;
    return {left, right, top, bottom, at: (u, w) => [left + u * (right - left), top + w * (bottom - top)]};
  };

  // The first drawing: the logistic map, the whole diagram, the row R1 chosen.
  await done();
  assert.equal(await pressedOf('[data-map="logistic"]'), 'true'); assert.equal(await pressedOf('[data-view="whole"]'), 'true');
  assert.equal(await text('#cascade-k-value'), 'k = 0.00');
  assert.deepEqual(await view(), [2.8, 4]); assert.deepEqual(await height(), [0, 1]);
  assert.equal(await text('#cascade-magnification'), '× 1.00 and × 1.00');
  assert.equal(await page.locator('#cascade-back').isDisabled(), true);
  assert.ok(await ink('#cascade-canvas') > 20000, 'the canvas shows the diagram and the strip');
  // the table: R0 = 2 and R1 = 1 + √5 exactly, R2 by Newton's method, and ratios that approach δ
  assert.equal(await page.locator('#cascade-table tbody tr').count(), 13);
  assert.equal(await cell(0, 0), '2.0000000000'); assert.equal(await cell(1, 0), (1 + Math.sqrt(5)).toFixed(10)); assert.equal(await cell(2, 0), '3.4985616993');
  assert.equal(await cell(1, 1), '1.236'); assert.equal(await cell(1, 2), '—');
  near(Number(await cell(2, 2)), 4.708943, 1e-6, 'the first ratio'); near(Number(await cell(12, 2)), DELTA, 5e-6, 'the last ratio');
  near(await number('#cascade-ratio'), DELTA, 5e-6, 'the reading of the last ratio'); assert.match(await text('#cascade-ratio-label'), /n = 12/);
  near(await number('#cascade-end'), 3.5699456718709449, 2e-11, 'R∞ against OEIS A098587');
  assert.equal(await text('#cascade-chosen'), '3.2360679775 ↔ −1.0000000000');
  assert.equal(await page.locator('#cascade-table tr.active').getAttribute('data-n'), '1');

  // A row of the table: R3 and its c.
  let before = await picture();
  await page.locator('#cascade-table tr[data-n="3"] button').click();
  assert.equal(await page.locator('#cascade-table tr.active').getAttribute('data-n'), '3'); assert.equal(await page.locator('#cascade-table tr[data-n="3"] button').getAttribute('aria-pressed'), 'true');
  assert.match(await text('#cascade-chosen-label'), /R3 and its c/);
  const R3 = 3.5546408627688, c3 = R3 / 2 - R3 * R3 / 4;
  assert.equal(await text('#cascade-chosen'), `${R3.toFixed(10)} ↔ ${c3.toFixed(10).replace('-', '−')}`);
  assert.notEqual(await picture(), before, 'the ochre line moves');

  // The slider zooms toward (R∞, ½): narrower by δ across and by |α| upward at each step.
  await page.locator('#cascade-k').fill('1'); await done();
  assert.equal(await text('#cascade-k-value'), 'k = 1.00'); assert.equal(await text('#cascade-magnification'), '× 4.67 and × 2.50');
  let [p0, p1] = await view(); near(p1 - p0, 1.2 / DELTA, 2e-4, 'width at k = 1'); assert.ok(p0 < 3.5699 && p1 > 3.57);
  let [x0, x1] = await height(); near(x1 - x0, 1 / ALPHA, 2e-3, 'height at k = 1'); near((x0 + x1) / 2, .5, 1e-3, 'centred at ½');
  assert.equal(await pressedOf('[data-view="whole"]'), 'false'); assert.equal(await pressedOf('[data-view="three"]'), 'false');
  // the play button: with reduced motion it goes to the end of the range, k = 5
  await page.locator(`${fig} .play-button`).click(); await done();
  assert.equal(await text('#cascade-k-value'), 'k = 5.00'); assert.equal(await page.locator('#cascade-k').inputValue(), '5');
  const magnification = (await text('#cascade-magnification')).replace(/,/g, '').match(/[\d.]+/g).map(Number);
  near(magnification[0], DELTA ** 5, 1, 'magnification across at k = 5'); near(magnification[1], ALPHA ** 5, .1, 'magnification upward at k = 5');
  [p0, p1] = await view(); assert.ok(p0 < 3.56994567 && p1 > 3.56994568, `the view still holds R∞: ${p0} to ${p1}`);
  assert.ok(await ink('#cascade-canvas') > 8000, 'the deep view is not empty');

  // The window of period 3.
  await page.locator('#fig-cascade [data-view="three"]').click(); await done();
  assert.equal(await pressedOf('[data-view="three"]'), 'true'); assert.equal(await text('#cascade-k-value'), 'k = 0.00');
  assert.equal(await text('#cascade-view-p'), '3.8270 to 3.8580'); assert.equal(await page.locator('#cascade-back').isDisabled(), false);

  // Drag a rectangle: the middle half of the view in both directions.
  let b = await box(); const [ax, ay] = b.at(.25, .25), [bx, by] = b.at(.75, .75);
  await page.mouse.move(ax, ay); await page.mouse.down(); await page.mouse.move((ax + bx) / 2, (ay + by) / 2); await page.mouse.move(bx, by); await page.mouse.up(); await done();
  [p0, p1] = await view(); near(p0, 3.827 + .25 * .031, .0008, 'left side of the rectangle'); near(p1, 3.827 + .75 * .031, .0008, 'right side of the rectangle');
  [x0, x1] = await height(); near(x0, .435 + .25 * .13, .006, 'bottom of the rectangle'); near(x1, .435 + .75 * .13, .006, 'top of the rectangle');
  assert.equal(await pressedOf('[data-view="three"]'), 'false');

  // Back returns to the window of period 3.
  await page.locator('#cascade-back').click(); await done();
  assert.equal(await text('#cascade-view-p'), '3.8270 to 3.8580'); assert.equal(await pressedOf('[data-view="three"]'), 'true');

  // A click zooms in by 2 around the point.
  b = await box(); await page.mouse.click(...b.at(.5, .5)); await done();
  [p0, p1] = await view(); near(p1 - p0, .031 / 2, 2e-4, 'a click halves the width'); near((p0 + p1) / 2, 3.8425, 4e-4, 'around the point clicked');

  // The whole diagram again.
  await page.locator('#fig-cascade [data-view="whole"]').click(); await done();
  assert.deepEqual(await view(), [2.8, 4]); assert.equal(await pressedOf('[data-view="whole"]'), 'true');

  // The sine map: other parameters, the same ratio.
  before = await picture();
  await page.locator('#fig-cascade [data-map="sine"]').click(); await done();
  assert.equal(await pressedOf('[data-map="sine"]'), 'true'); assert.equal(await pressedOf('[data-map="logistic"]'), 'false');
  assert.deepEqual(await view(), [.7, 1]); assert.equal(await text('#cascade-view-p-label'), 'View in a');
  assert.equal(await cell(0, 0), '0.5000000000'); near(Number(await cell(1, 0)), .7777337662, 1e-10, 'A1');
  near(Number(await cell(12, 2)), DELTA, 5e-6, 'the last ratio of the sine map'); near(await number('#cascade-end'), .8655792688, 1e-9, 'end of the cascade of the sine map');
  assert.equal(await text('#cascade-chosen'), Number(await cell(3, 0)).toFixed(10), 'no c for the sine map');
  assert.equal(await page.locator('#cascade-back').isDisabled(), true);
  assert.notEqual(await picture(), before);

  // Back to the logistic map, where the figure started.
  await page.locator('#fig-cascade [data-map="logistic"]').click(); await done();
  assert.equal(await cell(1, 0), '3.2360679775'); assert.equal(await page.locator(fig).getAttribute('data-state'), 'done');
}
