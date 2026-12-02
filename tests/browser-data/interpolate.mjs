// Browser check of the exhibit "A curve through the data that stays rough". It uses every control once and tests the readings.
// The data sets and the records are fixed, so the numbers repeat.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-interpolate', click = sel => page.locator(`${fig} ${sel}`).click(), slide = (id, value) => page.locator(id).fill(String(value));
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const picture = () => page.locator('#interpolate-canvas').evaluate(c => c.toDataURL());
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const readings = async () => ({sum: await text('#interpolate-sum'), formula: await number('#interpolate-formula'), measured: await number('#interpolate-measured'), stored: await text('#interpolate-stored')});
  const heights = async () => (await page.locator('#interpolate-canvas').getAttribute('aria-label')).match(/Heights of the data points: (.*)\.$/)[1].split(', ').map(Number);
  const errors = async () => ({drawn: await number('#interpolate-error'), polygon: await number('#interpolate-error-polygon'), spline: await number('#interpolate-error-spline')});
  // the solution D of Σ |d_i| a_i^(D − 1) = 1, found here without the code of the page
  const solve = (a, d) => { let lo = 1, hi = 2; for (let k = 0; k < 60; k++) { const D = (lo + hi) / 2; if (d.reduce((s, v, i) => s + Math.abs(v) * a[i] ** (D - 1), 0) > 1) lo = D; else hi = D; } return (lo + hi) / 2; };
  const widths = [.3, .2, .3, .2];

  // The first drawing: five points at unequal distances, all factors 0.5, the last stage.
  assert.equal(await pressedOf('[data-preset="five"]'), 'true'); assert.equal(await pressedOf('#interpolate-spline'), 'false');
  assert.equal(await text('#interpolate-stage-value'), '7 of 7'); assert.equal(await text('#interpolate-interval-value'), 'all 4 intervals'); assert.equal(await text('#interpolate-d-value'), '0.50');
  const first = await readings();
  assert.equal(first.sum, '2.00'); assert.equal(first.stored, '14 / 65,537');
  near(first.formula, solve(widths, [.5, .5, .5, .5]), .0006, 'the formula for unequal intervals');
  near(first.measured, first.formula, .1, 'the measurement on the last stage'); assert.ok(first.measured < first.formula, 'the measurement reads low for a rough graph');
  assert.ok(await ink('#interpolate-canvas') > 3000, 'the canvas shows the graph');
  assert.equal(await page.locator('#interpolate-plot circle').count(), 11, 'box sizes from 1 to 1,024 cells');
  assert.deepEqual(await heights(), [.2, .62, .3, .8, .45]);
  assert.ok(await page.locator('#interpolate-record').isHidden(), 'the controls of the record are hidden');

  // The factor slider. With d = 0 the curve is the polygon. With d = 0.25 the sum of the moduli is 1, and the formula still gives 1.
  const rough = await picture();
  await slide('#interpolate-d', 0);
  let r = await readings();
  assert.equal(r.sum, '0.00'); assert.equal(r.formula, 1); near(r.measured, 1, .05, 'the polygon'); assert.equal(await text('#interpolate-d-value'), '0.00');
  assert.notEqual(await picture(), rough);
  await slide('#interpolate-d', .25); r = await readings(); assert.equal(r.sum, '1.00'); assert.equal(r.formula, 1);
  await slide('#interpolate-d', .5); assert.deepEqual(await readings(), first); assert.equal(await picture(), rough);

  // The stage slider: stage 0 is the polygon through the 5 points, and it reads near 1 although the formula does not change.
  await slide('#interpolate-stage', 0);
  r = await readings();
  assert.equal(await text('#interpolate-stage-value'), '0 of 7'); assert.equal(r.stored, '14 / 5'); assert.equal(r.formula, first.formula); near(r.measured, 1, .05, 'stage 0');
  await slide('#interpolate-stage', 2); r = await readings(); assert.equal(r.stored, '14 / 65'); assert.ok(r.measured < first.measured - .05, `a low stage reads lower: ${r.measured}`);
  // Play: with reduced motion the slider jumps to the last stage.
  await click('.play-button');
  assert.equal(await text('#interpolate-stage-value'), '7 of 7'); assert.deepEqual(await readings(), first);

  // The slider for the interval: the factor of interval 2 alone becomes −0.3.
  await slide('#interpolate-interval', 2);
  assert.equal(await text('#interpolate-interval-value'), 'interval 2 of 4'); assert.equal(await text('#interpolate-d-value'), 'd₂ = 0.50');
  assert.notEqual(await picture(), rough, 'the piece over the chosen interval is marked');
  await slide('#interpolate-d', -.3);
  r = await readings();
  assert.equal(await text('#interpolate-d-value'), 'd₂ = −0.30'); assert.equal(r.sum, '1.80'); near(r.formula, solve(widths, [.5, .3, .5, .5]), .0006, 'the formula with one factor changed');
  await slide('#interpolate-interval', 0);
  assert.equal(await text('#interpolate-interval-value'), 'all 4 intervals'); assert.equal(await text('#interpolate-d-value'), '0.50, −0.30, 0.50, 0.50');

  // A click between two data points chooses that interval. A second click gives all intervals again.
  const box = await page.locator('#interpolate-canvas').boundingBox(), left = box.x + 1 + 38, width = box.width - 2 - 50;
  await page.mouse.click(left + .9 * width, box.y + 30);
  assert.equal(await text('#interpolate-interval-value'), 'interval 4 of 4'); assert.equal(await text('#interpolate-d-value'), 'd₄ = 0.50');
  await page.mouse.click(left + .9 * width, box.y + 30);
  assert.equal(await text('#interpolate-interval-value'), 'all 4 intervals');

  // The switch for the cubic spline adds a curve and changes no reading.
  const before = await picture(), kept = await readings();
  await click('#interpolate-spline'); assert.equal(await pressedOf('#interpolate-spline'), 'true');
  assert.notEqual(await picture(), before); assert.deepEqual(await readings(), kept);
  await click('#interpolate-spline'); assert.equal(await pressedOf('#interpolate-spline'), 'false'); assert.equal(await picture(), before);

  // Takagi: two intervals, both factors a = 0.7, dimension 2 + log a / log 2.
  await click('[data-preset="takagi"]'); assert.equal(await pressedOf('[data-preset="takagi"]'), 'true'); assert.equal(await pressedOf('[data-preset="five"]'), 'false');
  r = await readings();
  assert.equal(r.sum, '1.40'); assert.equal(r.stored, '8 / 8,193'); assert.equal(await text('#interpolate-stage-value'), '12 of 12');
  near(r.formula, 2 + Math.log2(.7), .0006, 'Takagi, a = 0.7'); near(r.measured, r.formula, .1, 'Takagi, measured');
  assert.deepEqual(await heights(), [0, .5, 0]);
  await slide('#interpolate-d', .9); near((await readings()).formula, 2 + Math.log2(.9), .0006, 'Takagi, a = 0.9');
  // a = 1/4 is the parabola: the formula gives 1 and the measurement is near 1
  await slide('#interpolate-d', .25); r = await readings(); assert.equal(r.formula, 1); near(r.measured, 1, .05, 'the parabola');
  await slide('#interpolate-d', .7);

  // The arrow keys. Left and right choose a data point, up and down move it by 0.02.
  await page.locator('#interpolate-canvas').focus();
  await page.keyboard.press('ArrowUp'); assert.deepEqual(await heights(), [.02, .5, 0]);
  await page.keyboard.press('ArrowDown'); await page.keyboard.press('ArrowDown'); assert.deepEqual(await heights(), [0, .5, 0], 'a height stays between 0 and 1');
  await page.keyboard.press('ArrowRight'); await page.keyboard.press('ArrowRight'); await page.keyboard.press('ArrowLeft');
  for (let k = 0; k < 25; k++) await page.keyboard.press('ArrowDown');
  // The three points are now on one line. The function is that line, and the dimension is 1 for any factors.
  assert.deepEqual(await heights(), [0, 0, 0]);
  r = await readings(); assert.equal(r.sum, '1.40'); assert.equal(r.formula, 1); near(r.measured, 1, .02, 'a straight line');

  // Dragging. The picture of the flat line spans heights from −0.57 to 0.57, so the middle point is at the centre of the frame.
  const frame = await page.locator('#interpolate-canvas').boundingBox(), top = frame.y + 1 + 12, bottom = frame.y + frame.height - 1 - 27;
  const at = [frame.x + 1 + 38 + .5 * (frame.width - 2 - 50), (top + bottom) / 2];
  await page.mouse.move(at[0], at[1]); await page.mouse.down(); await page.mouse.move(at[0], at[1] - 50, {steps: 4}); await page.mouse.move(at[0], at[1] - 100, {steps: 4});
  const lifted = (await heights())[1];
  near(lifted, 100 * 1.14 / (bottom - top), .011, 'the point follows the pointer');
  await page.mouse.up();
  assert.deepEqual(await heights(), [0, lifted, 0]);
  near((await readings()).formula, 2 + Math.log2(.7), .0006, 'off the line, the dimension of the formula is back');

  // Two factors zero: the formula gives the box-counting dimension 1 + log 1.5 / log 4. The measurement reads higher.
  await click('[data-preset="zero"]');
  r = await readings();
  assert.equal(r.sum, '1.50'); assert.equal(await text('#interpolate-d-value'), '0.80, 0.70, 0.00, 0.00'); assert.deepEqual(await heights(), [0, 0, 0, 1, 0]);
  near(r.formula, 1 + Math.log(1.5) / Math.log(4), .0006, 'two factors zero'); assert.ok(r.measured > r.formula + .05 && r.measured < 1.45, `two factors zero, measured: ${r.measured}`);

  // A rough record of 257 samples, 9 of them as data points, the factors fitted by least squares.
  await click('[data-preset="record"]');
  assert.ok(await page.locator('#interpolate-record').isVisible()); assert.ok(await page.locator('#interpolate-hint').isHidden());
  assert.equal(await text('#interpolate-n-value'), '9 of 257 samples'); assert.equal(await text('#interpolate-how'), 'fitted'); assert.equal(await text('#interpolate-stage-value'), '4 of 4');
  assert.equal(await text('#interpolate-stored'), '26 / 32,769'); assert.equal(await text('#interpolate-interval-value'), 'all 8 intervals');
  const fitted = await errors();
  near(fitted.drawn, .0313, .00011, 'error of the fitted function'); near(fitted.polygon, .0382, .00011, 'error of the polygon'); near(fitted.spline, .035, .00011, 'error of the spline');
  // stage 0 of the construction is the polygon
  await slide('#interpolate-stage', 0); assert.equal((await errors()).drawn, fitted.polygon); await slide('#interpolate-stage', 4); assert.deepEqual(await errors(), fitted);
  // the data points of a record do not move: the key marks the first point and changes nothing else
  const still = await picture();
  await page.locator('#interpolate-canvas').focus(); await page.keyboard.press('ArrowUp'); assert.deepEqual(await errors(), fitted);
  assert.match(await page.locator('#interpolate-canvas').getAttribute('aria-label'), /9 of its samples\. These data points do not move\.$/);
  // Factors set by hand are worse than the fitted ones. The button fits them again.
  await slide('#interpolate-d', .6);
  assert.equal(await text('#interpolate-how'), 'set by hand'); assert.equal(await text('#interpolate-sum'), '4.80');
  assert.ok((await errors()).drawn > 2 * fitted.drawn, 'a common factor 0.6 fits worse'); assert.equal((await errors()).polygon, fitted.polygon);
  await click('#interpolate-fit');
  assert.equal(await text('#interpolate-how'), 'fitted'); assert.deepEqual(await errors(), fitted); assert.equal(await picture(), still);
  // More data points: 33 of 257. The error is smaller and more numbers are stored.
  await slide('#interpolate-n', 5);
  assert.equal(await text('#interpolate-n-value'), '33 of 257 samples'); assert.equal(await text('#interpolate-stored'), '98 / 32,769'); assert.equal(await text('#interpolate-stage-value'), '2 of 2');
  const fine = await errors();
  near(fine.drawn, .0155, .00011, 'error with 33 data points'); assert.ok(fine.drawn < .75 * fine.polygon);
  // The next record is one that the fit does not help: the error is nearly that of the polygon.
  await click('#interpolate-new');
  const second = await errors();
  assert.notEqual(second.polygon, fine.polygon); assert.equal(await text('#interpolate-how'), 'fitted'); assert.equal(await text('#interpolate-n-value'), '33 of 257 samples');
  assert.ok(second.drawn > .95 * second.polygon && second.drawn < 1.02 * second.polygon, `the second record: ${second.drawn} and ${second.polygon}`);

  // Back to the first data set: the same readings as at the start.
  await click('[data-preset="five"]');
  assert.deepEqual(await readings(), first); assert.deepEqual(await heights(), [.2, .62, .3, .8, .45]); assert.ok(await page.locator('#interpolate-record').isHidden());
  await pause(50);
}
