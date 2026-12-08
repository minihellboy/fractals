// Browser check of the exhibit "Stretch and fold". It uses every control once and tests the readings.
// The orbit starts from a fixed point and the square from the fixed point of the map, so the numbers repeat.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-fold', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  // The orbit of 20 million points is counted over many frames; the plot needs eleven outlines, one for each frame.
  const done = () => page.waitForFunction(() => document.querySelector('#fig-fold').dataset.state === 'done', null, {timeout: 60000});
  const picture = () => page.locator('#fold-canvas').evaluate(c => c.toDataURL());
  const hidden = sel => page.locator(sel).evaluate(e => e.hidden);
  // a point of the plane in the upper panel, as a position on the screen; the view is [x0, x1, y0, y1] at (20, 34) with 600 × 540 pixels of 640 × 880
  const screen = async ([x, y], [x0, x1, y0, y1]) => { const b = await page.locator('#fold-canvas').boundingBox(), s = b.width / 640; return [b.x + (20 + (x - x0) / (x1 - x0) * 600) * s, b.y + (34 + (y1 - y) / (y1 - y0) * 540) * s]; };

  // The first drawing: the Hénon map, the square after 3 steps, the largest frame.
  await done();
  assert.equal(await pressedOf('[data-map="henon"]'), 'true'); assert.equal(await pressedOf('[data-show="images"]'), 'true');
  assert.equal(await text('#fold-k-value'), 'n = 3'); assert.equal(await text('#fold-zoom-value'), '21 times');
  assert.equal(await text('#fold-area'), '0.3³ = 0.0270');
  near(await number('#fold-length'), 4.9, .3, 'length of the outline after 3 steps');
  assert.equal(await text('#fold-points'), '20,000,000');
  const hits1 = await number('#fold-hits'); assert.ok(hits1 > 400000 && hits1 < 900000, `points in Hénon's first frame: ${hits1}`);
  near(await number('#fold-lyap'), .42, .01, 'largest exponent of the Hénon map'); assert.equal(await text('#fold-sum'), '−1.204');
  assert.match(await text('#fold-what'), /Hénon map.*fold, squeeze, flip/);
  assert.ok(await hidden('#fold-u-row') && await hidden('#fold-u'), 'the slider for u belongs to the Ikeda map');
  assert.ok(await ink('#fold-canvas') > 15000, 'the canvas shows the attractor, the image and the frame');
  assert.ok(await page.locator('#fold-plot polyline').count() === 2 && await page.locator('#fold-plot circle').count() >= 12, 'the plot shows the area, the lengths and the current n');

  // The parts of a step: the fold keeps the area, the squeeze multiplies it by b.
  await page.locator('#fold-k').fill('10');
  assert.equal(await text('#fold-k-value'), 'n = 3, then fold'); assert.equal(await text('#fold-area'), '0.0270');
  near(await number('#fold-length'), 10, .5, 'the fold stretches the outline');
  await page.locator('#fold-k').fill('11');
  assert.equal(await text('#fold-k-value'), 'n = 3, then fold and squeeze'); assert.equal(await text('#fold-area'), '0.00810');
  // The play button runs to the end of the slider; with reduced motion it jumps there.
  await click('.play-button');
  assert.equal(await page.locator('#fold-k').inputValue(), '30'); assert.equal(await text('#fold-k-value'), 'n = 10');
  assert.equal(await text('#fold-area'), '0.3¹⁰ = 5.90 × 10⁻⁶');
  const long = await number('#fold-length'); assert.ok(long > 100 && long < 300, `length after 10 steps: ${long}`);

  // The magnification: Hénon's third frame holds few points of the orbit.
  await page.locator('#fold-zoom').fill('3'); await done();
  assert.equal(await text('#fold-zoom-value'), '2,147 times');
  const hits3 = await number('#fold-hits'); assert.ok(hits3 > 500 && hits3 < 5000, `points in Hénon's third frame: ${hits3}`);
  assert.equal(await text('#fold-points'), '20,000,000');

  // The arrow keys move the square; it cannot be moved where it would escape. The button puts it back.
  const before = await picture();
  await page.locator('#fold-canvas').focus(); await page.keyboard.press('ArrowLeft'); await page.keyboard.press('ArrowLeft');
  assert.notEqual(await picture(), before, 'the square has moved'); assert.notEqual(await number('#fold-length'), long);
  for (let k = 0; k < 80; k++) await page.keyboard.press('ArrowDown');
  const edge = await number('#fold-length'); await page.keyboard.press('ArrowDown');
  assert.equal(await number('#fold-length'), edge, 'the square stops at the edge of the safe places');
  await click('#fold-reset'); near(await number('#fold-length'), long, .05, 'back at the fixed point');
  assert.equal(await picture(), before, 'the same picture as before');

  // Dragging in the upper panel moves the square to the pointer: here to (0, 0).
  const view = [-1.61, 1.61, -1.45, 1.45], [sx, sy] = await screen([0, 0], view);
  await page.mouse.move(sx, sy); await page.mouse.down(); await page.mouse.move(sx + 3, sy); await page.mouse.up();
  const moved = await number('#fold-length'); assert.notEqual(moved, long, 'the square now starts near (0, 0)');
  // A point from which the square would escape is refused: the square stays where it was.
  const [ex, ey] = await screen([1.5, -1.3], view);
  await page.mouse.click(ex, ey); assert.equal(await number('#fold-length'), moved);

  // The attractor itself.
  const images = await picture();
  await click('[data-show="attractor"]');
  assert.equal(await pressedOf('[data-show="attractor"]'), 'true'); assert.equal(await pressedOf('[data-show="images"]'), 'false');
  assert.notEqual(await picture(), images, 'the attractor in blue, no square');
  await click('#fold-reset'); assert.equal(await pressedOf('[data-show="images"]'), 'true', 'the button shows the square again');

  // The Ikeda map: the area shrinks by u² = 0.81 in each step.
  await click('[data-map="ikeda"]'); await done();
  assert.equal(await pressedOf('[data-map="ikeda"]'), 'true'); assert.equal(await pressedOf('[data-map="henon"]'), 'false');
  assert.ok(!(await hidden('#fold-u-row')) && !(await hidden('#fold-u')), 'the slider for u is shown');
  assert.match(await text('#fold-what'), /Ikeda map/); assert.equal(await text('#fold-u-value'), 'u = 0.900');
  assert.equal(await text('#fold-area'), '(0.81)¹⁰ = 0.122'); assert.equal(await text('#fold-sum'), '−0.211');
  near(await number('#fold-lyap'), .507, .02, 'largest exponent of the Ikeda map'); assert.equal(await text('#fold-zoom-value'), '360 times');
  assert.ok(await number('#fold-hits') > 50, 'the smallest Ikeda frame holds points of the orbit');
  // For u = 0.85 the orbit settles on a cycle: the exponent is negative and no point falls in the frame.
  await page.locator('#fold-u').fill('0.85'); await done();
  assert.equal(await text('#fold-u-value'), 'u = 0.850'); assert.ok(await number('#fold-lyap') < -.1, 'a cycle attracts');
  assert.equal(await text('#fold-sum'), '−0.325'); assert.equal(await text('#fold-area'), '(0.7225)¹⁰ = 0.0388');
  await page.locator('#fold-zoom').fill('1'); await done(); assert.equal(await text('#fold-zoom-value'), '10 times');

  // Back to the Hénon map: its numbers return.
  await click('[data-map="henon"]'); await done();
  assert.ok(await hidden('#fold-u-row')); assert.equal(await text('#fold-sum'), '−1.204'); assert.equal(await number('#fold-hits'), hits1);
}
