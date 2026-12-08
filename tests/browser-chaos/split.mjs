// Browser check of the exhibit "A fixed point and its first split". It uses every control once and tests the readings.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-split', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const picture = () => page.locator('#split-canvas').evaluate(c => c.toDataURL());
  // the two numbers of the reading of the cycle of 2
  const cycle = async () => (await text('#split-cycle')).match(/\d\.\d+/g).map(Number);

  // The first drawing: r = 3.2, the graph of f. x* repels and the cycle of 2 attracts.
  assert.equal(await pressedOf('[data-graph="1"]'), 'true'); assert.equal(await pressedOf('[data-r="3.2"]'), 'true');
  assert.equal(await text('#split-r-value'), 'r = 3.200');
  near(await number('#split-star'), 1 - 1 / 3.2, 5e-5, 'x* = 1 − 1/r');
  near(await number('#split-slope'), 2 - 3.2, 5e-4, 'f′(x*) = 2 − r'); assert.match(await text('#split-slope'), /repels/);
  const root = Math.sqrt(4.2 * .2), [lo, hi] = await cycle();
  near(lo, (4.2 - root) / 6.4, 5e-5, 'x₋'); near(hi, (4.2 + root) / 6.4, 5e-5, 'x₊');
  near(await number('#split-multiplier'), -3.2 * 3.2 + 6.4 + 4, 5e-4, 'multiplier −r² + 2r + 4'); assert.match(await text('#split-multiplier'), /attracts/);
  assert.equal(await text('#split-long'), 'cycle of 2');
  assert.ok(await ink('#split-canvas') > 8000, 'the canvas shows the graph and the orbit');
  assert.equal(await page.locator('#split-plot polyline').count(), 5, 'two dashed lines, two curves and the chosen r');
  assert.equal(await page.locator('#split-plot circle').count(), 2, 'one dot on each curve');

  // The switch to f∘f changes the picture and nothing else.
  const before = await picture();
  await click('[data-graph="2"]');
  assert.equal(await pressedOf('[data-graph="2"]'), 'true'); assert.equal(await pressedOf('[data-graph="1"]'), 'false');
  assert.notEqual(await picture(), before, 'the canvas shows f∘f');
  assert.equal(await text('#split-long'), 'cycle of 2');

  // The slider: r = 2.8, x* attracts, there is no cycle of 2, and only one curve has a dot.
  await page.locator('#split-r').fill('2.8');
  assert.equal(await text('#split-r-value'), 'r = 2.800'); assert.equal(await pressedOf('[data-r="2.8"]'), 'true'); assert.equal(await pressedOf('[data-r="3.2"]'), 'false');
  near(await number('#split-slope'), -.8, 5e-4, 'slope at r = 2.8'); assert.match(await text('#split-slope'), /attracts/);
  assert.equal(await text('#split-cycle'), 'none for r ≤ 3'); assert.equal(await text('#split-multiplier'), '—');
  assert.equal(await text('#split-long'), 'settles on x*'); assert.equal(await page.locator('#split-plot circle').count(), 1);
  await page.locator('#split-r').fill('3.3');
  assert.equal(await page.locator(`${fig} [data-r][aria-pressed="true"]`).count(), 0, 'no button for r = 3.3');
  assert.equal(await text('#split-long'), 'cycle of 2');

  // The buttons for r. At r = 3 the slope is −1: the test does not decide, and the orbit has not settled.
  await click('[data-r="3"]');
  assert.equal(await text('#split-r-value'), 'r = 3.000'); assert.equal(await page.locator('#split-r').inputValue(), '3');
  assert.equal(await text('#split-slope'), '−1.000, undecided'); assert.equal(await text('#split-cycle'), 'none for r ≤ 3');
  assert.equal(await text('#split-long'), 'not settled');
  // At r = 1 + √6 the multiplier of the cycle of 2 is −1.
  await click('[data-r="R_FOUR"]');
  assert.equal(await pressedOf('[data-r="R_FOUR"]'), 'true'); assert.match(await text('#split-r-value'), /^r = 1 \+ √6 ≈ 3\.4495$/);
  assert.equal(await text('#split-multiplier'), '−1.000, undecided'); assert.equal(await text('#split-long'), 'not settled');
  // At r = 3.5 the cycle of 2 repels, and the orbit settles on a cycle of 4.
  await click('[data-r="3.5"]');
  assert.match(await text('#split-multiplier'), /^−1\.250, repels$/); assert.equal(await text('#split-long'), 'cycle of 4');
  await click('[data-r="2.8"]'); assert.equal(await text('#split-long'), 'settles on x*');
  await click('[data-r="3.2"]'); assert.equal(await text('#split-long'), 'cycle of 2');

  // The play button, with reduced motion, goes to the end of the range: r = 3.6, no short period.
  await click('.play-button');
  assert.equal(await page.locator('#split-r').inputValue(), '3.6'); assert.equal(await text('#split-r-value'), 'r = 3.600');
  assert.equal(await text('#split-long'), 'no period up to 64');
  near(await number('#split-multiplier'), -3.6 * 3.6 + 7.2 + 4, 5e-4, 'multiplier at r = 3.6');

  // Keyboard: the arrow keys move r by one step.
  await page.locator('#split-r').focus(); await page.keyboard.press('ArrowLeft');
  assert.equal(await text('#split-r-value'), 'r = 3.599');
  await click('[data-graph="1"]'); assert.equal(await pressedOf('[data-graph="1"]'), 'true');
}
