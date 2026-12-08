// Browser check of the exhibit "Measuring chaos". It uses every control once and tests the readings.
// Every orbit starts at 0.3, so the numbers repeat; the limits leave room for small differences between engines.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-lyapunov', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const picture = () => page.locator('#lyapunov-canvas').evaluate(c => c.toDataURL());
  // the two numbers of the last reading: the step where the distance passes 0.1, and the step that the line gives
  const cross = async () => (await text('#lyapunov-cross')).match(/[0-9.]+/g).map(Number);

  // The first drawing: r = 3.7, starting distance 10⁻¹⁰. The curve λ(r) is computed in slices.
  await page.waitForSelector(`${fig}[data-state="done"]`);
  assert.equal(await text('#lyapunov-r-value'), 'r = 3.700'); assert.equal(await text('#lyapunov-gap-value'), '10⁻¹⁰');
  assert.equal(await pressedOf('[data-r="3.7"]'), 'true'); assert.equal(await pressedOf('[data-r="4"]'), 'false');
  near(await number('#lyapunov-measured'), .356, .005, 'λ at r = 3.7');
  assert.equal(await text('#lyapunov-exact'), 'not given here'); assert.equal(await text('#lyapunov-orbit'), 'no period up to 256');
  near(await number('#lyapunov-digits'), Math.LN10 / await number('#lyapunov-measured'), .01, 'steps per digit');
  let [seen, line] = await cross();
  near(line, Math.log(1e9) / await number('#lyapunov-measured'), .2, 'the line reaches 0.1'); assert.ok(Math.abs(seen - line) < 15, `the distance passes 0.1 at ${seen}, the line at ${line}`);
  assert.ok(await ink('#lyapunov-canvas') > 30000, 'the canvas shows the orbits, the distance, the strip and the curve');

  // r = 4: λ = ln 2, one digit every 3.32 steps; the distance 10⁻¹⁰ grows to 0.1 in about 30 steps.
  await click('[data-r="4"]');
  assert.equal(await pressedOf('[data-r="4"]'), 'true'); assert.equal(await pressedOf('[data-r="3.7"]'), 'false');
  assert.equal(await text('#lyapunov-r-value'), 'r = 4.000');
  near(await number('#lyapunov-measured'), Math.LN2, .02, 'λ at r = 4');
  assert.match(await text('#lyapunov-exact'), /^ln 2 = 0\.6931$/);
  [seen, line] = await cross(); near(line, Math.log(1e9) / await number('#lyapunov-measured'), .2, 'line at r = 4'); assert.ok(seen > 20 && seen < 45, `r = 4: the distance passes 0.1 at ${seen}`);
  near(await number('#lyapunov-digits'), 3.32, .1, 'digits at r = 4');

  // The windows: cycles of period 2, 4 and 3, with λ < 0 and the value on the cycle.
  await click('[data-r="3.2"]');
  assert.equal(await text('#lyapunov-orbit'), 'goes to a cycle of period 2');
  assert.match(await text('#lyapunov-exact'), /^½ ln\|4 \+ 2r − r²\| = −0\.9163$/); near(await number('#lyapunov-measured'), Math.log(.4), 1e-3, 'λ at r = 3.2');
  assert.equal(await text('#lyapunov-digits'), 'none: λ ≤ 0'); assert.equal(await text('#lyapunov-cross'), 'not within 100');
  await click('[data-r="3.5"]');
  assert.equal(await text('#lyapunov-orbit'), 'goes to a cycle of period 4'); assert.match(await text('#lyapunov-exact-label'), /on the cycle/);
  near(await number('#lyapunov-exact'), await number('#lyapunov-measured'), 2e-3, 'λ on the cycle of period 4');
  await click('[data-r="3.83"]');
  assert.equal(await text('#lyapunov-orbit'), 'goes to a cycle of period 3'); assert.ok(await number('#lyapunov-measured') < -.3);
  // r = 1 + √5: ½ is on the cycle; the formula gives −∞, the computer a large negative number
  await click('[data-r="1+√5"]');
  assert.equal(await text('#lyapunov-r-value'), 'r = 1 + √5 ≈ 3.2361'); assert.equal(await pressedOf('[data-r="1+√5"]'), 'true');
  assert.equal(await text('#lyapunov-exact'), 'ln 0 = −∞'); assert.ok(await number('#lyapunov-measured') < -10, 'a large negative number');

  // The slider for r: r = 2.9 is a fixed point with λ = ln 0.9.
  await page.locator('#lyapunov-r').fill('2.9');
  assert.equal(await text('#lyapunov-r-value'), 'r = 2.900'); assert.equal(await text('#lyapunov-orbit'), 'goes to a fixed point');
  assert.match(await text('#lyapunov-exact'), /^ln\|2 − r\| = −0\.1054$/); near(await number('#lyapunov-measured'), Math.log(.9), 1e-3, 'λ at r = 2.9');
  assert.equal(await page.locator(`${fig} [aria-pressed="true"]`).count(), 0, 'no button for r = 2.9');
  // r = 3: the cycle doubles, λ = 0; the measured value is a little below 0 and no period is found
  await page.locator('#lyapunov-r').fill('3');
  assert.match(await text('#lyapunov-exact'), /^ln 1 = 0\.0000$/); assert.equal(await text('#lyapunov-orbit'), 'no period up to 256'); const atThree = await number('#lyapunov-measured'); assert.ok(atThree <= 0 && atThree > -.01, `λ at r = 3: ${atThree}`);

  // The slider for the starting distance: 10⁻¹⁵ at r = 4 takes about 50 steps to reach 0.1.
  await click('[data-r="4"]'); const before = await picture();
  await page.locator('#lyapunov-gap').fill('15');
  assert.equal(await text('#lyapunov-gap-value'), '10⁻¹⁵'); assert.equal(await page.locator('#lyapunov-gap').getAttribute('aria-valuetext'), '10 to the power −15');
  [seen, line] = await cross(); near(line, Math.log(1e14) / await number('#lyapunov-measured'), .2, 'line for 10⁻¹⁵'); assert.ok(seen > 35 && seen < 65, `10⁻¹⁵: the distance passes 0.1 at ${seen}`);
  assert.notEqual(await picture(), before, 'the canvas shows the new distance');
  await page.locator('#lyapunov-gap').fill('2');
  assert.equal(await text('#lyapunov-gap-value'), '10⁻²'); [seen] = await cross(); assert.ok(seen < 12, `10⁻²: ${seen}`);

  // Dragging across the lower part of the canvas chooses r there: the middle of the axis is r = 3.4.
  const box = await page.locator('#lyapunov-canvas').boundingBox(), scale = box.width / 640;
  await page.mouse.click(box.x + (66 + 280) * scale, box.y + 780 * scale);
  near(await number('#lyapunov-r-value'), 3.4, .002, 'r chosen on the canvas'); assert.equal(await text('#lyapunov-orbit'), 'goes to a cycle of period 2');
  near(Number(await page.locator('#lyapunov-r').inputValue()), 3.4, .002, 'the slider follows');
  // A click in the upper part does not change r.
  await page.mouse.click(box.x + 200 * scale, box.y + 100 * scale);
  near(await number('#lyapunov-r-value'), 3.4, .002, 'a click on the orbits leaves r');

  // The play button stands beside the label of r. With reduced motion it goes to the end of the range, r = 4.
  await click('.play-button');
  assert.equal(await text('#lyapunov-r-value'), 'r = 4.000'); near(await number('#lyapunov-measured'), Math.LN2, .02, 'λ after play');
  assert.equal(await page.locator(fig).getAttribute('data-state'), 'done');
}
