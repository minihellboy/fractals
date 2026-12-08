// Browser check of the exhibit "Chaos on a computer". It uses every control once and tests the readings.
// The maps are exact whole-number maps, so the numbers are the same on every machine. The engine gives the expected values.
import {tailAndPeriod, rotationIncrement, randomMapEstimate, trailingZeros} from '../../memory-lab/chaos/engine-finite.mjs';

export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-finite', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const picture = () => page.locator('#finite-canvas').evaluate(c => c.toDataURL());
  const reads = async () => ({tail: await number('#finite-tail'), period: await number('#finite-period'), end: await text('#finite-end'), compare: await number('#finite-compare')});
  const golden = (Math.sqrt(5) - 1) / 2;

  // The first drawing: the logistic map at r = 4 with 19 bits, from x0 = 0.3.
  assert.equal(await pressedOf('[data-map="logistic"]'), 'true'); assert.equal(await pressedOf('[data-map="rotation"]'), 'false');
  assert.equal(await text('#finite-bits-value'), 'b = 19'); assert.equal(await text('#finite-x0-value'), 'x₀ = 0.300'); assert.equal(await text('#finite-alpha-value'), 'α = 0.618034');
  assert.match(await text('#finite-what'), /Logistic map at r = 4/);
  assert.deepEqual(await reads(), {tail: 382, period: 416, end: 'a cycle', compare: 454});
  assert.equal(await number('#finite-states'), 2 ** 19 + 1); assert.match(await text('#finite-states-label'), /2b \+ 1/);
  assert.match(await text('#finite-compare-label'), /Random-map estimate/);
  assert.ok(await ink('#finite-canvas') > 6000, 'the canvas shows the orbit and the letter rho');
  // the plot: 23 periods, 23 tails that are not 0, and the dashed estimate
  assert.equal(await page.locator('#finite-plot circle').count(), 46); assert.equal(await page.locator('#finite-plot polyline').count(), 1);
  assert.equal(await page.locator('#finite-alpha').isDisabled(), true, 'α belongs to the rotation only');
  assert.equal(await page.locator('#fig-finite [data-alpha="third"]').isDisabled(), true);

  // The slider for b. With 16 bits the orbit falls through 1 to the fixed point 0.
  let before = await picture();
  await page.locator('#finite-bits').fill('16');
  assert.equal(await text('#finite-bits-value'), 'b = 16');
  assert.deepEqual(await reads(), {tail: 225, period: 1, end: 'fixed point 0', compare: Math.round(randomMapEstimate(2 ** 16 + 1))});
  assert.notEqual(await picture(), before, 'the canvas changes with b');
  // The play button runs b to the end of its range. With reduced motion it jumps there.
  await click('.play-button');
  assert.equal(await text('#finite-bits-value'), 'b = 30'); assert.equal(await page.locator('#finite-bits').inputValue(), '30');
  assert.deepEqual(await reads(), {tail: 2120, period: 11970, end: 'a cycle', compare: 20534});
  assert.equal(await number('#finite-states'), 2 ** 30 + 1);

  // The start. x0 and 1 − x0 have the same image, so 0.7 gives the same lengths as 0.3.
  await page.locator('#finite-x0').fill('0.7');
  assert.equal(await text('#finite-x0-value'), 'x₀ = 0.700'); assert.deepEqual(await reads(), {tail: 2120, period: 11970, end: 'a cycle', compare: 20534});
  await page.locator('#finite-x0').fill('0.123');
  assert.deepEqual(await reads(), {tail: 6755, period: 7159, end: 'a cycle', compare: 20534});

  // The rotation: no tail, and the period of the formula. The control for α comes alive.
  await click('[data-map="rotation"]');
  assert.equal(await pressedOf('[data-map="rotation"]'), 'true'); assert.equal(await pressedOf('[data-map="logistic"]'), 'false');
  assert.equal(await page.locator('#finite-alpha').isDisabled(), false); assert.match(await text('#finite-what'), /Rotation of the circle/);
  const A = rotationIncrement(golden, 30), expected = 2 ** (30 - Math.min(30, trailingZeros(A)));
  let r = await reads();
  assert.equal(r.tail, 0); assert.equal(r.period, expected); assert.equal(r.compare, expected); assert.equal(r.end, 'a cycle');
  assert.equal(await number('#finite-states'), 2 ** 30); assert.ok((await text('#finite-compare-label')).includes(A.toLocaleString('en')), 'the label names A');
  assert.equal(await pressedOf('[data-alpha="golden"]'), 'true');
  // α = 1/3 has period 3 on paper, but A is odd, so the computer gives the period 2^30.
  await click('[data-alpha="third"]');
  assert.equal(await pressedOf('[data-alpha="third"]'), 'true'); assert.equal(await pressedOf('[data-alpha="golden"]'), 'false');
  assert.equal(await number('#finite-period'), 2 ** 30); assert.equal(await text('#finite-alpha-value'), 'α = 0.333333');
  await click('[data-alpha="eighths"]'); assert.equal(await number('#finite-period'), 8); assert.equal(await number('#finite-tail'), 0);
  await click('[data-alpha="root2"]'); assert.equal(await number('#finite-period'), tailAndPeriod('rotation', 30, .123, Math.SQRT2 - 1).period);
  // The slider for α: 0.5 gives A = 2^29 and the period 2.
  await page.locator('#finite-alpha').fill('0.5');
  assert.equal(await text('#finite-alpha-value'), 'α = 0.500000'); assert.equal(await number('#finite-period'), 2);
  for (const name of ['golden', 'root2', 'third', 'eighths']) assert.equal(await pressedOf(`[data-alpha="${name}"]`), 'false');
  // the dashed line of the plot is the period 2^b of an odd A; there is no tail
  assert.equal(await page.locator('#finite-plot circle').count(), 23);

  // The doubling map: the orbit reaches 0 after b minus the zero bits of k steps.
  await click('[data-map="doubling"]');
  assert.equal(await page.locator('#finite-alpha').isDisabled(), true);
  assert.deepEqual(await reads(), {tail: 28, period: 1, end: 'fixed point 0', compare: 28});
  assert.match(await text('#finite-compare-label'), /zero bits/);

  // The random map: its lengths for this start and b = 30.
  await click('[data-map="random"]');
  const random = tailAndPeriod('random', 30, .123);
  r = await reads(); assert.equal(r.tail, random.tail); assert.equal(r.period, random.period); assert.equal(r.compare, 20534);
  assert.equal(await number('#finite-states'), 2 ** 30); assert.match(await text('#finite-what'), /Random map/);
  assert.equal(await pressedOf('[data-map="random"]'), 'true');
  assert.equal(await page.locator(fig).getAttribute('data-state'), 'done');
}
