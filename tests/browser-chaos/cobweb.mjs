// Browser check of the exhibit "One update, many futures". It uses every control once and tests the readings
// against the engine, which runs here in Node with the same arithmetic.
import {orbit, longRun} from '../../memory-lab/chaos/engine-cobweb.mjs';

export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-cobweb', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const lastValues = async () => (await text('#cobweb-last')).split(', ').map(Number);
  const dots = () => page.locator('#cobweb-plot circle').count();
  const dashes = () => page.locator('#cobweb-plot polyline[stroke-dasharray]').count();
  const picture = () => page.locator('#cobweb-canvas').evaluate(c => c.toDataURL());
  const expectLast = async (r, x0, n) => { const xs = orbit(r, x0, n), got = await lastValues(); for (let i = 0; i < got.length; i++) near(got[i], xs[n - got.length + 1 + i], 5e-5, `x at r=${r}`); };

  // The first drawing: r = 2.8, x0 = 0.1, 30 steps.
  assert.equal(await pressedOf('[data-r="2.8"]'), 'true'); assert.equal(await pressedOf('[data-r="4"]'), 'false');
  assert.equal(await text('#cobweb-r-value'), 'r = 2.800'); assert.equal(await text('#cobweb-x0-value'), 'x₀ = 0.100'); assert.equal(await text('#cobweb-n-value'), 'n = 30');
  assert.equal(await text('#cobweb-last-label'), 'x₂₈, x₂₉, x₃₀'); await expectLast(2.8, .1, 30);
  assert.equal(await text('#cobweb-fixed'), '0 and 0.6429');
  assert.equal(await text('#cobweb-long'), 'settles at 0.6429'); assert.equal(await text('#cobweb-values'), '0.6429');
  assert.equal(await text('#cobweb-from'), `step ${longRun(2.8, .1).from}`);
  assert.ok(await ink('#cobweb-canvas') > 6000, 'the canvas shows the graph and the cobweb');
  assert.equal(await dots(), 32, '31 values and the current one'); assert.equal(await dashes(), 1, 'one dashed line at the fixed point');

  // The presets. Each gives the behaviour that the text names.
  const presets = [['3.2', 'cycle of period 2', '0.5130, 0.7995'], ['3.5', 'cycle of period 4', '0.3828, 0.8269, 0.5009, 0.8750'], ['3.83', 'cycle of period 3', '0.1561, 0.5047, 0.9574'], ['4', 'no period up to 64', '—']];
  for (const [r, long, values] of presets) {
    const before = await picture();
    await click(`[data-r="${r}"]`);
    assert.equal(await pressedOf(`[data-r="${r}"]`), 'true'); assert.equal(await pressedOf('[data-r="2.8"]'), 'false');
    assert.equal(await text('#cobweb-long'), long, `r = ${r}`); assert.equal(await text('#cobweb-values'), values, `r = ${r}`);
    assert.equal(await page.locator('#cobweb-r').inputValue(), r); near(await number('#cobweb-r-value'), Number(r), 1e-9, 'the output of r');
    await expectLast(Number(r), .1, 30); assert.notEqual(await picture(), before, `the picture changes for r = ${r}`);
    assert.equal(await dashes(), r === '4' ? 0 : Number(long.at(-1)), `dashed lines for r = ${r}`);
  }
  assert.equal(await text('#cobweb-from'), '—'); assert.equal(await text('#cobweb-fixed'), '0 and 0.7500');

  // The slider for x0. At r = 4 the start 0.75 is an exact fixed point.
  await page.locator('#cobweb-x0').fill('0.75');
  assert.equal(await text('#cobweb-x0-value'), 'x₀ = 0.750'); assert.equal(await text('#cobweb-long'), 'settles at 0.7500'); assert.equal(await text('#cobweb-from'), 'step 0');
  assert.deepEqual(await lastValues(), [.75, .75, .75]);
  await page.locator('#cobweb-x0').fill('0.751'); assert.equal(await text('#cobweb-long'), 'no period up to 64');

  // Dragging across the picture moves x0. The drag ends near x0 = 1/2, which goes to 1 and then to 0.
  const box = await page.locator('#cobweb-canvas').boundingBox(), at = x => box.x + (58 + x * 564) / 640 * box.width, y = box.y + box.height / 2;
  await page.mouse.move(at(.2), y); await page.mouse.down(); near(await number('#cobweb-x0-value'), .2, .003, 'x0 after the press');
  await page.mouse.move(at(.35), y, {steps: 4}); near(await number('#cobweb-x0-value'), .35, .003, 'x0 during the drag');
  await page.mouse.move(at(.5), y, {steps: 4}); await page.mouse.up();
  const x0 = await number('#cobweb-x0-value'); near(x0, .5, .003, 'x0 after the drag');
  near(Number(await page.locator('#cobweb-x0').inputValue()), x0, 1e-9, 'the slider follows the drag');
  await page.locator('#cobweb-x0').fill('0.5');
  assert.equal(await text('#cobweb-long'), 'settles at 0'); assert.deepEqual(await lastValues(), [0, 0, 0]);
  await page.locator('#cobweb-x0').fill('0.1');

  // The slider for r. Near r = 3 the orbit comes so slowly that the figure honestly finds no period.
  await page.locator('#cobweb-r').fill('3');
  assert.equal(await text('#cobweb-long'), 'no period up to 64'); assert.equal(await text('#cobweb-fixed'), '0 and 0.6667');
  for (const b of await page.locator(`${fig} [data-r]`).all()) assert.equal(await b.getAttribute('aria-pressed'), 'false');
  await page.locator('#cobweb-r').fill('0.5');
  assert.equal(await text('#cobweb-long'), 'settles at 0'); assert.equal(await text('#cobweb-fixed'), '0');
  await page.locator('#cobweb-r').fill('1.5');
  assert.equal(await text('#cobweb-long'), 'settles at 0.3333'); assert.equal(await text('#cobweb-r-value'), 'r = 1.500');

  // The slider for n, the two step buttons and the play button.
  await page.locator('#cobweb-n').fill('5');
  assert.equal(await text('#cobweb-n-value'), 'n = 5'); assert.equal(await text('#cobweb-last-label'), 'x₃, x₄, x₅'); assert.equal(await dots(), 7); await expectLast(1.5, .1, 5);
  await click('#cobweb-next'); assert.equal(await text('#cobweb-n-value'), 'n = 6'); assert.equal(await page.locator('#cobweb-n').inputValue(), '6'); await expectLast(1.5, .1, 6);
  await click('#cobweb-back'); await click('#cobweb-back');
  assert.equal(await text('#cobweb-n-value'), 'n = 4'); assert.equal(await dots(), 6);
  await page.locator('#cobweb-n').fill('0');
  assert.equal(await text('#cobweb-last-label'), 'x₀'); assert.equal(await text('#cobweb-last'), '0.1000'); assert.equal(await dots(), 2);
  await click('#cobweb-back'); assert.equal(await text('#cobweb-n-value'), 'n = 0', 'n stays at 0');
  // With reduced motion the play button goes to the end of the range.
  await click('.play-button');
  assert.equal(await text('#cobweb-n-value'), 'n = 100'); assert.equal(await text('#cobweb-last-label'), 'x₉₈, x₉₉, x₁₀₀'); assert.equal(await dots(), 102);
  await expectLast(1.5, .1, 100);
  await click('#cobweb-next'); assert.equal(await text('#cobweb-n-value'), 'n = 100', 'n stays at 100');
  assert.equal(await page.locator(fig).getAttribute('data-shown'), '100');
}
