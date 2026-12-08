// Browser check of the chapter "A loop of one line": the values in the text drive the figures, and the readings
// agree with the engine.
import {longRun} from '../../memory-lab/chaos/engine-cobweb.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  // the loop: the four settings in the text
  await visit('#cobweb-loop');
  for (const r of ['2.8', '3.2', '3.5', '3.9']) {
    await page.locator(`button.set[data-for="cobweb-loop"]`, {hasText: r}).click(); await pause(60);
    assert.match(await text('#cobweb-loop .loop-code'), new RegExp(`r = ${r}`), `the program shows r = ${r}`);
    assert.equal(await page.locator(`#cobweb-loop .fig-buttons button[aria-pressed="true"]`).textContent(), r === '2.8' ? 'r = 2.8' : r);
  }
  assert.ok(await ink('#cobweb-loop canvas') > 500, 'the list of states is drawn');

  // the cobweb: slider, buttons, drag, and the reading of where the loop ends
  await visit('#cobweb-main');
  const end = () => text('#cobweb-main .fig-readout span:nth-child(2) output');
  assert.equal(await end(), `stops at ${longRun(2.8, .2).cycle[0].toFixed(3)}`);
  await page.locator('#cobweb-main .fig-buttons button', {hasText: '3.2'}).click(); await pause(60);
  assert.equal(await end(), 'loop of 2');
  await page.locator('#cobweb-main .fig-buttons button', {hasText: '3.5'}).click(); await pause(60);
  assert.equal(await end(), 'loop of 4');
  await page.locator('#cobweb-main .fig-buttons button', {hasText: '3.9'}).click(); await pause(60);
  assert.equal(await end(), 'no loop up to 64');
  await page.locator('#cobweb-main input[type=range]').fill('3.83'); await pause(60);
  assert.equal(await end(), 'loop of 3', 'r = 3.83 is in the window of period 3');
  const before = await picture('#cobweb-main canvas'), box = await page.locator('#cobweb-main canvas').boundingBox();
  await page.mouse.click(box.x + box.width * .7, box.y + box.height / 2); await pause(80);
  assert.notEqual(await picture('#cobweb-main canvas'), before, 'a click on the picture moves the start');
  assert.notEqual(await text('#cobweb-main .fig-readout span:nth-child(1) output'), '0.200');

  // the three small cobwebs are drawn
  for (let i = 1; i <= 3; i++) assert.ok(await ink(`#cobweb .trio figure:nth-child(${i}) canvas`) > 800, `small cobweb ${i} is drawn`);

  // the slope: the reading follows r, and the verdict changes at |s| = 1
  await visit('#cobweb-slope');
  const slope = () => text('#cobweb-slope .fig-readout span:nth-child(1) output'), verdict = () => text('#cobweb-slope .fig-readout span:nth-child(2) output');
  await page.locator('button.set[data-for="cobweb-slope"]', {hasText: '2.8'}).click(); await pause(40);
  assert.equal(await slope(), '-0.80'); assert.match(await verdict(), /shrinks/);
  await page.locator('button.set[data-for="cobweb-slope"]', {hasText: '3.0'}).click(); await pause(40);
  assert.match(await verdict(), /borderline/);
  await page.locator('button.set[data-for="cobweb-slope"]', {hasText: '3.2'}).click(); await pause(40);
  assert.equal(await slope(), '-1.20'); assert.match(await verdict(), /grows/);

  // the derivation opens
  await page.locator('#cobweb details.derive summary').click();
  assert.ok(await page.locator('#cobweb details.derive').evaluate(d => d.open));
}
