// Browser check of the chapter "Loops that double".
import {DELTA} from '../../memory-lab/chaos/engine-cascade.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  // the whole diagram is drawn, and pointing at a column reads its loop length
  await visit('#cascade-whole');
  await page.waitForFunction(() => true); await pause(400);
  assert.ok(await ink('#cascade-whole canvas') > 20000, 'the diagram is drawn');
  const box = await page.locator('#cascade-whole canvas').boundingBox();
  // r = 3.2 lies at (3.2 − 2.8) / 1.2 of the plot width; the plot starts 40 px from the left and ends 12 px from the right
  await page.mouse.move(box.x + 40 + (box.width - 52) * (3.2 - 2.8) / 1.2, box.y + box.height / 2); await pause(200);
  assert.equal(await text('#cascade-whole .fig-readout span:nth-child(3) output'), '2');
  assert.match(await text('#cascade-whole .fig-readout span:nth-child(2) output'), /^3\.(19|20)/);
  // the views
  await page.locator('#cascade-whole .fig-buttons button', {hasText: 'Window of period 3'}).click(); await pause(100);
  assert.match(await text('#cascade-whole .fig-readout span:nth-child(1) output'), /^3\.827/);
  await page.locator('#cascade-whole .fig-buttons button', {hasText: 'Whole picture'}).click(); await pause(100);
  assert.match(await text('#cascade-whole .fig-readout span:nth-child(1) output'), /^2\.80/);

  // the gaps and their ratio
  await visit('#cascade-gaps'); await pause(300);
  assert.ok(await ink('#cascade-gaps canvas') > 1500, 'the gaps are drawn');
  assert.ok(Math.abs(DELTA - 4.6692016) < 1e-6);

  // the zoom: the buttons in the text set the zoom step, and each step narrows the view by δ
  await visit('#cascade-zoom');
  const width = async () => { const [a, b] = (await text('#cascade-zoom .fig-readout span:nth-child(1) output')).split(' to ').map(Number); return b - a; };
  await page.locator('button.set[data-for="cascade-zoom"]', {hasText: 'one step'}).click(); await pause(100);
  const w1 = await width();
  await page.locator('button.set[data-for="cascade-zoom"]', {hasText: 'two steps'}).click(); await pause(100);
  const w2 = await width();
  assert.ok(Math.abs(w1 / w2 - DELTA) < .01, `one zoom step narrows the view by δ: ${w1 / w2}`);
  const before = await picture('#cascade-zoom canvas');
  await page.locator('#cascade-zoom input[type=range]').fill('3'); await pause(200);
  assert.notEqual(await picture('#cascade-zoom canvas'), before, 'the slider zooms');
  await page.locator('button.set[data-for="cascade-zoom"]', {hasText: 'period 3'}).click(); await pause(100);
  assert.match(await text('#cascade-zoom .fig-readout span:nth-child(1) output'), /^3\.827/);

  // the small diagrams and the strip of the Mandelbrot set
  for (const fig of await page.locator('#cascade .pair figure canvas, #cascade figure.wide:last-of-type canvas').all()) assert.ok(await fig.evaluate(c => c.width > 0));
}
