// Chapter 6: Overlaps
export async function check({page, assert, text, number, pause, visit, ink}) {
  await visit('#overlaps-zoom');
  assert.ok(await ink('#overlaps-zoom canvas') > 1200);
  await page.locator('button.set[data-for="overlaps-zoom"]', {hasText: '1050'}).first().click(); await pause(60);
  assert.ok(await number('#overlaps-zoom .fig-readout span:nth-child(1) output') >= 95);
  await page.locator('button.set[data-for="overlaps-zoom"]', {hasText: '⅛'}).click(); await pause(60);
  assert.ok(await number('#overlaps-zoom .fig-readout span:nth-child(1) output') <= 25);

  await visit('#overlaps-lattice');
  assert.ok(await ink('#overlaps-lattice canvas') > 1000);
  await page.locator('button.set[data-for="overlaps-lattice"]', {hasText: '⅛'}).click(); await pause(60);
  assert.match(await text('#overlaps-lattice .fig-readout span:nth-child(2) output'), /holds/);
  await page.locator('button.set[data-for="overlaps-lattice"]', {hasText: '⅓'}).click(); await pause(60);
  assert.match(await text('#overlaps-lattice .fig-readout span:nth-child(2) output'), /fails/);

  await visit('#overlaps-shadow');
  assert.ok(await ink('#overlaps-shadow canvas') > 1200);
  await page.locator('button.set[data-for="overlaps-shadow"]', {hasText: '0.580'}).click(); await pause(60);
  assert.equal(await text('#overlaps-shadow .fig-readout span:nth-child(1) output'), '0.580');
  assert.equal(await text('#overlaps-shadow .fig-readout span:nth-child(2) output'), '1.000');
}
