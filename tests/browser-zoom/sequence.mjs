// Chapter 2: A sequence that hides a line
export async function check({page, assert, text, pause, visit, ink}) {
  await visit('#sequence-zoom');
  assert.ok(await ink('#sequence-zoom canvas') > 1200, 'continuous zoom canvas is drawn');
  await page.locator('button.set[data-for="sequence-zoom"]', {hasText: 'p = 2'}).click(); await pause(60);
  assert.match(await text('#sequence-zoom .fig-readout span:nth-child(2) output'), /50\.0%/);

  await visit('#sequence-stack');
  assert.ok(await ink('#sequence-stack canvas') > 1500, 'zoom stack canvas is drawn');
  await page.locator('button.set[data-for="sequence-stack"]', {hasText: '1/1024'}).click(); await pause(60);
  assert.match(await text('#sequence-stack .fig-readout span:nth-child(1) output'), /%/);

  await visit('#sequence-counts');
  assert.match(await text('#sequence-counts .fig-readout span:nth-child(1) output'), /exact 0\.500/);
  assert.match(await text('#sequence-counts .fig-readout span:nth-child(2) output'), /exact 1\.000/);
  await page.locator('button.set[data-for="sequence-counts"]', {hasText: 'p = 3'}).click(); await pause(60);
  assert.match(await text('#sequence-counts .fig-readout span:nth-child(1) output'), /exact 0\.250/);
}
