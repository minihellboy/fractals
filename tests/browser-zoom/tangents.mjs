// Chapter 3: Tangents
export async function check({page, assert, text, number, pause, visit, ink}) {
  await visit('#tangents-hausdorff');
  assert.ok(await ink('#tangents-hausdorff canvas') > 800, 'Hausdorff distance canvas is drawn');
  const d0 = await number('#tangents-hausdorff .fig-readout span:nth-child(3) output');
  assert.ok(d0 > .05, `Hausdorff distance positive: ${d0}`);
  await page.locator('button.set[data-for="tangents-hausdorff"]', {hasText: '1/n'}).click(); await pause(60);
  assert.ok(await number('#tangents-hausdorff .fig-readout span:nth-child(3) output') < .08);

  await visit('#tangents-carpet');
  await page.locator('button.set[data-for="tangents-carpet"]', {hasText: '6,561'}).click(); await pause(80);
  assert.equal(await text('#tangents-carpet .fig-readout span:nth-child(2) output'), '1.631');
  await page.locator('button.set[data-for="tangents-carpet"]', {hasText: 'thinnest'}).click(); await pause(80);
  assert.equal(await text('#tangents-carpet .fig-readout span:nth-child(2) output'), '1.000');

  await visit('#tangents-proof');
  assert.ok(await ink('#tangents-proof canvas') > 1500, 'Furstenberg proof canvas is drawn');
  const before = await text('#tangents-proof .fig-readout span:nth-child(2) output');
  await page.locator('#tangents-proof button.fig-step', {hasText: 'Zoom into heavy'}).click(); await pause(60);
  assert.notEqual(await text('#tangents-proof .fig-readout span:nth-child(2) output'), before, 'stepping zooms into heavy subsquare');

  await visit('#tangents-runs');
  await page.locator('button.set[data-for="tangents-runs"]', {hasText: 'k = 20'}).first().click(); await pause(60);
  assert.match(await text('#tangents-runs .fig-readout span:nth-child(2) output'), /dim 0/);
  await page.locator('button.set[data-for="tangents-runs"]', {hasText: 'following'}).click(); await pause(60);
  assert.match(await text('#tangents-runs .fig-readout span:nth-child(2) output'), /dim 1/);
}
