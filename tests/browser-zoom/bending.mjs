// Chapter 7: Bending distances
export async function check({page, assert, text, pause, visit, ink}) {
  await visit('#bending-holder');
  assert.ok(await ink('#bending-holder canvas') > 1000);
  await page.locator('button.set[data-for="bending-holder"]', {hasText: 'Snowflake'}).click(); await pause(60);
  assert.match(await text('#bending-holder .fig-readout span:nth-child(2) output'), /constant/);
  await page.locator('button.set[data-for="bending-holder"]', {hasText: 'Bi-Hölder'}).click(); await pause(60);
  assert.match(await text('#bending-holder .fig-readout span:nth-child(2) output'), /blows up/);

  await visit('#bending-cantor');
  assert.ok(await ink('#bending-cantor canvas') > 1000);
  await page.locator('button.set[data-for="bending-cantor"]', {hasText: '0.04'}).click(); await pause(60);
  assert.match(await text('#bending-cantor .fig-readout span:nth-child(1) output'), /^0\.215/);
  await page.locator('button.set[data-for="bending-cantor"]', {hasText: 'pinch'}).click(); await pause(60);
  assert.match(await text('#bending-cantor .fig-readout span:nth-child(1) output'), /not quasisymmetric/);

  await visit('#bending-carpet');
  assert.ok(await ink('#bending-carpet canvas') > 1200);
  await page.locator('button.set[data-for="bending-carpet"]', {hasText: 'dust'}).click(); await pause(60);
  assert.equal(await text('#bending-carpet .fig-readout span:nth-child(1) output'), '0.0000');
  await page.locator('button.set[data-for="bending-carpet"]', {hasText: 'full column'}).click(); await pause(60);
  assert.notEqual(await text('#bending-carpet .fig-readout span:nth-child(1) output'), '0.0000');
}
