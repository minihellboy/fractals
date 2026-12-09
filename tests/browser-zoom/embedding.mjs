// Chapter 8: Why Assouad asked
export async function check({page, assert, text, pause, visit, ink}) {
  await visit('#embedding-doubling');
  assert.ok(await ink('#embedding-doubling canvas') > 800);
  await page.locator('button.set[data-for="embedding-doubling"]', {hasText: 'Line'}).click(); await pause(60);
  assert.equal(await text('#embedding-doubling .fig-readout span:nth-child(1) output'), '2');
  await page.locator('button.set[data-for="embedding-doubling"]', {hasText: 'simplex'}).click(); await pause(60);
  assert.match(await text('#embedding-doubling .fig-readout span:nth-child(1) output'), /^12/);

  await visit('#embedding-buckle');
  assert.ok(await ink('#embedding-buckle canvas') > 600);
  await page.locator('button.set[data-for="embedding-buckle"]', {hasText: 'ε = 1'}).click(); await pause(60);
  assert.match(await text('#embedding-buckle .fig-readout span:nth-child(1) output'), /^1\.000/);
  await page.locator('button.set[data-for="embedding-buckle"]', {hasText: 'depth 4'}).click(); await pause(60);
  assert.match(await text('#embedding-buckle .fig-readout span:nth-child(2) output'), /^1\.26/);

  await visit('#embedding-koch');
  assert.ok(await ink('#embedding-koch canvas') > 1200);
  await page.locator('button.set[data-for="embedding-koch"]', {hasText: 'one quarter'}).click(); await pause(60);
  assert.equal(await text('#embedding-koch .fig-readout span:nth-child(4) output'), '1.000');
}
