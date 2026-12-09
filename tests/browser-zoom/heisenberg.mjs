// Chapter 9: A space that does not fit
export async function check({page, assert, text, number, pause, visit, ink}) {
  await visit('#heisenberg-lift');
  assert.ok(await ink('#heisenberg-lift .heis-3d canvas') > 1000);
  assert.ok(await ink('#heisenberg-lift .heis-pad canvas') > 400);
  await page.locator('button.set[data-for="heisenberg-lift"]', {hasText: 'Figure eight'}).click(); await pause(60);
  assert.match(await text('#heisenberg-lift .fig-readout span:nth-child(3) output'), /cancel/);
  await page.locator('button.set[data-for="heisenberg-lift"]', {hasText: 'Circle'}).click(); await pause(60);
  assert.match(await text('#heisenberg-lift .fig-readout span:nth-child(3) output'), /= 5\.03/);

  await visit('#heisenberg-ball');
  assert.ok(await ink('#heisenberg-ball canvas') > 1200);
  const h1 = await number('#heisenberg-ball .fig-readout span:nth-child(1) output');
  await page.locator('button.set[data-for="heisenberg-ball"]', {hasText: 'ρ = 0.5'}).click(); await pause(60);
  const h2 = await number('#heisenberg-ball .fig-readout span:nth-child(1) output');
  assert.ok(h2 < h1, 'shrinking ρ shrinks vertical height quadratically');

  await visit('#heisenberg-pansu');
  assert.ok(await ink('#heisenberg-pansu canvas') > 1000);
  await page.locator('button.set[data-for="heisenberg-pansu"]', {hasText: '0.06'}).click(); await pause(60);
  assert.match(await text('#heisenberg-pansu .fig-readout span:nth-child(1) output'), /3\.545/);
  assert.match(await text('#heisenberg-pansu .fig-readout span:nth-child(2) output'), /collapses/);
}
