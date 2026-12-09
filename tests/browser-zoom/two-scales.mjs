// Chapter 1: Two scales
export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  await visit('#two-scales-window');
  assert.ok(await ink('#two-scales-window canvas') > 1500, 'window-and-mesh canvas is drawn');
  assert.match(await text('#two-scales-window .fig-readout span:nth-child(3) output'), /^1\.585/);
  const before = await picture('#two-scales-window canvas');
  await page.locator('button.set[data-for="two-scales-window"]', {hasText: 'Cantor dust'}).click(); await pause(60);
  assert.match(await text('#two-scales-window .fig-readout span:nth-child(3) output'), /^1\.262/);
  assert.notEqual(await picture('#two-scales-window canvas'), before);

  await visit('#two-scales-scatter');
  assert.ok(await ink('#two-scales-scatter canvas') > 1000, 'scatter canvas is drawn');
  await page.locator('button.set[data-for="two-scales-scatter"]', {hasText: '1.37'}).click(); await pause(60);
  assert.ok(await number('#two-scales-scatter .fig-readout span:nth-child(1) output') > 0, 'windows breach box-dim ceiling');
  await page.locator('button.set[data-for="two-scales-scatter"]', {hasText: '1.631'}).click(); await pause(60);
  assert.match(await text('#two-scales-scatter .fig-readout span:nth-child(2) output'), /trapped|jitter/);

  for (let i = 1; i <= 3; i++) assert.ok(await ink(`#two-scales .trio figure:nth-child(${i}) canvas`) > 800, `gasket zoom ${i} is drawn`);

  await visit('#two-scales-ladder');
  await page.locator('button.set[data-for="two-scales-ladder"]', {hasText: '[0, 1]'}).click(); await pause(60);
  assert.ok(await ink('#two-scales-ladder canvas') > 600, 'dimension ladder is drawn');
}
