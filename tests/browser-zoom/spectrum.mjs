// Chapter 5: The spectrum
export async function check({page, assert, text, pause, visit, ink}) {
  for (let i = 1; i <= 3; i++) assert.ok(await ink(`#spectrum .trio figure:nth-child(${i}) canvas`) > 600, `R = r^θ trio ${i} is drawn`);

  await visit('#spectrum-main');
  assert.ok(await ink('#spectrum-main canvas') > 1200);
  await page.locator('button.set[data-for="spectrum-main"]', {hasText: 'corner θ = 0.5'}).click(); await pause(60);
  assert.equal(await text('#spectrum-main .fig-readout span:nth-child(1) output'), '1.000');
  await page.locator('button.set[data-for="spectrum-main"]', {hasText: 'McMullen'}).click(); await pause(60);
  assert.match(await text('#spectrum-main .fig-readout span:nth-child(3) output'), /log 2 \/ log 3/);

  await visit('#spectrum-gap');
  assert.ok(await ink('#spectrum-gap canvas') > 1200);
  await page.locator('button.set[data-for="spectrum-gap"]', {hasText: 'sub-exponential'}).click(); await pause(60);
  assert.match(await text('#spectrum-gap .fig-readout span:nth-child(1) output'), /dim_qA = 0/);
}
