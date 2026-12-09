// Chapter 4: Carpets
export async function check({page, assert, text, pause, visit, ink}) {
  await visit('#carpets-designer');
  const dim = async k => Number(await text(`#carpets-designer [data-dim="${k}"]`));
  assert.deepEqual([await dim('assouad'), await dim('box'), await dim('hausdorff'), await dim('lower')], [1.6309, 1.3691, 1.3497, 1]);
  await page.locator('button.set[data-for="carpets-designer"]', {hasText: 'uniform'}).click(); await pause(60);
  assert.deepEqual([await dim('assouad'), await dim('box'), await dim('hausdorff'), await dim('lower')], [1.6309, 1.6309, 1.6309, 1.6309]);
  await page.locator('button.set[data-for="carpets-designer"]', {hasText: 'McMullen'}).click(); await pause(60);
  assert.ok(await ink('#carpets-designer [data-pane="whole"] canvas') > 500);

  await visit('#carpets-squares');
  assert.ok(await ink('#carpets-squares canvas') > 1200);
  assert.equal(
    await text('#carpets-squares .fig-readout span:nth-child(1) output'),
    await text('#carpets-squares .fig-readout span:nth-child(2) output'),
    'enumerated count matches product formula'
  );
  await page.locator('button.set[data-for="carpets-squares"]', {hasText: 'middle zone gone'}).click(); await pause(60);
  assert.match(await text('#carpets-squares .fig-readout span:nth-child(3) output'), /pure Assouad/);

  await visit('#carpets-jensen');
  assert.ok(await ink('#carpets-jensen canvas') > 800, 'Jensen concavity figure is drawn');
  assert.notEqual(await text('#carpets-jensen .fig-readout span:nth-child(3) output'), '0 (uniform columns)');
}
