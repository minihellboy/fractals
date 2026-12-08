// Browser check of the chapter "Symmetry under zoom": every control and every value in the text is used once, and
// the readings agree with the engine.
import {cantorMismatch, profileMismatch, mismatch, complexExponents} from '../../memory-lab/scaling/engine-symmetry.mjs';

export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const setBtn = (fig, label) => page.locator(`#symmetry button.set[data-for="${fig}"]`, {hasText: label}).first().click();

  // the spiral: under reduced motion the figure shows b = √3, half a turn
  await visit('#symmetry-spiral');
  assert.ok(await ink('#symmetry-spiral canvas') > 4000, 'the two spirals are drawn');
  assert.equal(await out('symmetry-spiral', 1), '180°'); assert.equal(await out('symmetry-spiral', 2), 'no');
  for (const [b, turn] of [['3', '360°'], ['9', '720°'], ['2', '227°']]) {
    await setBtn('symmetry-spiral', `b = ${b}`); await pause(60);
    assert.equal(await out('symmetry-spiral', 1), turn, `turn for b = ${b}`);
    assert.equal(await out('symmetry-spiral', 2), b === '2' ? 'no' : `yes, ${b} is a power of 3`);
  }
  assert.equal(await text('#symmetry-spiral .fig-slider output'), 'b = 2.000');
  await page.locator('#symmetry-spiral input[type=range]').fill('1'); await pause(40);
  assert.equal(await out('symmetry-spiral', 2), 'yes, 3 is a power of 3');
  await page.locator('#symmetry-spiral .play-button').click(); await pause(60);   // reduced motion: jumps to the end, b = 9
  assert.equal(await out('symmetry-spiral', 1), '720°');

  // the Cantor set: the mismatch is the engine's Hausdorff distance
  await visit('#symmetry-cantor');
  assert.equal(await out('symmetry-cantor', 1), cantorMismatch(2).d.toFixed(3)); assert.equal(await out('symmetry-cantor', 1), '0.333');
  for (const b of [1.5, 2, 3, 4, 9]) {
    const before = await picture('#symmetry-cantor canvas');
    await setBtn('symmetry-cantor', b === 1.5 ? 'b = 1.5' : String(b)); await pause(40);
    assert.equal(await out('symmetry-cantor', 1), cantorMismatch(b).d.toFixed(3), `d at b = ${b}`);
    if (b !== 2) assert.notEqual(await picture('#symmetry-cantor canvas'), before, `b = ${b} redraws`);
  }
  assert.equal(await out('symmetry-cantor', 1), '0.000');
  await page.locator('#symmetry-cantor input[type=range]').fill('0.5'); await pause(40);
  assert.equal(await out('symmetry-cantor', 1), cantorMismatch(3 ** .5).d.toFixed(3));
  assert.equal(await out('symmetry-cantor', 2), '0.500');
  await page.locator('#symmetry-cantor .play-button').click(); await pause(40);
  assert.equal(await out('symmetry-cantor', 2), '3.200');

  // the scan: each object, and the reading under the pointer
  await visit('#symmetry-scan');
  const canvas = page.locator('#symmetry-scan canvas'), box = await canvas.boundingBox();
  const pointAt = async u => { await page.mouse.move(box.x + 44 + u / 3.2 * (box.width - 58), box.y + box.height / 2); await pause(40); };
  const kinds = {'Cantor set': 'cantor', 'spiral, zoom only': 'spiral', 'spiral, zoom and turn': 'turned', profile: 'profile'};
  for (const [label, kind] of Object.entries(kinds)) {
    await page.locator('#symmetry-scan .fig-buttons button', {hasText: new RegExp(`^${label.replace(/[,]/g, '.')}$`)}).click(); await pause(60);
    assert.equal(await page.locator('#symmetry-scan .fig-buttons button[aria-pressed="true"]').textContent(), label);
    assert.ok(await ink('#symmetry-scan canvas') > 1500, `the curve of ${kind} is drawn`);
    await pointAt(Math.log(2.5) / Math.log(3));
    const b = await number('#symmetry-scan .fig-readout span:nth-child(1) output');
    near(b, 2.5, .03, `b under the pointer (${kind})`);
    const m = mismatch(kind === 'turned' ? 'spiral' : kind, b, {turned: kind === 'turned'});
    near(await number('#symmetry-scan .fig-readout span:nth-child(2) output'), m, .02, `mismatch of ${kind} at b = ${b}`);
    await pointAt(1); assert.equal(await out('symmetry-scan', 1), '3'); assert.equal(await out('symmetry-scan', 2), '0.000');
  }
  for (const [label, kind] of [['without the turn', 'spiral, zoom only'], ['with the turn', 'spiral, zoom and turn']]) {
    await setBtn('symmetry-scan', label); await pause(60);
    assert.equal(await page.locator('#symmetry-scan .fig-buttons button[aria-pressed="true"]').textContent(), kind);
  }

  // the profile
  await visit('#symmetry-profile');
  assert.equal(await out('symmetry-profile', 1), '0.631'); assert.equal(await out('symmetry-profile', 2), profileMismatch(2).toFixed(3));
  await setBtn('symmetry-profile', 'b = 3'); await pause(40);
  assert.equal(await out('symmetry-profile', 1), '1.000'); assert.equal(await out('symmetry-profile', 2), '0.000');
  await setBtn('symmetry-profile', 'b = 2'); await pause(40);
  assert.equal(await out('symmetry-profile', 2), '0.917');
  const logPic = await picture('#symmetry-profile canvas');
  await setBtn('symmetry-profile', 'linear axes'); await pause(40);
  assert.equal(await page.locator('#symmetry-profile .fig-buttons button[aria-pressed="true"]').textContent(), 'linear axes');
  assert.notEqual(await picture('#symmetry-profile canvas'), logPic, 'the axes change');
  await page.locator('#symmetry-profile .fig-buttons button', {hasText: 'log–log axes'}).click(); await pause(40);
  assert.equal(await picture('#symmetry-profile canvas'), logPic, 'back to the log–log axes');
  await page.locator('#symmetry-profile input[type=range]').fill('0.5'); await pause(40);
  assert.equal(await out('symmetry-profile', 2), '1.000', 'half a wiggle: the largest mismatch');
  await page.locator('#symmetry-profile .play-button').click(); await pause(40);
  assert.equal(await out('symmetry-profile', 1), '2.000');
  await setBtn('symmetry-scan', 'scan'); await pause(60);
  assert.equal(await page.locator('#symmetry-scan .fig-buttons button[aria-pressed="true"]').textContent(), 'profile');

  // the law: pointing at λ lights the purple marks of the figures
  await visit('#symmetry-complex');
  const plain = await picture('#symmetry-complex canvas');
  await page.locator('#symmetry .row.flip [data-hl="lambda"]').last().hover(); await pause(40);
  assert.notEqual(await picture('#symmetry-complex canvas'), plain, 'λ is lit in the figure');
  await page.mouse.move(5, 5); await pause(40);

  // complex exponents
  for (const lambda of [2, 3, 10]) {
    await setBtn('symmetry-complex', lambda === 2 ? 'λ = 2' : String(lambda)); await pause(40);
    assert.equal(await out('symmetry-complex', 1), `0.5 ± ${complexExponents(.5, lambda, 1)[2].im.toFixed(2)}i`);
    assert.equal(await out('symmetry-complex', 2), (Math.log(10) / Math.log(lambda)).toFixed(2));
  }
  assert.equal(await out('symmetry-complex', 1), '0.5 ± 2.73i');
  await page.locator('#symmetry-complex input[type=range]').fill(String(Math.log(5))); await pause(40);
  assert.equal(await out('symmetry-complex', 1), `0.5 ± ${complexExponents(.5, 5, 1)[2].im.toFixed(2)}i`);

  // the derivations open
  for (const d of await page.locator('#symmetry details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
