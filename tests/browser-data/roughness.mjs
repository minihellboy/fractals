// Browser check of the exhibit "The roughness of a record". It uses every control once and tests the readings.
// The records are made with fixed seeds, so the numbers repeat. The limits below are wide enough for one record.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-roughness', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const estimates = async () => ({lines: await number('#roughness-dfa1'), parabolas: await number('#roughness-dfa2'), rs: await number('#roughness-rs')});
  const picture = () => page.locator('#roughness-canvas').evaluate(c => c.toDataURL());
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  // the button "Measure 100 records" works over several frames; the figure counts the records that it has measured
  const measure = async records => { await click('#roughness-many'); await page.waitForSelector(`${fig}[data-measured="${records}"]`); await until('#roughness-many', 'more$'); };

  // The first drawing: H = 0.7, 4,096 values, 16 windows of 256 values, lines.
  assert.equal(await text('#roughness-h-value'), '0.70'); assert.equal(await text('#roughness-chosen'), '0.70');
  assert.equal(await text('#roughness-dim'), '1.30'); assert.equal(await text('#roughness-window-value'), '256 values'); assert.equal(await text('#roughness-windows'), '16');
  assert.ok(await ink('#roughness-canvas') > 20000, 'the canvas shows the record and its running sum');
  assert.equal(await page.locator('#roughness-plot circle').count(), 30, '15 window lengths, two methods');
  assert.equal(await page.locator('#roughness-table tr.active').getAttribute('data-row'), 'dfa1');
  let e = await estimates();
  near(e.lines, .7, .08, 'lines at H = 0.7'); near(e.parabolas, .7, .08, 'parabolas at H = 0.7'); near(e.rs, .7, .08, 'R/S at H = 0.7');
  assert.equal(await text('#roughness-dfa1-mean'), '—');

  // The slider for H. At H = 0.5 the detrended methods read about 0.5 and R/S reads higher.
  await page.locator('#roughness-h').fill('0.5');
  assert.equal(await text('#roughness-h-value'), '0.50'); assert.equal(await text('#roughness-dim'), '1.50');
  const plain = await estimates();
  near(plain.lines, .5, .06, 'lines at H = 0.5'); near(plain.parabolas, .5, .06, 'parabolas at H = 0.5');
  assert.ok(plain.rs > plain.lines && plain.rs < .64, `R/S of independent values reads a little too high: ${plain.rs}`);

  // The slider for the window length: 8 windows of 512 values.
  await page.locator('#roughness-window').fill('12');
  assert.equal(await text('#roughness-window-value'), '512 values'); assert.equal(await text('#roughness-windows'), '8');

  // A straight trend: lines and R/S read too high, parabolas read the same as before.
  await click('[data-trend="linear"]'); assert.equal(await pressedOf('[data-trend="linear"]'), 'true'); assert.equal(await pressedOf('[data-trend="none"]'), 'false');
  const tilted = await estimates();
  assert.ok(tilted.lines > plain.lines + .15, `lines with a trend: ${tilted.lines}`); assert.ok(tilted.rs > plain.rs + .1, `R/S with a trend: ${tilted.rs}`);
  near(tilted.parabolas, plain.parabolas, .011, 'parabolas remove a straight trend');

  // The switch for the fit: parabolas leave less than lines in windows of 512 values, and the other row is marked.
  const left = await number('#roughness-f'), before = await picture();
  await click('[data-order="2"]'); assert.equal(await pressedOf('[data-order="2"]'), 'true');
  assert.equal(await page.locator('#roughness-table tr.active').getAttribute('data-row'), 'dfa2');
  assert.ok(await number('#roughness-f') < left / 1.5, `F with parabolas ${await number('#roughness-f')}, with lines ${left}`);
  assert.notEqual(await picture(), before, 'the fitted pieces change');
  await click('[data-order="1"]'); assert.equal(await number('#roughness-f'), left);

  // A wave: all three estimates read too high.
  await click('[data-trend="sine"]');
  const wavy = await estimates();
  for (const [name, value] of Object.entries(wavy)) assert.ok(value > .65, `${name} with a wave: ${value}`);

  // A shuffle removes memory and trend. Without the shuffle the same readings come back.
  await click('[data-shuffle="yes"]'); assert.equal(await pressedOf('[data-shuffle="yes"]'), 'true');
  const mixed = await estimates();
  near(mixed.lines, .5, .08, 'lines after the shuffle'); near(mixed.parabolas, .5, .08, 'parabolas after the shuffle'); near(mixed.rs, .55, .09, 'R/S after the shuffle');
  await click('[data-shuffle="no"]'); assert.deepEqual(await estimates(), wavy);
  await click('[data-trend="none"]'); assert.deepEqual(await estimates(), plain);

  // Play: with reduced motion the slider jumps to its far end, H = 0.9.
  await click('.play-button');
  assert.equal(await text('#roughness-h-value'), '0.90'); assert.equal(await text('#roughness-dim'), '1.10');
  assert.ok((await estimates()).lines > .78, 'a record with H = 0.9 reads high');

  // 100 records with H = 0.9: lines recover H, R/S reads too low, and the spread is small.
  await measure(100);
  assert.equal(await text('#roughness-count'), 'Mean of 100 records');
  const long = {lines: await number('#roughness-dfa1-mean'), rs: await number('#roughness-rs-mean'), sd: await number('#roughness-dfa1-sd')};
  near(long.lines, .9, .03, 'mean of lines over 100 records'); near(await number('#roughness-dfa2-mean'), .9, .03, 'mean of parabolas over 100 records');
  assert.ok(long.rs < long.lines - .02 && long.rs < .87, `R/S reads too low at H = 0.9: ${long.rs}`);
  assert.ok(long.sd > .01 && long.sd < .05, `spread of lines: ${long.sd}`);
  await measure(200); assert.equal(await text('#roughness-count'), 'Mean of 200 records');
  near(await number('#roughness-dfa1-mean'), long.lines, .02, 'the mean of 200 records is near the mean of 100');

  // A short record: 16 windows of 32 values, 9 window lengths, an empty table, and a wider spread.
  await click('[data-length="512"]'); assert.equal(await pressedOf('[data-length="512"]'), 'true');
  assert.equal(await text('#roughness-window-value'), '32 values'); assert.equal(await text('#roughness-windows'), '16');
  assert.equal(await page.locator('#roughness-window').getAttribute('max'), '8'); assert.equal(await page.locator('#roughness-plot circle').count(), 18);
  assert.equal(await text('#roughness-dfa1-mean'), '—'); assert.equal(await text('#roughness-many'), 'Measure 100 records');
  await measure(100);
  const short = await number('#roughness-dfa1-sd');
  assert.ok(short > 1.5 * long.sd, `512 values spread wider (${short}) than 4,096 values (${long.sd})`);

  // A new record: another picture, other estimates, and the table of many records is empty again.
  const old = await picture(), was = await number('#roughness-f');
  await click('#roughness-new');
  assert.notEqual(await picture(), old); assert.notEqual(await number('#roughness-f'), was);
  assert.equal(await text('#roughness-dfa1-sd'), '—'); assert.equal(await text('#roughness-h-value'), '0.90');
  await click('[data-length="4096"]'); assert.equal(await text('#roughness-window-value'), '256 values');
  await pause(50);
}
