// Browser check of the exhibit "The dimension of an attractor from one record". It uses every control once and tests the readings.
// The records are made from fixed starting points and fixed seeds, so the numbers repeat. The limits are wide enough for other records too.
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const fig = '#fig-attractor', click = sel => page.locator(`${fig} ${sel}`).click();
  const pressedOf = sel => page.locator(`${fig} ${sel}`).getAttribute('aria-pressed');
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  // A count of some million pairs is spread over many frames. The reading of the pairs is a plain number when the count is complete.
  const counted = () => until('#attractor-pairs', '^[0-9,]+$');
  // the six slopes of the table; a dash, for too few close pairs, reads as NaN
  const slopes = () => page.locator('#attractor-slopes [data-m]').evaluateAll(cells => cells.map(c => Number(c.textContent)));
  const picture = () => page.locator('#attractor-canvas').evaluate(c => c.toDataURL());
  const chosen = () => page.locator('#attractor-slopes td.active').getAttribute('data-m');

  // The first drawing: the Hénon map, 4,000 points, m = 2, pairs close in time left out.
  await counted();
  assert.equal(await pressedOf('[data-record="henon"]'), 'true'); assert.equal(await pressedOf('[data-close="out"]'), 'true');
  assert.equal(await text('#attractor-m-value'), 'm = 2'); assert.equal(await text('#attractor-n-value'), '4,000 points'); assert.equal(await chosen(), '2');
  // 4,000 points, without the pairs that are 10 steps or less apart: (4000 − 11)(4000 − 10)/2 pairs
  assert.equal(await number('#attractor-pairs'), 3989 * 3990 / 2);
  assert.match(await text('#attractor-what'), /Hénon map.*delay τ is 1 step/); assert.match(await text('#attractor-close-note'), /10 steps or less apart in time are left out/);
  assert.ok(await ink('#attractor-canvas') > 8000, 'the canvas shows the record and the points');
  assert.equal(await page.locator('#attractor-plot circle').count() > 30, true, 'the plot shows the dots of the chosen curve');
  assert.equal(await page.locator('#attractor-plot line').count(), 1, 'the plot shows the fitted line');
  assert.equal(await page.locator('#attractor-plot polyline').count(), 7, 'five other curves and two dashed lines');
  let s = await slopes();
  near(await number('#attractor-slope'), s[1], .0051, 'the reading is the slope for m = 2'); near(s[1], 1.22, .08, 'Hénon map, m = 2');
  assert.ok(s[0] < 1 && s[0] > .85, `one coordinate cannot show more than 1: ${s[0]}`);
  for (let m = 3; m <= 6; m++) near(s[m - 1], 1.22, .1, `Hénon map, m = ${m}: the slope has stopped growing`);
  assert.equal(await text('#attractor-known'), '1.220 ± 0.036'); assert.match(await text('#attractor-known-label'), /Sprott and Rowlands \(2001\)/);
  // the bound of Eckmann and Ruelle for 4,000 points and a fit that ends at 2^-3.5 of the spread
  near(await number('#attractor-bound'), 2 * Math.log(4000) / Math.log(2 ** 3.5), .05, 'bound for 4,000 points');

  // The slider for m reads the same count again. No pair is counted twice.
  const before = await picture();
  await page.locator('#attractor-m').fill('5');
  assert.equal(await text('#attractor-m-value'), 'm = 5'); assert.equal(await chosen(), '5'); assert.equal(await number('#attractor-slope'), Number(s[4].toFixed(2)));
  assert.equal(await number('#attractor-pairs'), 3989 * 3990 / 2); assert.notEqual(await picture(), before, 'the canvas marks five values of the record');
  assert.match(await text('#attractor-slope-label'), /m = 5/);
  // The play button stands beside the label of the slider. With reduced motion it goes to the end of the range.
  await click('.play-button');
  assert.equal(await text('#attractor-m-value'), 'm = 6'); assert.equal(await page.locator('#attractor-m').inputValue(), '6'); assert.equal(await number('#attractor-slope'), Number(s[5].toFixed(2)));

  // The Lorenz system: the slope is below 2 for m = 2 and near 2 from m = 3 on.
  await click('[data-record="lorenz"]'); await counted();
  assert.equal(await pressedOf('[data-record="lorenz"]'), 'true'); assert.equal(await pressedOf('[data-record="henon"]'), 'false');
  assert.match(await text('#attractor-what'), /Lorenz system.*delay τ is 3 values/); assert.match(await text('#attractor-close-note'), /40 values or less/);
  assert.equal(await number('#attractor-pairs'), 3959 * 3960 / 2); assert.equal(await text('#attractor-known'), '2.049 ± 0.096');
  s = await slopes();
  near(s[0], 1, .05, 'Lorenz system, m = 1'); assert.ok(s[1] > 1.6 && s[1] < 1.9, `Lorenz system, m = 2: ${s[1]}`);
  for (let m = 3; m <= 6; m++) near(s[m - 1], 2.02, .15, `Lorenz system, m = ${m}`);
  assert.equal(await text('#attractor-m-value'), 'm = 6', 'the slider keeps its place'); near(await number('#attractor-slope'), s[5], .0051, 'the reading is the slope for m = 6');

  // White noise: the slope grows with m.
  await click('[data-record="noise"]'); await counted();
  s = await slopes();
  for (let m = 1; m <= 4; m++) near(s[m - 1], m, .12 * m, `white noise, m = ${m}`);
  assert.ok(s[4] > 4, `white noise, m = 5: ${s[4]}`); assert.equal(await text('#attractor-known'), '6'); assert.match(await text('#attractor-known-label'), /white noise/);

  // The slider for the number of points. With 1,000 points there are too few close pairs in six dimensions, and the bound is lower.
  await page.locator('#attractor-n').fill('1000'); await counted();
  assert.equal(await text('#attractor-n-value'), '1,000 points'); assert.equal(await number('#attractor-pairs'), 989 * 990 / 2);
  assert.equal(await text('#attractor-slope'), '—'); assert.equal(await page.locator('#attractor-plot line').count(), 0, 'no line without a fit');
  near(await number('#attractor-bound'), 2 * Math.log(1000) / Math.log(2 ** 3.5), .05, 'bound for 1,000 points');
  s = await slopes(); near(s[1], 2, .2, 'white noise with 1,000 points, m = 2'); assert.ok(Number.isNaN(s[5]));
  await page.locator('#attractor-n').fill('4000'); await counted();
  assert.equal(await number('#attractor-pairs'), 3989 * 3990 / 2);

  // The random walk. With the pairs close in time left out it reads like noise.
  await click('[data-record="walk"]'); await counted(); await page.locator('#attractor-m').fill('4');
  assert.match(await text('#attractor-what'), /random walk.*delay τ is 100 values/); assert.match(await text('#attractor-close-note'), /100 values or less/);
  assert.equal(await number('#attractor-pairs'), 3899 * 3900 / 2); assert.equal(await text('#attractor-known'), '2 (all pairs)');
  const corrected = await slopes();
  for (let m = 1; m <= 3; m++) near(corrected[m - 1], m, .15 * m, `random walk with the correction, m = ${m}`);
  assert.ok(corrected[3] > 3.3, `random walk with the correction, m = 4: ${corrected[3]}`);

  // The switch for the pairs that are close in time. With every pair counted the slopes stop growing: the misleading reading.
  await click('[data-close="in"]'); await counted();
  assert.equal(await pressedOf('[data-close="in"]'), 'true'); assert.equal(await pressedOf('[data-close="out"]'), 'false');
  assert.equal(await text('#attractor-close-note'), 'Every pair of points is counted.'); assert.equal(await number('#attractor-pairs'), 3999 * 4000 / 2);
  const all = await slopes();
  for (let m = 3; m <= 6; m++) assert.ok(all[m - 1] > 1.7 && all[m - 1] < 3, `random walk, every pair counted, m = ${m}: ${all[m - 1]}`);
  assert.ok(all[5] - all[2] < .6, `the slopes have nearly stopped growing: ${all}`); assert.ok(corrected[3] - all[3] > 1, 'the correction changes the reading');
  near(await number('#attractor-slope'), all[3], .0051, 'the reading is the slope for m = 4');

  // A new record: another walk, the same behaviour, other numbers.
  await click('#attractor-new'); await counted();
  const second = await slopes();
  assert.notDeepEqual(second, all, 'the new record has other slopes');
  for (let m = 3; m <= 6; m++) assert.ok(second[m - 1] > 1.7 && second[m - 1] < 3, `second walk, m = ${m}: ${second[m - 1]}`);

  // Back to the correction, and to the Hénon map: there the correction changes almost nothing.
  await click('[data-record="henon"]'); await counted(); const plain = await slopes();
  await click('[data-close="out"]'); await counted(); const clean = await slopes();
  assert.equal(await pressedOf('[data-close="out"]'), 'true');
  for (let m = 2; m <= 6; m++) { near(clean[m - 1], plain[m - 1], .03, `Hénon map, m = ${m}, with and without the correction`); near(clean[m - 1], 1.22, .1, `Hénon map, second record, m = ${m}`); }
  assert.equal(await page.locator(`${fig}`).getAttribute('data-state'), 'done');
}
