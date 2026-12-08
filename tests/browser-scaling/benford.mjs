// Browser check of the chapter "Leading digits": every control and every value in the text drives its figure, and
// the readings agree with the engine. The harness runs the page with reduced motion, so animations jump to the end.
import {makeData, leadingDigit, digitCounts, firstDigitsOfPowersOf2, powerOf2, onWheel, LAW} from '../../memory-lab/scaling/engine-benford.mjs';

const pct = p => `${(100 * p).toFixed(1)}%`;

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const reading = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const setButton = (fig, has) => page.locator(`#benford button.set[data-for="${fig}"]`, {hasText: has}).first().click();

  // 1. The tally: 2000 numbers of each list; the shares are the engine's.
  await visit('#benford-tally');
  const random = (() => { const {logs} = makeData('lognormal', 1938), c = new Array(9).fill(0); for (let i = 0; i < 2000; i++) c[leadingDigit(10 ** logs[i]) - 1]++; return c; })();
  const powers = (() => { const c = new Array(9).fill(0); for (const d of firstDigitsOfPowersOf2(2000)) c[d - 1]++; return c; })();
  assert.equal(await reading('benford-tally', 1), '2,000');
  assert.equal(await reading('benford-tally', 2), pct(random[0] / 2000)); assert.equal(await reading('benford-tally', 3), pct(random[8] / 2000));
  assert.ok(Math.abs(random[0] / 2000 - LAW[0]) < .03, 'the random list is near the law');
  assert.match(await text('#benford-tally .bf-code'), /f"\{x:e\}"/);
  await setButton('benford-tally', 'powers of 2'); await pause(80);
  assert.equal(await reading('benford-tally', 2), pct(powers[0] / 2000)); assert.equal(await reading('benford-tally', 3), pct(powers[8] / 2000));
  assert.match(await text('#benford-tally .bf-code'), /str\(x\)\[0\]/);
  assert.match(await text('#benford-tally .bf-code'), /n = 1999/);
  await page.locator('#benford-tally .fig-buttons button', {hasText: 'Random'}).click(); await pause(80);
  assert.equal(await reading('benford-tally', 2), pct(random[0] / 2000));
  await page.locator('#benford-tally .fig-buttons button', {hasText: 'Powers of 2'}).click(); await pause(80);
  assert.equal(await reading('benford-tally', 2), pct(powers[0] / 2000));
  await page.locator('#benford-tally .fig-step').click(); await pause(80);
  assert.equal(await reading('benford-tally', 1), '2,000');
  await setButton('benford-tally', 'random numbers'); await pause(80);
  assert.ok(await ink('#benford-tally canvas') > 2000, 'the bars are drawn');

  // 2. The spiral: 2, 20 and 200 have the same position u = log₁₀ 2 and the same digit.
  await visit('#benford-spiral');
  for (const [has, k] of [['x = 2', 0], ['20', 1], ['200', 2]]) {
    await setButton('benford-spiral', has); await pause(60);
    assert.equal(await reading('benford-spiral', 1), `${k} + 0.301`, `x = ${has}`);
    assert.equal(await reading('benford-spiral', 2), '2'); assert.equal(await reading('benford-spiral', 3), LAW[1].toFixed(3));
  }
  await setButton('benford-spiral', '1.5'); await pause(60);
  assert.equal(await reading('benford-spiral', 2), '1'); assert.equal(await reading('benford-spiral', 3), '0.301');
  await setButton('benford-spiral', '9.5'); await pause(60);
  assert.equal(await reading('benford-spiral', 2), '9'); assert.equal(await reading('benford-spiral', 3), '0.046');
  const before = await picture('#benford-spiral canvas');
  await page.locator('#benford-spiral input[type=range]').fill('1.5'); await pause(60);
  const w = onWheel(10 ** 1.5);
  assert.equal(await reading('benford-spiral', 1), `${w.k} + ${w.u.toFixed(3)}`); assert.equal(await reading('benford-spiral', 2), String(w.d));
  assert.notEqual(await picture('#benford-spiral canvas'), before, 'the slider moves x');

  // 3. The three small wheels are drawn.
  for (const id of ['benford-six', 'benford-even', 'benford-narrow']) { await visit(`#${id}`); assert.ok(await ink(`#${id} canvas`) > 3000, `${id} is drawn`); }

  // 4. The change of units: the values in the text, the buttons, the slider and its play button.
  await visit('#benford-units');
  const units = async (kind, a) => {
    const c = digitCounts(makeData(kind).logs, Math.log10(a), 1000);
    assert.equal(await reading('benford-units', 2), `${pct(c[0] / 1000)} (${c[0]} of 1000)`, `${kind}, a = ${a}`);
    return c;
  };
  assert.equal(await reading('benford-units', 1), '0.000 turn');
  await units('lognormal', 1);
  await setButton('benford-units', 'six decades'); await pause(60); await units('lognormal', 1);
  await setButton('benford-units', '120 to 190'); await pause(60);
  assert.deepEqual(await units('narrow', 1), [1000, 0, 0, 0, 0, 0, 0, 0, 0]);
  await page.locator('#benford button.set[data-for="benford-units"][data-set*="narrow"][data-set*="\\"a\\":2"]').click(); await pause(60);
  assert.equal(await reading('benford-units', 1), '0.301 turn');
  const two = await units('narrow', 2); assert.equal(two[1] + two[2], 1000, 'after × 2 the digits are 2 and 3');
  await setButton('benford-units', 'even'); await pause(60);
  const even = await units('uniform', 1); assert.ok(Math.abs(even[0] / 1000 - 1 / 9) < .03);
  await page.locator('#benford button.set[data-for="benford-units"][data-set*="uniform"][data-set*="\\"a\\":2"]').click(); await pause(60);
  const evenTwo = await units('uniform', 2); assert.ok(Math.abs(evenTwo[0] / 1000 - 5 / 9) < .04, 'the even spread jumps to about 5/9');
  for (const [kind, label] of [['narrow', '120 to 190'], ['lognormal', 'Six decades'], ['uniform', 'Even']]) {
    await page.locator('#benford-units .fig-buttons button', {hasText: label}).click(); await pause(60);
    assert.equal(await page.locator('#benford-units .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), kind);
    await units(kind, 2);
  }
  await page.locator('#benford-units .fig-buttons button', {hasText: 'Six decades'}).click();
  await page.locator('#benford-units input[type=range]').fill('0.7'); await pause(60);
  assert.equal(await reading('benford-units', 1), '0.700 turn'); await units('lognormal', 10 ** .7);
  assert.ok(Number((await reading('benford-units', 3)).split(' ')[0]) < 5, 'six decades stay near the law');
  await page.locator('#benford-units .play-button').click(); await pause(100);
  assert.equal(await reading('benford-units', 1), '1.000 turn', 'play runs a to 10, one whole turn');
  await units('lognormal', 1);

  // A symbol in the text lights the same thing in the figures.
  const lit = await picture('#benford-units canvas');
  await page.locator('#benford [data-hl="a"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#benford-units canvas'), lit, 'pointing at a lights the turn');
  await page.mouse.move(0, 0);

  // 5. The powers of 2: the readings come from the exact integers.
  await visit('#benford-powers');
  const digits = firstDigitsOfPowersOf2(1000), ones = digits.filter(d => d === 1).length, big = powerOf2(999);
  assert.equal(await reading('benford-powers', 1), '999');
  assert.equal(await reading('benford-powers', 2), `${big.slice(0, 24)}… (${big.length} digits)`);
  assert.equal(await reading('benford-powers', 3), `${pct(ones / 1000)} of 1000`);
  await setButton('benford-powers', 'n = 46'); await pause(80);
  assert.equal(await reading('benford-powers', 1), '46'); assert.equal(await reading('benford-powers', 2), powerOf2(46));
  assert.equal(powerOf2(46)[0], '7'); assert.equal(powerOf2(36)[0], '6');
  // point at the cell of n = 57 (column 5, row 7) on the grid
  const box = await page.locator('#benford-powers canvas').boundingBox();
  const cell = await page.evaluate(() => { const c = document.querySelector('#benford-powers canvas'), w = c.getBoundingClientRect().width, h = c.getBoundingClientRect().height; return {w, h}; });
  const side = cell.w / cell.h > 1.6, gl = side ? cell.h + 46 : 34, gt = side ? 24 : null;
  if (side) {
    const cw = (cell.w - 6 - gl) / 100, ch = (cell.h - 30 - gt) / 10;
    await page.mouse.move(box.x + gl + 5.5 * cw, box.y + gt + 7.5 * ch); await pause(60);
    assert.equal(await reading('benford-powers', 1), '57'); assert.equal(await reading('benford-powers', 2), '144115188075855872');
    await page.mouse.move(0, 0); await pause(60);
  }
  await page.locator('#benford-powers .fig-step').click(); await pause(100);
  assert.equal(await reading('benford-powers', 1), '999', 'run again ends at n = 999');
  assert.ok(await ink('#benford-powers canvas') > 20000, 'the wheel and the grid are drawn');

  // The derivation opens.
  await page.locator('#benford details.derive summary').click();
  assert.ok(await page.locator('#benford details.derive').evaluate(d => d.open));
}
