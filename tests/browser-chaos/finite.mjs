// Browser check of the chapter "On a computer, every run loops": the values in the text drive the figures, every
// control works, and the readings agree with the engine.
import {logisticStep, startState, findCycle, floatDoublingRun, rotationIncrement, rotationPeriod, gcd, randomMapEstimate, sampleRuns, states} from '../../memory-lab/chaos/engine-finite.mjs';

const fmt = n => Math.round(n).toLocaleString('en-US');
// the same sample of 24 runs per b as the figure of loop length against b
const table = map => Array.from({length: 23}, (_, i) => {
  const bits = 8 + i, runs = sampleRuns(map, bits, 24), mean = key => runs.reduce((s, r) => s + r[key], 0) / runs.length;
  return {bits, tail: mean('tail'), period: mean('period'), zero: runs.filter(r => r.toZero).length, N: states(map, bits)};
});
const rho = (bits, x0) => findCycle(logisticStep(bits), startState('logistic', x0, bits));

export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  // the letter ρ: the three settings in the text, then both sliders
  await visit('#finite-rho');
  const reading = i => text(`#finite-rho .fig-readout span:nth-child(${i}) output`);
  for (const bits of [8, 13, 10]) {
    await page.locator('#finite button.set[data-for="finite-rho"]', {hasText: `b = ${bits}`}).click(); await pause(80);
    const {tail, period} = rho(bits, .3);
    assert.equal(await reading(1), fmt(2 ** bits + 1)); assert.equal(await reading(2), fmt(tail)); assert.equal(await reading(3), fmt(period));
  }
  assert.deepEqual(rho(8, .3), {tail: 5, period: 8}); assert.deepEqual(rho(13, .3), {tail: 14, period: 20}); assert.deepEqual(rho(10, .3), {tail: 39, period: 1});
  const sliders = page.locator('#finite-rho input[type=range]');
  await sliders.nth(0).fill('14'); await pause(80);
  assert.equal(await reading(3), fmt(rho(14, .3).period));
  await sliders.nth(1).fill('0.45'); await pause(80);
  assert.equal(await reading(2), fmt(rho(14, .45).tail)); assert.equal(await reading(3), fmt(rho(14, .45).period));
  assert.ok(await ink('#finite-rho canvas') > 1500, 'the run and the letter ρ are drawn');

  // the bits of a double: the starts in the text and in the figure, and the number of passes to 0
  await visit('#finite-bits');
  const passes = async () => Number((await text('#finite-bits .fig-readout span:nth-child(1) output')).split(' of ')[1]);
  assert.equal(await passes(), 54, '0.3 reaches 0 after 54 passes');
  for (const [key, x, label] of [['0.1', .1, '0.1'], ['1/3', 1 / 3, '1/3'], ['pi', Math.PI - 3, 'π − 3']]) {
    await page.locator('#finite button.set[data-for="finite-bits"]', {hasText: label}).click(); await pause(80);
    assert.equal(await passes(), floatDoublingRun(x).length - 1, `passes for ${key}`);
  }
  assert.equal(await text('#finite-bits .fig-readout span:nth-child(2) output'), '0', 'the last row is 0');
  await page.locator('#finite button.set[data-for="finite-bits"]', {hasText: 'Math.random()'}).click(); await pause(80);
  const n = await passes(); assert.ok(n >= 1 && n <= 1074, `Math.random() reaches 0 after ${n} passes`);
  await page.locator('#finite-bits .fig-buttons button', {hasText: '0.3'}).click(); await pause(80);
  assert.equal(await passes(), 54);
  await page.locator('#finite-bits .fig-step').click(); await pause(80);
  // point at row 2: on the computer 0.19999999999999996, on paper 0.2
  const box = await page.locator('#finite-bits canvas').boundingBox();
  const rows = (box.height - 34 - 26) / 57;
  await page.mouse.move(box.x + box.width / 2, box.y + 34 + rows * 2.5); await pause(80);
  assert.equal(await text('#finite-bits .fig-readout span:nth-child(1) output'), '2 of 54');
  assert.equal(await text('#finite-bits .fig-readout span:nth-child(2) output'), String(floatDoublingRun(.3)[2]));
  assert.equal(await text('#finite-bits .fig-readout span:nth-child(3) output'), '0.2');
  await page.mouse.move(0, 0);
  assert.ok(await ink('#finite-bits canvas') > 3000, 'the rows of bits are drawn');

  // loop length against b: the values in the text, the slider and the map buttons
  await visit('#finite-growth');
  const g = i => text(`#finite-growth .fig-readout span:nth-child(${i}) output`);
  for (const [map, bits, label] of [['logistic', 16, 'b = 16'], ['logistic', 19, 'b = 19'], ['random', 19, 'random map']]) {
    await page.locator('#finite button.set[data-for="finite-growth"]', {hasText: label}).click(); await pause(120);
    const o = table(map).find(r => r.bits === bits);
    assert.equal(await g(2), `${fmt(o.tail)} · ${fmt(o.period)} (√(πN/8) = ${fmt(randomMapEstimate(o.N))})`);
    assert.equal(await g(3), `${o.zero} of 24`);
  }
  assert.ok(table('logistic').find(r => r.bits === 16).zero >= 20, 'at b = 16 most runs end at 0');
  await page.locator('#finite-growth .fig-buttons button', {hasText: 'Rounded logistic'}).click(); await pause(120);
  await page.locator('#finite-growth input[type=range]').fill('30'); await pause(80);
  assert.equal(await g(1), '2³⁰ + 1');
  const before = await picture('#finite-growth canvas');
  const gb = await page.locator('#finite-growth canvas').boundingBox();
  await page.mouse.move(gb.x + 44 + 3.5 / 23 * (gb.width - 56), gb.y + gb.height / 2); await pause(80);
  assert.match(await g(1), /^2¹¹/, 'pointing at a column chooses its b');
  assert.notEqual(await picture('#finite-growth canvas'), before);
  await page.mouse.move(0, 0);

  // the rotation: the three settings in the text, the slider and the buttons; the loop is 2^b / gcd(A, 2^b)
  await visit('#finite-rotation');
  const q = i => text(`#finite-rotation .fig-readout span:nth-child(${i}) output`);
  for (const [alpha, a, bits, label] of [['golden', (Math.sqrt(5) - 1) / 2, 6, '(√5 − 1)/2'], ['third', 1 / 3, 8, 'α = 1/3'], ['eighths', 3 / 8, 8, 'α = 3/8']]) {
    await page.locator('#finite button.set[data-for="finite-rotation"]', {hasText: label}).click(); await pause(80);
    const A = rotationIncrement(a, bits);
    assert.equal(await q(1), `${fmt(A)} = ${A.toString(2)}₂`); assert.equal(await q(2), fmt(gcd(A, 2 ** bits))); assert.equal(await q(3), fmt(rotationPeriod(A, bits)));
  }
  assert.equal(await q(3), '8');
  await page.locator('#finite-rotation .fig-buttons button', {hasText: '√2 − 1'}).click(); await pause(80);
  await page.locator('#finite-rotation input[type=range]').fill('10'); await pause(80);
  assert.equal(await q(3), fmt(rotationPeriod(rotationIncrement(Math.SQRT2 - 1, 10), 10)));
  await page.locator('#finite-rotation .fig-buttons button', {hasText: '(√5 − 1)/2'}).click(); await pause(80);
  assert.equal(await q(3), fmt(rotationPeriod(rotationIncrement((Math.sqrt(5) - 1) / 2, 10), 10)));

  // the three histograms are drawn, with the loops that the text names
  const hists = page.locator('#finite .trio figure');
  for (const [i, period] of [[0, 1], [1, 416], [2, 11970]]) {
    assert.equal(Number(await hists.nth(i).getAttribute('data-period')), period);
    assert.ok(await ink(`#finite .trio figure:nth-child(${i + 1}) canvas`) > 600, `histogram ${i + 1} is drawn`);
  }

  // a symbol in the text lights the figures
  await page.locator('#finite [data-hl="est"]').first().hover(); await pause(60);
  assert.ok(await page.locator('#finite [data-hl="est"].is-lit').count() > 0);
  await page.mouse.move(0, 0);

  // the derivations open
  for (const d of await page.locator('#finite details.derive summary').all()) await d.click();
  assert.equal(await page.locator('#finite details.derive[open]').count(), 4);
}
