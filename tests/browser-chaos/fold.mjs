// Browser check of the chapter "Stretch and fold": every control and every value in the text drives its figure, and
// the readings agree with the engine. The harness runs with reduced motion, so each animation jumps to its end.
import {HENON, HENON_FRAMES, orbitPoints, areaFactor, squareImage, polygonLength, accumulate, settle, lyapunov} from '../../memory-lab/chaos/engine-fold.mjs';

const SQUARE = {cx: 0, cy: -.1, side: .7};                     // the square of figs/fold-parts.mjs
const minus = s => s.replace(/-/g, '−');
const stateText = start => { const o = orbitPoints('henon', HENON, start, 100000), k = o.count - 1; return minus(`(${o.xs[k].toFixed(3)}, ${o.ys[k].toFixed(3)})`); };

export async function check({page, assert, text, pause, until, visit, ink, picture}) {
  // 1. the cloud: 100,000 passes from each start; the reading is the last state of the engine's run
  await visit('#fold-cloud');
  await page.waitForSelector('#fold-cloud[data-state="done"]');
  const xy = () => text('#fold-cloud .fig-readout span:nth-child(2) output');
  assert.equal(await text('#fold-cloud .fig-readout span:nth-child(1) output'), '100,000');
  assert.equal(await xy(), stateText([0, 0]));
  assert.ok(await ink('#fold-cloud canvas') > 3000, 'the attractor is drawn');
  for (const [start, label] of [[[-1, .4], '(−1, 0.4)'], [[.6, -.3], '(0.6, −0.3)']]) {
    await page.locator('#fold button.set[data-for="fold-cloud"]', {hasText: label}).click(); await pause(80);
    assert.equal(await xy(), stateText(start), `the run from ${label}`);
    assert.equal(await page.locator('#fold-cloud .fig-buttons button[aria-pressed="true"]').textContent(), label);
  }
  await page.locator('#fold-cloud .fig-buttons button', {hasText: '(0, 0)'}).click(); await pause(80);
  assert.equal(await xy(), stateText([0, 0]));
  await page.locator('#fold-cloud .fig-buttons button', {hasText: '(−1, 0.4)'}).click(); await pause(80);
  await page.locator('#fold-cloud .fig-buttons button', {hasText: '(0.6, −0.3)'}).click(); await pause(80);
  await page.locator('#fold-cloud .fig-step').click(); await pause(80);
  assert.equal(await xy(), stateText([.6, -.3]), 'run again keeps the start');

  // 2. one pass in three parts: the areas measured on the drawn shapes are the engine's factors 1, b, b (turned over)
  await visit('#fold-parts');
  const areas = () => Promise.all([1, 2, 3].map(i => text(`#fold-parts .fig-readout span:nth-child(${i}) output`)));
  const expect = ['× 1.00', `× ${areaFactor('henon', HENON, 2).toFixed(2)}`, `× ${areaFactor('henon', HENON, 3).toFixed(2)}, turned over`];
  assert.deepEqual(await areas(), expect);
  for (const part of ['Fold', 'Squeeze', 'Flip']) {
    await page.locator('#fold button.set[data-for="fold-parts"]', {hasText: part}).click(); await pause(80);
    assert.deepEqual(await areas(), expect, `after the button ${part}`);
  }
  await page.locator('#fold-parts .fig-step').click(); await pause(80);
  assert.deepEqual(await areas(), expect);
  for (let i = 1; i <= 3; i++) assert.ok(await ink(`#fold-parts .fold-panel:nth-child(${i}) canvas`) > 2000, `panel ${i} is drawn`);

  // 3. the square after n passes: area bⁿ and the length of the outline as the engine measures it
  await visit('#fold-square');
  const area = () => text('#fold-square .fig-readout span:nth-child(1) output'), length = () => text('#fold-square .fig-readout span:nth-child(2) output');
  const engineLength = n => polygonLength(squareImage('henon', HENON, 3 * n, SQUARE, {tol: .004})) / (4 * SQUARE.side);
  await until('#fold-square .fig-readout span:nth-child(1) output', '0\\.3⁶');
  assert.equal(await area(), '0.3⁶ = 7.3 × 10⁻⁴');
  for (const [n, a] of [[1, '0.3¹ = 0.3'], [3, '0.3³ = 0.027'], [8, '0.3⁸ = 6.6 × 10⁻⁵']]) {
    await page.locator('#fold button.set[data-for="fold-square"]', {hasText: `n = ${n}`}).click(); await pause(150);
    assert.equal(await area(), a);
    assert.equal(await length(), engineLength(n).toFixed(1), `length after ${n} passes`);
  }
  const before = await picture('#fold-square canvas');
  await page.locator('#fold-square input[type=range]').fill('10'); await pause(200);
  assert.equal(await area(), '0.3¹⁰ = 5.9 × 10⁻⁶');
  assert.ok(Number(await length()) > 50, 'the outline is long after 10 passes');
  assert.notEqual(await picture('#fold-square canvas'), before, 'the slider changes the picture');
  await page.locator('#fold-square input[type=range]').fill('0'); await pause(100);
  assert.equal(await area(), '1'); assert.equal(await length(), '1.0');

  // the derivation opens
  await page.locator('#fold details.derive summary').click();
  assert.ok(await page.locator('#fold details.derive').evaluate(d => d.open));

  // 4. the zoom: one run of 5 × 10⁷ passes; the count in Hénon's smallest frame is the engine's
  await visit('#fold-zoom');
  await page.waitForSelector('#fold-zoom[data-state="done"]', {timeout: 60000});
  const r = ([x0, x1, y0, y1]) => ({x0, x1, y0, y1, w: 640, h: 256, counts: new Uint32Array(640 * 256), hits: 0});
  const small = r(HENON_FRAMES[2]), [sx, sy] = settle('henon', HENON);
  accumulate('henon', HENON, {x: sx, y: sy, n: 0}, 5e7, [small]);
  assert.equal(await text('#fold-zoom .fig-readout span:nth-child(1) output'), '50,000,000');
  assert.equal(await text('#fold-zoom .fig-readout span:nth-child(2) output'), small.hits.toLocaleString('en-US'));
  for (let i = 1; i <= 4; i++) assert.ok(await ink(`#fold-zoom .fold-zoom-cell:nth-child(${i}) canvas`) > 1000, `view ${i} is drawn`);
  for (const [k, label] of [[0, 'the whole'], [1, '20 ×'], [2, '200 ×'], [3, '2,000 ×']]) {
    await page.locator('#fold button.set[data-for="fold-zoom"]', {hasText: label}).click(); await pause(60);
    assert.equal(await page.locator('#fold-zoom .fold-zoom-cell.is-lit').count(), 1);
    assert.equal(await page.locator(`#fold-zoom .fold-zoom-cell:nth-child(${k + 1})`).evaluate(c => c.classList.contains('is-lit')), true, label);
  }
  // pointing at a word in the text draws the stretched direction in the views
  const plain = await picture('#fold-zoom .fold-zoom-cell:nth-child(4) canvas');
  await page.locator('#fold [data-hl="stretch"]').hover(); await pause(60);
  assert.notEqual(await picture('#fold-zoom .fold-zoom-cell:nth-child(4) canvas'), plain, 'the stretched direction is drawn');
  await page.mouse.move(5, 5); await pause(60);

  // 5. the Ikeda map: the exponent is the engine's, and the loops have the lengths that the text gives
  await visit('#fold-ikeda');
  const lam = () => text('#fold-ikeda .fig-readout span:nth-child(1) output');
  // Math.sin and Math.cos may differ in the last bit between JavaScript engines, and along a chaotic run such a
  // difference grows; so the estimate in the browser agrees with the engine here only to about 0.01.
  const lamNear = async u => { const got = Number((await lam()).replace('−', '-')), want = lyapunov('ikeda', {u}, {steps: 30000, skip: 2000}).largest; assert.ok(Math.abs(got - want) < .03, `λ for u = ${u}: ${got} against ${want}`); return got; };
  assert.ok(await lamNear(.9) > 0);
  for (const [u, loop] of [['0.85', '10'], ['0.6', '4'], ['u = 0.9', '']]) {
    await page.locator('#fold button.set[data-for="fold-ikeda"]', {hasText: u}).click(); await pause(80);
    assert.equal(await page.locator('#fold-ikeda').getAttribute('data-loop'), loop, `u = ${u}`);
    const got = await lamNear(Number(u.replace('u = ', ''))); assert.ok(loop ? got < 0 : got > 0);
  }
  await page.locator('#fold-ikeda input[type=range]').fill('0.7'); await pause(80);
  assert.ok(await lamNear(.7) > 0);
  assert.equal(await text('#fold-ikeda .fig-readout span:nth-child(2) output'), '0.490');
}
