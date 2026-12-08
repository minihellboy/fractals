// Browser check of the chapter "How fast an error grows": the values in the text drive the figures, every control
// changes its figure, and the readings agree with the engine.
import {pair, firstAbove, lyapunov, stepsPerDigit, findCycle, runningMean, toBits, tentBits, commonBits, knownBits, bitsToX, hInverse} from '../../memory-lab/chaos/engine-lyapunov.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const click = async (fig, label) => { await page.locator(`#lyapunov button.set[data-for="${fig}"]`, {hasText: label}).first().click(); await pause(80); };
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);

  // the two runs: the program shows r, the trace shows the states of the last pass
  await visit('#lyapunov-twin');
  for (const r of ['3.7', '4', '3.2']) {
    await click('lyapunov-twin', `r = ${r}`);
    const code = await text('#lyapunov-twin .lyapunov-code'), run = pair(Number(r), .3, 1e-10, 80);
    assert.match(code, new RegExp(`r = ${r}\\n`), `the program shows r = ${r}`);
    assert.match(code, /pass 80:/);
    assert.ok(code.includes(`a = ${run.a[80].toFixed(12)}`) && code.includes(`b = ${run.b[80].toFixed(12)}`), `the states of pass 80 at r = ${r}`);
    assert.equal(await page.locator('#lyapunov-twin .fig-buttons button[aria-pressed="true"]').textContent(), r === '3.2' ? 'r = 3.2' : r);
  }
  assert.match(await text('#lyapunov-twin .lyapunov-code'), /all 12 decimals agree/, 'at r = 3.2 the loop removes the bug');
  assert.equal(firstAbove(pair(3.7, .3, 1e-10, 80).d, .1), 62, 'the text says pass 62');
  await page.locator('#lyapunov-twin .fig-buttons button', {hasText: '3.7'}).click(); await pause(60);
  const twin = await picture('#lyapunov-twin canvas');
  await page.locator('#lyapunov-twin .fig-step').click(); await pause(60);
  assert.ok(await ink('#lyapunov-twin canvas') > 1500, 'the two runs are drawn');
  assert.equal(await picture('#lyapunov-twin canvas'), twin, 'run again ends in the same picture');

  // the error on a log scale: buttons in the text set the first error and r; the readings follow the engine
  await visit('#lyapunov-gap');
  assert.equal(await out('lyapunov-gap', 1), lyapunov(3.7).toFixed(3));
  assert.equal(await out('lyapunov-gap', 2), stepsPerDigit(lyapunov(3.7)).toFixed(2));
  for (const k of [6, 10, 15]) {
    await click('lyapunov-gap', `10−${k}`);
    assert.equal(await page.locator('#lyapunov-gap input[type=range]').inputValue(), String(k));
    assert.equal(await out('lyapunov-gap', 3), String(firstAbove(pair(3.7, .3, 10 ** -k, 100).d, .1)), `crossing for 10^-${k}`);
  }
  await page.locator('#lyapunov-gap input[type=range]').fill('4'); await pause(60);
  assert.equal(await out('lyapunov-gap', 3), String(firstAbove(pair(3.7, .3, 1e-4, 100).d, .1)));
  await click('lyapunov-gap', 'r = 3.2');
  assert.equal(await out('lyapunov-gap', 1), lyapunov(3.2).toFixed(3));
  assert.match(await out('lyapunov-gap', 2), /shrinks/);
  for (const r of ['3.5', '3.9', '4']) {
    await page.locator('#lyapunov-gap .fig-buttons button', {hasText: r}).click(); await pause(60);
    assert.equal(await out('lyapunov-gap', 1), lyapunov(Number(r)).toFixed(3), `λ at ${r}`);
  }
  assert.equal(await out('lyapunov-gap', 2), '3.32', 'one decimal digit every 3.32 passes at r = 4');
  assert.ok(await ink('#lyapunov-gap canvas') > 1500, 'the distances are drawn');

  // the running average
  await visit('#lyapunov-average');
  for (const r of ['3.7', '4', '3.5']) {
    await click('lyapunov-average', `r = ${r}`);
    assert.equal(await out('lyapunov-average', 3), lyapunov(Number(r)).toFixed(3));
    assert.equal(await out('lyapunov-average', 2), runningMean(Number(r), .3, 200).mean[199].toFixed(3));
  }
  await page.locator('#lyapunov-average .fig-buttons button', {hasText: '3.83'}).click(); await pause(60);
  assert.ok(Number(await out('lyapunov-average', 3)) < 0, 'λ < 0 in the window of period 3');
  await page.locator('#lyapunov-average .fig-buttons button', {hasText: '3.7'}).click(); await pause(60);
  const before = await picture('#lyapunov-average canvas');
  await page.locator('#lyapunov-average input[type=range]').fill('0.71'); await pause(80);
  assert.notEqual(await picture('#lyapunov-average canvas'), before, 'the start changes the bars');
  assert.equal(await out('lyapunov-average', 2), runningMean(3.7, .71, 200).mean[199].toFixed(3));

  // λ against r: the buttons in the text, the slider and a click on the picture
  await visit('#lyapunov-curve'); await pause(1500);
  assert.ok(await ink('#lyapunov-curve canvas') > 20000, 'the diagram and the curve are drawn');
  const loops = [['3.2', 'a loop of length 2'], ['3.5', 'a loop of length 4'], ['3.7', 'no loop of length ≤ 256 found'], ['3.74', 'a loop of length 5'], ['3.83', 'a loop of length 3'], ['4', 'no loop of length ≤ 256 found']];
  for (const [r, run] of loops) {
    await page.locator('#lyapunov button.set[data-for="lyapunov-curve"]', {hasText: new RegExp(`^${r.replace('.', '\\.')}$`)}).click(); await pause(60);
    assert.equal(await out('lyapunov-curve', 1), lyapunov(Number(r)).toFixed(3), `λ at ${r}`);
    assert.equal(await out('lyapunov-curve', 2), run, `the run at ${r}`);
    assert.equal(findCycle(Number(r))?.period ?? null, run.startsWith('a loop') ? Number(run.split(' ').pop()) : null);
  }
  assert.equal(await out('lyapunov-curve', 3), stepsPerDigit(lyapunov(4)).toFixed(2));
  await page.locator('#lyapunov-curve input[type=range]').fill('2.9'); await pause(60);
  assert.equal(await out('lyapunov-curve', 2), 'settles on one value');
  assert.match(await out('lyapunov-curve', 3), /none/);
  const box = await page.locator('#lyapunov-curve canvas').boundingBox();
  // the plot starts 46 px from the left and ends 12 px from the right; r = 3.6 lies at 2/3 of it
  await page.mouse.click(box.x + 46 + (box.width - 58) * (3.6 - 2.8) / 1.2, box.y + box.height * .7); await pause(80);
  assert.ok(Math.abs(Number(await page.locator('#lyapunov-curve input[type=range]').inputValue()) - 3.6) < .005, 'a click on the picture chooses r');

  // one bit per pass: the buttons in the text, the step buttons, and the digits from the engine
  await visit('#lyapunov-bits');
  let runs = [toBits(hInverse(.3), 52), toBits(hInverse(.3 + 1e-10), 52)];
  const after = n => { let r = runs; for (let k = 0; k < n; k++) r = r.map(tentBits); return r; };
  for (const n of [0, 20, 32, 40]) {
    await page.locator('#lyapunov button.set[data-for="lyapunov-bits"]', {hasText: new RegExp(`^${n}$`)}).click(); await pause(60);
    const [a, b] = after(n);
    assert.equal(await text('#lyapunov-bits .lyapunov-pass'), String(n));
    assert.equal(await out('lyapunov-bits', 1), String(commonBits(a, b)), `common digits after ${n} passes`);
    assert.equal(await out('lyapunov-bits', 2), String(knownBits(a)));
    assert.equal(await text('#lyapunov-bits [data-run="a"] .lyapunov-digits'), a.map(v => v === null ? '·' : v).join(''));
    assert.match(await text('#lyapunov-bits [data-run="b"] .lyapunov-x'), new RegExp((bitsToX(b) || 'not known').replace('.', '\\.')));
  }
  assert.equal(commonBits(...after(0)), 32, 'the text says 32 shared digits');
  await page.locator('#lyapunov-bits .fig-buttons button', {hasText: 'One pass'}).click(); await pause(60);
  assert.equal(await text('#lyapunov-bits .lyapunov-pass'), '41');
  await page.locator('#lyapunov-bits .fig-buttons button', {hasText: 'Run to pass 52'}).click(); await pause(100);
  assert.equal(await text('#lyapunov-bits .lyapunov-pass'), '52');
  assert.match(await text('#lyapunov-bits [data-run="a"] .lyapunov-x'), /not known/);
  await page.locator('#lyapunov-bits .fig-buttons button', {hasText: 'Start again'}).click(); await pause(60);
  assert.equal(await text('#lyapunov-bits .lyapunov-pass'), '0');
  assert.ok(await ink('#lyapunov-bits canvas') > 300, 'the tape is drawn');

  // a symbol in the text lights the figures
  const lit = await picture('#lyapunov-curve canvas');
  await page.locator('#lyapunov [data-hl="lambda"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#lyapunov-curve canvas'), lit, 'pointing at λ thickens the curve');

  // the derivation opens
  await page.locator('#lyapunov details.derive summary').click();
  assert.ok(await page.locator('#lyapunov details.derive').evaluate(d => d.open));
}
