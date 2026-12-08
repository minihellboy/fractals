// Browser check of the chapter "Turning a circle": every value in the text and every control drives its figure,
// and the readings agree with the engine. The page runs with reduced motion, so animations jump to their end.
import {GOLDEN, SQRT2, rotationOrbit, circleGaps, gapLengths, lockedCycle, rotationNumber, coverage} from '../../memory-lab/chaos/engine-rotation.mjs';

export async function check({page, assert, text, number, pause, until, visit, ink, picture}) {
  const set = (fig, has) => page.locator(`#rotation button.set[data-for="${fig}"]`, {hasText: has}).first().click();
  const out = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  const f3 = v => v.toFixed(3), f4 = v => v.toFixed(4), f5 = v => v.toFixed(5);

  // 1. The phase counter: the three steps in the text choose the run that the program text traces.
  await visit('#rotation-loop');
  for (const [has, value, label, q] of [['1/3', 1 / 3, '1/3', 3], ['2/5', .4, '2/5', 5], ['√5', GOLDEN, null, 0]]) {
    await set('rotation-loop', has); await pause(80);
    const code = await text('#rotation-loop .rotation-code'), xs = rotationOrbit(value, 35);
    assert.match(code, new RegExp(`alpha = ${label ?? GOLDEN.toFixed(6)}`), `the program shows α for ${has}`);
    assert.ok(code.includes(`pass 34:  ${f3(xs[34])} = (${f3(xs[33])} + ${f3(value)}) % 1`), `the trace of pass 34 for ${has}: ${code}`);
    assert.equal(code.includes(`back at 0 after ${q} passes`), q > 0);
    assert.match(await page.locator('#rotation-loop .fig-buttons button[aria-pressed="true"]').textContent(), new RegExp(has.replace(/[/√]/g, m => `\\${m}`)));
  }
  await page.locator('#rotation-loop .fig-buttons button', {hasText: '1/3'}).click(); await pause(40);
  assert.match(await text('#rotation-loop .rotation-code'), /alpha = 1\/3/, 'a button of the figure chooses the run');
  const before = await picture('#rotation-loop canvas');
  await page.locator('#rotation-loop .fig-step', {hasText: 'Run again'}).click(); await pause(80);
  assert.ok(await ink('#rotation-loop canvas') > 3000, 'the three circles are drawn');
  assert.equal(typeof before, 'string');

  // 2. The three gaps: the readings agree with the engine for every n and step that the text and the controls set.
  await visit('#rotation-gaps');
  const gaps = async (alpha, n) => {
    const lengths = gapLengths(circleGaps(rotationOrbit(alpha, n)).gaps).map(l => l.length);
    assert.equal(await out('rotation-gaps', 1), String(lengths.length), `number of lengths, n = ${n}`);
    assert.equal(await out('rotation-gaps', 2), lengths.map(f4).join(', '), `the lengths, n = ${n}`);
    const sum = await out('rotation-gaps', 3);
    if (lengths.length === 3) assert.equal(sum, `${f4(lengths[0])} + ${f4(lengths[1])} = ${f4(lengths[0] + lengths[1])}`);
    if (lengths.length === 3) assert.ok(Math.abs(lengths[2] - lengths[0] - lengths[1]) < 1e-9, 'the longest is the sum of the other two');
    return lengths.length;
  };
  await set('rotation-gaps', '12'); await pause(40); assert.equal(await gaps(GOLDEN, 12), 3);
  await set('rotation-gaps', '13'); await pause(40); assert.equal(await gaps(GOLDEN, 13), 2);
  assert.equal(await out('rotation-gaps', 3), 'two lengths only');
  await set('rotation-gaps', '14'); await pause(40); assert.equal(await gaps(GOLDEN, 14), 3);
  for (const n of [2, 3, 5, 8, 13, 21, 34, 55]) assert.equal(gapLengths(circleGaps(rotationOrbit(GOLDEN, n)).gaps).length, 2, `the text: two lengths at n = ${n}`);
  await set('rotation-gaps', 'π − 3'); await pause(40); await gaps(Math.PI - 3, 30);
  assert.equal(await page.locator('#rotation-gaps .fig-buttons button[aria-pressed="true"]').textContent(), 'α = π − 3');
  await page.locator('#rotation-gaps .fig-buttons button', {hasText: '√2 − 1'}).click(); await pause(40); await gaps(SQRT2, 30);
  await page.locator('#rotation-gaps input[type=range]').fill('20'); await pause(40); await gaps(SQRT2, 20);
  // a click on the rows chooses n
  const box = await page.locator('#rotation-gaps canvas').boundingBox();
  await page.mouse.click(box.x + box.width * .7, box.y + box.height * .9); await pause(40);
  const n = Number(await text('#rotation-gaps .fig-slider output'));
  assert.ok(n > 40 && n <= 55, `a click low in the rows chooses a large n: ${n}`); await gaps(SQRT2, n);
  await page.locator('#rotation-gaps .play-button').click(); await pause(60);
  assert.equal(await text('#rotation-gaps .fig-slider output'), '55', 'play runs n to the end'); await gaps(SQRT2, 55);
  await page.locator('#rotation-gaps .fig-buttons button', {hasText: '√5'}).click(); await pause(40); await gaps(GOLDEN, 55);
  assert.ok(await ink('#rotation-gaps canvas') > 20000, 'the rows are drawn');

  // 3. The bend: the three settings in the text, then both sliders.
  await visit('#rotation-bend');
  const bend = async (omega, K) => {
    const cycle = lockedCycle(omega, K, {transient: 3000, qMax: 400});
    const rho = cycle ? cycle.p / cycle.q : rotationNumber(omega, K, {steps: 20000, transient: 2000});
    assert.equal(await out('rotation-bend', 1), cycle ? `${cycle.p}/${cycle.q} = ${f5(rho)}` : f5(rho), `ρ at Ω = ${omega}, K = ${K}`);
    assert.equal(await out('rotation-bend', 2), cycle ? `a loop of ${cycle.q} passes` : 'no loop within 400 passes');
    return {cycle, rho};
  };
  await set('rotation-bend', 'K = 0,'); await pause(60);
  assert.deepEqual((await bend(.36, 0)).cycle, {p: 9, q: 25}, 'the text: 9/25');
  await set('rotation-bend', 'K = 0.5'); await pause(60);
  const half = await bend(.36, .5); assert.equal(half.cycle, null); assert.ok(Math.abs(half.rho - .355) < .0006, 'the text: ρ ≈ 0.355');
  await set('rotation-bend', 'K = 1'); await pause(60);
  assert.deepEqual((await bend(.36, 1)).cycle, {p: 1, q: 3}, 'the text: a loop of 3');
  const [ks, ws] = await page.locator('#rotation-bend input[type=range]').all();
  await ks.fill('0.8'); await pause(40); await bend(.36, .8);
  await ws.fill('0.5'); await pause(40);
  assert.deepEqual((await bend(.5, .8)).cycle, {p: 1, q: 2});
  assert.ok(await ink('#rotation-bend canvas') > 3000, 'the cobweb and the circle are drawn');

  // 4. The staircase: the bends and windows in the text, the controls, and pointing at a column.
  await visit('#rotation-stair');
  const cover = () => out('rotation-stair', 3);
  const share = K => { const c = coverage(K, 16); c.advance(); return c.result().covered; };
  await page.waitForFunction(() => !/computing/.test(document.querySelector('#rotation-stair .fig-readout span:nth-child(3) output').textContent));
  assert.equal(await cover(), `${(100 * share(1)).toFixed(1)} % of 0 ≤ Ω ≤ 1`);
  assert.equal(await cover(), '65.0 % of 0 ≤ Ω ≤ 1', 'the text: 65.0 % at K = 1');
  await set('rotation-stair', 'K = 0'); await until('#rotation-stair .fig-readout span:nth-child(3) output', '^0\\.0 %');
  assert.equal(await out('rotation-stair', 2), '9/25 = 0.36000, a loop of 25 passes', 'K = 0: ρ = Ω');
  await set('rotation-stair', '0.5'); await until('#rotation-stair .fig-readout span:nth-child(3) output', '^19\\.2 %');
  await set('rotation-stair', '1'); await until('#rotation-stair .fig-readout span:nth-child(3) output', '^65\\.0 %');
  // point at the column Ω = 0.5 (the plot runs from 52 px to 14 px before the right edge)
  const sb = await page.locator('#rotation-stair canvas').boundingBox();
  await page.mouse.move(sb.x + 52 + (sb.width - 66) * .5, sb.y + sb.height / 2); await pause(80);
  const omega = Number(await out('rotation-stair', 1));
  assert.ok(Math.abs(omega - .5) < .002, `the pointer reads Ω = ${omega}`);
  assert.equal(await out('rotation-stair', 2), '1/2 = 0.50000, a loop of 2 passes');
  for (const [has, from, to] of [['between 1/3 and 1/2', .355, .475], ['between 1/3 and 2/5', .362, .4075], ['between 3/8 and 2/5', .3885, .4045]]) {
    const pic = await picture('#rotation-stair canvas');
    await set('rotation-stair', has); await pause(400);
    assert.equal(await page.locator('#rotation-stair .fig-buttons button[aria-pressed="true"]').textContent(), has);
    const w = Number(await out('rotation-stair', 1)); assert.ok(w >= from && w <= to, `the chosen Ω ${w} lies in the window ${has}`);
    assert.notEqual(await picture('#rotation-stair canvas'), pic, `the window ${has} is drawn`);
  }
  await page.locator('#rotation-stair .fig-buttons button', {hasText: '0 to 1'}).click(); await pause(200);
  await page.locator('#rotation-stair input[type=range]').fill('0.3'); await until('#rotation-stair .fig-readout span:nth-child(3) output', '%');
  assert.equal(await cover(), `${(100 * share(.3)).toFixed(1)} % of 0 ≤ Ω ≤ 1`, 'the slider sets K');
  await page.locator('#rotation-stair .play-button').click(); await until('#rotation-stair .fig-readout span:nth-child(3) output', '^65\\.0 %');
  assert.equal(await text('#rotation-stair .fig-slider output'), '1.00', 'play runs K to 1');
  assert.ok(await ink('#rotation-stair canvas') > 5000, 'the staircase is drawn');

  // 5. The tongues are drawn.
  await visit('#rotation-tongues'); await pause(300);
  assert.ok(await ink('#rotation-tongues canvas') > 20000, 'the tongues are drawn');

  // the derivation opens
  await page.locator('#rotation details.derive summary').click();
  assert.ok(await page.locator('#rotation details.derive').evaluate(d => d.open));
}
