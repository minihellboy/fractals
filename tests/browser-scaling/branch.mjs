// Browser check of the chapter "One rule at every fork": every control and every value in the text drives its
// figure, and the readings agree with the engine.
import {diameterRatios, generation, areaFactor, murrayRadius, forkAngles, degrees} from '../../memory-lab/scaling/engine-branch.mjs';

const ETA = Math.PI ** 2 / 1024;                 // the units of the cost figure: b = 1, η = π²/1024
const best = Q => 2 * murrayRadius(Q, ETA, 1);
const f3 = v => v.toFixed(3);

export async function check({page, assert, text, pause, visit, picture}) {
  const read = (fig, i) => text(`#${fig} .fig-readout span:nth-child(${i}) output`);
  // painted pixels of a canvas (the figures clear to transparent and the page shows the paper behind them)
  const painted = sel => page.locator(sel).first().evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 3; i < d.length; i += 4) if (d[i] > 40) n++; return n; });
  const setBtn = (fig, json) => page.locator(`#branch button.set[data-for="${fig}"][data-set='${json}']`).click();

  // the program and its tree (reduced motion: the run jumps to the last call)
  await visit('#branch-code');
  assert.match(await text('#branch-code .branch-code'), /call 255 of 255/);
  assert.equal(await read('branch-code', 1), '0.794, 0.794');
  assert.equal(await read('branch-code', 2), '0.500 + 0.500 = 1.000');
  assert.equal(await read('branch-code', 3), `× ${generation(3, 2, .5, 7).area.toFixed(2)} the trunk`);
  assert.ok(await painted('#branch-code canvas') > 3000, 'the tree is drawn');
  await setBtn('branch-code', '{"delta":2,"run":true}'); await pause(80);
  assert.equal(await read('branch-code', 1), '0.707, 0.707');
  assert.equal(await read('branch-code', 3), '× 1.00 the trunk');
  assert.match(await text('#branch-code .branch-code'), /Δ = 2, p = 0\.50\s+call 255 of 255/);
  assert.equal(await page.locator('#branch-code .fig-buttons button[aria-pressed="true"]').textContent(), '2');
  await setBtn('branch-code', '{"delta":3}'); await pause(60);
  const before = await picture('#branch-code canvas');
  await setBtn('branch-code', '{"p":0.25}'); await pause(60);
  assert.equal(await read('branch-code', 1), diameterRatios(3, .25).map(f3).join(', '));
  assert.equal(await read('branch-code', 2), '0.250 + 0.750 = 1.000');
  assert.notEqual(await picture('#branch-code canvas'), before, 'an uneven split changes the tree');
  await page.locator('#branch-code .fig-buttons button', {hasText: 'Δ = 1.5'}).click(); await pause(60);
  assert.equal(await read('branch-code', 3), `× ${generation(1.5, 2, .25, 7).area.toFixed(2)} the trunk`);
  await page.locator('#branch-code input[type=range]').fill('0.6'); await pause(60);
  assert.equal(await read('branch-code', 1), diameterRatios(1.5, .6).map(f3).join(', '));
  await page.locator('#branch-code button.fig-step').click(); await pause(80);
  assert.match(await text('#branch-code .branch-code'), /call 255 of 255/);
  // pointing at Δ in a formula lights Δ in the program
  await page.locator('#branch .display-math [data-hl="delta"]').first().hover(); await pause(60);
  assert.ok(await page.locator('#branch-code .branch-code .k2.lit').count() > 0, 'Δ is lit in the program');
  await page.mouse.move(2, 2);

  // the three trees: the same skeleton, thicker branches for larger Δ
  const trees = [];
  for (const id of ['branch-t15', 'branch-t2', 'branch-t3']) { await visit(`#${id}`); await pause(200); trees.push(await painted(`#${id} canvas`)); }
  assert.ok(trees[0] > 2000, 'the trees are drawn');
  assert.ok(trees[0] < trees[1] && trees[1] < trees[2], `more ink for larger Δ: ${trees}`);

  // the two costs: the minimum moves with Q, and Q / d*³ stays the same
  await visit('#branch-cost');
  assert.equal(await read('branch-cost', 1), '1.000');
  assert.equal(await read('branch-cost', 2), '1.000');
  assert.equal(await read('branch-cost', 3), '0.500');
  for (const [json, Q] of [['{"Q":0.3}', .3], ['{"Q":3}', 3], ['{"Q":1}', 1]]) {
    await setBtn('branch-cost', json); await pause(80);
    assert.equal(await read('branch-cost', 1), f3(best(Q)), `d* for Q = ${Q}`);
    assert.equal(await read('branch-cost', 2), '1.000');
    assert.equal(await read('branch-cost', 3), '0.500', 'pumping is half of keeping');
  }
  await page.locator('#branch-cost input[type=range]').fill('2'); await pause(60);
  assert.equal(await read('branch-cost', 1), f3(best(2)));
  assert.equal(await read('branch-cost', 1), f3(Math.cbrt(2)));

  // generation by generation
  await visit('#branch-flow');
  const flow = async delta => {
    const g = generation(delta, 2, .5, 10), x = v => `× ${v < .1 ? v.toFixed(3) : v.toFixed(2)}`;
    assert.equal(await read('branch-flow', 1), areaFactor(delta, .5).toFixed(3), `σ for Δ = ${delta}`);
    assert.equal(await read('branch-flow', 2), x(g.area));
    assert.equal(await read('branch-flow', 3), x(g.speed));
  };
  await flow(3);
  assert.equal(await read('branch-flow', 3), '× 0.099', '2^(−10/3)');
  await setBtn('branch-flow', '{"delta":2}'); await pause(80); await flow(2);
  assert.equal(await read('branch-flow', 1), '1.000');
  await setBtn('branch-flow', '{"delta":1.5}'); await pause(80); await flow(1.5);
  await setBtn('branch-flow', '{"delta":3}'); await pause(80); await flow(3);
  await page.locator('#branch-flow input[type=range]').fill('4'); await pause(60); await flow(4);

  // the angles of the fork
  await visit('#branch-angle');
  const angles = async p => {
    const [x, y] = forkAngles(p).map(degrees);
    assert.equal(await read('branch-angle', 1), `${x.toFixed(1)}°`);
    assert.equal(await read('branch-angle', 2), `${y.toFixed(1)}°`);
    assert.equal(await read('branch-angle', 3), `${(x + y).toFixed(1)}°`);
  };
  await angles(.5);
  assert.equal(await read('branch-angle', 3), '74.9°', 'Murray’s angle for equal branches');
  for (const [json, p] of [['{"p":0.8}', .8], ['{"p":0.95}', .95], ['{"p":0.5}', .5]]) { await setBtn('branch-angle', json); await pause(60); await angles(p); }
  await page.locator('#branch-angle input[type=range]').fill('0.3'); await pause(60); await angles(.3);

  // the derivations open
  for (const d of await page.locator('#branch details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
