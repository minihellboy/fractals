// Browser check of the chapter "The dust of zeros": every control and every value in the text once, and the readings
// against the engine. The walks come from fixed seeds, so the numbers repeat.
import {walk, zeros, expectedReturns, windowAt, countIn, boxCount, boxCurve, boxSlope, returnTimes, fractionAbove, u,
  longestShare, shares, shareSummary} from '../../memory-lab/noise/engine-zeros.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, label) => page.locator(`#zeros button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const L = 1 << 16, W1 = L / 8, W2 = W1 / 8;

  // the walk and its zoom windows
  await visit('#zeros-walk');
  const walkReadings = async (seed, p, q, what) => {
    const z = zeros(walk(L, seed)), w1 = windowAt(z, p * L, W1, 0, L), w2 = windowAt(z, w1.from + q * W1, W2, w1.from, w1.to);
    assert.equal(await page.locator('#zeros-walk').getAttribute('data-seed'), String(seed), `${what}: seed`);
    assert.equal(await num('zeros-walk', 0), z.length, `${what}: returns recorded`);
    assert.equal(await out('zeros-walk', 1), expectedReturns(L).toFixed(1));
    assert.equal(await out('zeros-walk', 2), `${countIn(z, w1.from, w1.to)} · ${countIn(z, w2.from, w2.to)}`, `${what}: zeros in the windows`);
    return z;
  };
  await walkReadings(4, .3, .5, 'first view');
  assert.equal(await out('zeros-walk', 1), '203.3');
  assert.ok(await ink('#zeros-walk canvas') > 6000, 'the three bands are drawn');
  for (const [label, seed, count] of [['seed 9', 9, 298], ['seed 7', 7, 8], ['seed 4', 4, 354]]) {
    await setButton('zeros-walk', label); await pause(120);
    const z = await walkReadings(seed, .3, .5, label);
    assert.equal(z.length, count);
  }
  await page.locator('#zeros-walk input[type=range]').nth(0).fill('0.8'); await pause(60);
  await walkReadings(4, .8, .5, 'window 1 moved');
  await page.locator('#zeros-walk input[type=range]').nth(1).fill('0.1'); await pause(60);
  await walkReadings(4, .8, .1, 'window 2 moved');
  await page.locator('#zeros-walk .fig-step', {hasText: 'New walk'}).click(); await pause(150);
  await walkReadings(5, .8, .1, 'new walk');
  let before = await picture('#zeros-walk canvas');
  await page.locator('#zeros [data-hl="zero"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#zeros-walk canvas'), before, 'pointing at "zeros" lights the ticks');
  await page.mouse.move(5, 5); await pause(40);
  before = await picture('#zeros-walk canvas');
  await page.locator('#zeros [data-hl="w"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#zeros-walk canvas'), before, 'pointing at "window 1" lights the frames');
  await page.mouse.move(5, 5);

  // box counting
  await visit('#zeros-boxes');
  await page.waitForFunction(() => document.querySelector('#zeros-boxes').dataset.mean === 'done', null, {timeout: 60000});
  const boxReadings = async (seed, k, what) => {
    const z = zeros(walk(L, seed));
    assert.equal(await num('zeros-boxes', 0), boxCount(z, 2 ** k), `${what}: N(δ)`);
    assert.equal(await out('zeros-boxes', 1), boxSlope(boxCurve(z, L)).toFixed(3).replace('-', '−'), `${what}: fitted slope`);
  };
  await boxReadings(4, 9, 'first view');
  assert.equal(await out('zeros-boxes', 1), '−0.506');
  assert.equal(await out('zeros-boxes', 2), '−0.507', 'the slope of the mean of 200 walks');
  assert.ok(await ink('#zeros-boxes canvas') > 4000, 'boxes and dots are drawn');
  const counts = [];
  for (const [label, k] of [['4,096', 12], ['512', 9], ['64', 6], ['8', 3]]) {
    await setButton('zeros-boxes', label); await pause(60);
    await boxReadings(4, k, `b = ${label}`);
    counts.push(await num('zeros-boxes', 0));
  }
  for (let i = 1; i < counts.length; i++) { const r = counts[i] / counts[i - 1]; assert.ok(r > 2.3 && r < 3.2, `the count roughly triples: ${r}`); }
  await page.locator('#zeros-boxes input[type=range]').fill('5'); await pause(60);
  await boxReadings(4, 5, 'slider at 32 steps');
  await page.locator('#zeros-boxes .fig-step', {hasText: 'New walk'}).click(); await pause(80);
  await boxReadings(5, 5, 'new walk');
  before = await picture('#zeros-boxes canvas');
  await page.locator('#zeros [data-hl="delta"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#zeros-boxes canvas'), before, 'pointing at δ lights the boxes');
  await page.mouse.move(5, 5);

  // the derivations open
  for (const d of await page.locator('#zeros details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // the first return time
  await visit('#zeros-tail');
  const tailReadings = async (n, seed) => {
    await page.waitForFunction(v => document.querySelector('#zeros-tail').dataset.done === v, `${n}:${seed}`, {timeout: 60000});
    const ts = returnTimes(n, seed, 16384);
    assert.equal(await num('zeros-tail', 0), n);
    assert.equal(await out('zeros-tail', 1), fractionAbove(ts, 100).toFixed(4), `n = ${n}, seed ${seed}: measured P(T > 100)`);
    assert.equal(await out('zeros-tail', 2), u(50).toFixed(4));
  };
  await tailReadings(10000, 1);
  assert.equal(await out('zeros-tail', 2), '0.0796');
  assert.ok(await ink('#zeros-tail canvas') > 3000, 'the tail is drawn');
  await setButton('zeros-tail', '1,000 walks'); await tailReadings(1000, 1);
  await setButton('zeros-tail', '100,000 walks'); await tailReadings(100000, 1);
  near(await num('zeros-tail', 1), u(50), .003, '100,000 walks are close to the exact value');
  await page.locator('#zeros-tail .fig-buttons button', {hasText: '10,000'}).click(); await tailReadings(10000, 1);
  await page.locator('#zeros-tail .fig-step', {hasText: 'New sample'}).click(); await tailReadings(10000, 2);
  before = await picture('#zeros-tail canvas');
  await page.locator('#zeros [data-hl="slope"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#zeros-tail canvas'), before, 'pointing at 1/√(πn) lights the green line');
  await page.mouse.move(5, 5);

  // three walks and their longest gaps
  for (const [seed, share, returns] of [[1, '57 %', 25], [2, '83 %', 17], [3, '31 %', 92]]) {
    await visit(`#zeros-gap-${seed}`);
    assert.equal(await out(`zeros-gap-${seed}`, 0), share);
    assert.equal(`${Math.round(100 * longestShare(4096, seed))} %`, share);
    assert.equal(await num(`zeros-gap-${seed}`, 1), returns);
    assert.equal(await num(`zeros-gap-${seed}`, 1), zeros(walk(4096, seed)).length);
    assert.ok(await ink(`#zeros-gap-${seed} canvas`) > 2000);
  }

  // the share over 1,000 walks
  await visit('#zeros-share');
  await page.waitForFunction(() => document.querySelector('#zeros-share').dataset.done === 'true', null, {timeout: 60000});
  const s = shareSummary(shares());
  assert.equal(await num('zeros-share', 0), 1000);
  assert.equal(await out('zeros-share', 1), s.mean.toFixed(3));
  assert.equal(await out('zeros-share', 2), `${Math.round(100 * s.aboveHalf)} %`);
  assert.match(await text('#zeros .row.flip:last-of-type'), /takes 62 % of the run\. In 63 % of the walks/);
  assert.ok(await ink('#zeros-share canvas') > 4000, 'the histogram is drawn');
  before = await picture('#zeros-share canvas');
  await page.locator('#zeros-share [data-hl="mean"]').hover(); await pause(60);
  assert.notEqual(await picture('#zeros-share canvas'), before, 'pointing at the mean share lights the green line');
  await page.mouse.move(5, 5);
}
