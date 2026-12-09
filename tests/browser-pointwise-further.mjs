// Browser check of the result page "The spectrum at one point: five further results"
// (memory-lab/open/research/pointwise-further/). Serve memory-lab first; LAB_URL defaults to http://127.0.0.1:8765.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {SETS, crossing, classicalRate, measuredRate, cuspGrowth, bernoulli, TARGETS, blocks, CARPET, carpetSpectrum} from '../memory-lab/open/research/pointwise-further/engine.mjs';
import {KEYS} from '../memory-lab/open/research/pointwise-further/app.mjs';

const base = process.env.LAB_URL || 'http://127.0.0.1:8765', url = `${base}/open/research/pointwise-further/`;
const TITLE = 'The spectrum at one point: five further results';
const FIGURES = ['learn-cross', 'learn-errors', 'slopes-cusp', 'levels-graph', 'prescribe-blocks', 'carpet-spectrum'];
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox']});
const errors = [];
try {
  const page = await browser.newPage({viewport: {width: 1440, height: 1000}, deviceScaleFactor: 1, reducedMotion: 'reduce'});
  page.on('pageerror', e => errors.push(e.message));
  page.on('console', m => { if (m.type() === 'error') errors.push(m.text()); });
  page.on('response', r => { if (r.status() >= 400 && r.url().startsWith(base)) errors.push(`${r.status()} ${r.url()}`); });
  const text = sel => page.locator(sel).first().textContent();
  const pause = ms => page.waitForTimeout(ms);
  const out = (id, n) => text(`#${id} .fig-readout span:nth-child(${n}) output`);
  const picture = id => page.locator(`#${id} canvas`).first().evaluate(c => c.toDataURL());
  const ink = id => page.locator(`#${id} canvas`).first().evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i + 3] > 40 && (d[i] < 235 || d[i + 1] < 235 || d[i + 2] < 235)) n++; return n; });
  const slide = (id, n, value) => page.locator(`#${id} input[type=range]`).nth(n).fill(String(value)).then(() => pause(60));
  const press = (id, label) => page.locator(`#${id} .fig-buttons button`, {hasText: label}).first().click().then(() => pause(80));

  await page.goto(url);
  await page.waitForSelector('html[data-ready="true"]'); await page.evaluate(() => document.fonts.ready);
  assert.equal(await text('h1'), TITLE);
  assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(), TITLE);
  assert.equal(await page.locator('#progress-ticks li').count(), KEYS.length + 1);
  assert.deepEqual(await page.locator('section.chapter:not(.coda)').evaluateAll(list => list.map(s => s.id)), KEYS);
  assert.deepEqual(await page.locator('figure.live').evaluateAll(list => list.map(f => f.id)), FIGURES);

  // every live figure is built and drawn
  for (const id of FIGURES) {
    const fig = page.locator(`#${id}`);
    await fig.scrollIntoViewIfNeeded(); await pause(150);
    await page.waitForFunction(el => el.dataset.built === 'true' || el.dataset.built === 'error', await fig.elementHandle());
    assert.equal(await fig.getAttribute('data-built'), 'true', `the figure ${id} failed to build`);
    assert.ok(await ink(id) > 400, `the figure ${id} is blank`);
  }

  // every button of the text sets its figure to what its sentence says; the read-outs are the numbers of the engine
  for (const button of await page.locator('button.set[data-for="learn-cross"]').all()) {
    const o = JSON.parse(await button.getAttribute('data-set'));
    await button.click(); await pause(80);
    const c = crossing(o.alpha, SETS[o.set].G);
    assert.equal(await out('learn-cross', 1), c.rate.toFixed(3)); assert.equal(await out('learn-cross', 2), c.theta.toFixed(3));
    assert.equal(await out('learn-cross', 4), classicalRate(2, o.alpha).toFixed(3));
  }
  assert.equal(await out('learn-cross', 1), '1.000', 'the text says: Λ = 1 for the lines at 1/n² and α = 1.5');
  assert.equal(await out('learn-cross', 4), '1.200', 'the text says: the plane would give 1.2');
  assert.equal(classicalRate(1, 1.5).toFixed(2), '0.75', 'the text says: one segment 0.75');
  assert.ok(Math.abs(crossing(.3, SETS.lines2.G).rate - classicalRate(2, .3)) < 1e-9, 'the text says: a rough function sees the plane');
  const cross = await picture('learn-cross');
  await slide('learn-cross', 0, .6); assert.notEqual(await picture('learn-cross'), cross, 'the smoothness changes the picture');
  await press('learn-cross', 'One segment'); assert.equal(await out('learn-cross', 1), classicalRate(1, .6).toFixed(3));

  for (const button of await page.locator('button.set[data-for="learn-errors"]').all()) {
    const o = JSON.parse(await button.getAttribute('data-set'));
    await button.click(); await pause(120);
    const slope = Number(await out('learn-errors', 1)), rate = Number(await out('learn-errors', 2));
    assert.equal(slope.toFixed(3), measuredRate(o.set, o.alpha).toFixed(3));
    assert.ok(Math.abs(slope - rate) < .04, `${JSON.stringify(o)}: the slope ${slope} of the exact errors is near Λ = ${rate}`);
  }

  // step 2: the window slope of the cusp is 1 + a, more than the dimension of the plane, and the estimate follows it
  for (const [label, a] of [['a = 1', 1], ['a = 2', 2], ['a = 3', 3]]) {
    await page.locator('button.set[data-for="slopes-cusp"]', {hasText: label}).first().click(); await pause(150);
    assert.equal(await out('slopes-cusp', 1), (2 ** (1 + a)).toFixed(2), `the text says: ${2 ** (1 + a)} times as many cells`);
    assert.equal(await out('slopes-cusp', 2), (1 + a).toFixed(2));
    assert.ok(Math.abs(Number(await out('slopes-cusp', 3)) - (1 + a)) < .02, 'the estimate from the distances');
    assert.ok(Math.abs(cuspGrowth(20, 2, a) - (1 + a)) < .01);
  }
  const cusp = await picture('slopes-cusp');
  await slide('slopes-cusp', 1, 4); assert.notEqual(await picture('slopes-cusp'), cusp, 'the window changes the picture');

  // step 3: the dimension at the largest value is θ
  for (const [label, theta] of [['near 0', .02], ['0.5', .5], ['near 1', .98]]) {
    await page.locator('button.set[data-for="levels-graph"]', {hasText: label}).first().click(); await pause(80);
    assert.equal(await out('levels-graph', 3), theta.toFixed(2));
  }
  const M = bernoulli(.8);
  assert.equal(await out('levels-graph', 1), M.mean.toFixed(3)); assert.equal(await out('levels-graph', 2), M.gmax.toFixed(3));
  const hill = await picture('levels-graph');
  await slide('levels-graph', 1, .6); assert.notEqual(await picture('levels-graph'), hill, 'the chance changes the picture');
  assert.equal(await page.locator('#levels-window svg').count(), 1, 'the drawing of the window of digits');

  // step 4: the blocks
  for (const button of await page.locator('button.set[data-for="prescribe-blocks"]').all()) {
    const o = JSON.parse(await button.getAttribute('data-set'));
    await button.click(); await pause(80);
    const list = blocks(TARGETS[o.target].psi, 1, o.n);
    assert.equal(await out('prescribe-blocks', 1), String(list[0].side ** 2)); assert.equal(await out('prescribe-blocks', 2), String(list.at(-1).side ** 2));
  }
  await page.locator('button.set[data-for="prescribe-blocks"]').first().click(); await pause(80);
  assert.equal(await out('prescribe-blocks', 1), '16', 'the text says: 16 points on the left');
  assert.equal(await out('prescribe-blocks', 2), '256', 'the text says: 256 points on the right');
  await page.locator('button.set[data-for="prescribe-blocks"]', {hasText: 'n = 2'}).click(); await pause(80);
  assert.equal((await out('prescribe-blocks', 3)).replace(/\s+/g, ' ').trim(), '2/2 and 3/2', 'the text says: only the values 2/2 and 3/2');

  // step 5: the three points of the text
  for (const [label, q, value] of [['by chance', .667, '1.42'], ['left column', 1, '1.63'], ['right column', 0, '1.00']]) {
    await page.locator('button.set[data-for="carpet-spectrum"]', {hasText: label}).first().click(); await pause(80);
    assert.equal(Number(await out('carpet-spectrum', 1)).toFixed(2), value, `the text says: ${value}`);
    assert.equal(await out('carpet-spectrum', 1), carpetSpectrum(CARPET, q * CARPET.top, .9).toFixed(3));
  }
  assert.equal(CARPET.box.toFixed(2), '1.37'); assert.equal(await out('carpet-spectrum', 3), CARPET.box.toFixed(3));

  // the closing part: evidence, the list of all results with this page marked, and links and downloads that answer
  assert.ok(await page.locator('#checked table.evidence').count(), 'no evidence table');
  assert.equal(await page.locator('#checked [aria-current="page"]').count(), 1);
  const links = await page.locator('main a[href]').evaluateAll(list => [...new Set(list.map(a => a.href))]);
  let local = 0;
  for (const href of links) {
    if (!href.startsWith(base)) continue;
    const response = await page.request.get(href.split('#')[0]);
    assert.equal(response.status(), 200, `${href} does not answer`); local++;
  }
  assert.ok(local >= 20, `${local} local links`);
  assert.equal(await page.locator('#checked .downloads a[href^="files/"]').count(), 6, 'the note and five scripts');
  assert.ok(await page.locator('#checked .downloads a[href^="../pointwise-spectrum/lean/"]').count() >= 8);

  // the status marks: every card is marked as a result of this project and none as a published result;
  // a card is marked Formal exactly when the closing table does not list its step as "by hand only"
  assert.ok(await page.locator('.result-card').count() >= 9);
  assert.equal(await page.locator('.result-card:not(:has(.status-ours))').count(), 0, 'a card without the mark Ours');
  assert.equal(await page.locator('.result-card .status-proved').count(), 0, 'a card that claims a published result');
  assert.equal(await page.locator('#levels .result-card .status-formal, #carpet .result-card .status-formal').count(), 0, 'steps 3 and 5 are by hand');
  assert.equal(await page.locator('#prescribe .result-card .status-formal').count(), 2, 'the theorem and the example of step 4 are in Lean');
  for (const mark of ['proved', 'preprint', 'ours', 'formal', 'open']) assert.ok(await page.locator(`.status-key .status-${mark}`).count(), `the key has no mark ${mark}`);

  // no width makes the page scroll sideways
  for (const width of [1440, 1100, 820, 390]) {
    await page.setViewportSize({width, height: 900}); await pause(250);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1), `the page is wider than a window of ${width} pixels`);
  }
  assert.deepEqual(errors, [], 'page errors');
  console.log(`browser-pointwise-further: ${KEYS.length} steps and ${FIGURES.length} figures passed, ${local} local links answer`);
} finally {
  await browser.close();
}
