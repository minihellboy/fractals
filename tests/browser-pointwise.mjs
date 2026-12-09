// Browser check of the result page "The Assouad spectrum at one point" (memory-lab/open/research/pointwise-spectrum/).
// The page has the form of a long article, but its steps have one or two live figures each, so it does not use the
// harness of the topics. Serve memory-lab first; LAB_URL defaults to http://127.0.0.1:8765.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {combCount, combSpectrum, lowerEnvelope, upperEnvelope} from '../memory-lab/open/research/pointwise-spectrum/engine.mjs';
import {KEYS} from '../memory-lab/open/research/pointwise-spectrum/app.mjs';

const base = process.env.LAB_URL || 'http://127.0.0.1:8765', url = `${base}/open/research/pointwise-spectrum/`;
const FIGURES = ['count-window', 'count-slope', 'rules-window', 'rules-grain', 'rules-region', 'build-families', 'chain-gallery', 'hidden-scales', 'typical-peel'];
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
  const ink = id => page.locator(`#${id} canvas`).first().evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i + 3] > 40 && (d[i] < 215 || d[i + 2] < 215)) n++; return n; });
  const preset = (id, label) => page.locator(`button.set[data-for="${id}"]`, {hasText: label}).first().click().then(() => pause(80));
  const slide = (id, n, value) => page.locator(`#${id} input[type=range]`).nth(n).fill(String(value)).then(() => pause(60));
  const press = (id, label) => page.locator(`#${id} .fig-buttons button`, {hasText: label}).first().click().then(() => pause(80));
  const whole = s => Number(s.replace(/,/g, ''));

  await page.goto(url);
  await page.waitForSelector('html[data-ready="true"]'); await page.evaluate(() => document.fonts.ready);
  assert.equal(await text('h1'), 'The Assouad spectrum at one point');
  assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(), 'The Assouad spectrum at one point');
  assert.equal(await page.locator('#progress-ticks li').count(), KEYS.length + 1);
  assert.deepEqual(await page.locator('section.chapter:not(.coda)').evaluateAll(list => list.map(s => s.id)), KEYS);
  assert.deepEqual(await page.locator('figure.live').evaluateAll(list => list.map(f => f.id)), FIGURES);

  // every live figure is built and drawn
  for (const id of FIGURES) {
    const fig = page.locator(`#${id}`);
    await fig.scrollIntoViewIfNeeded(); await pause(120);
    await page.waitForFunction(el => el.dataset.built === 'true' || el.dataset.built === 'error', await fig.elementHandle());
    assert.equal(await fig.getAttribute('data-built'), 'true', `the figure ${id} failed to build`);
    assert.ok(await ink(id) > 400, `the figure ${id} is blank`);
  }

  // step 1: the counts of the first figure are the counts of the engine; the slope agrees with the formula
  for (const [label, theta, u] of [['0.25', .25, 6], ['0.5', .5, 6], ['0.75', .75, 12]]) {
    await preset('count-window', label);
    const c = combCount({theta, u});
    assert.equal(whole(await out('count-window', 3)), c.N, `the count for θ = ${theta}`);
    assert.equal(whole(await out('count-window', 4)), c.cols);
  }
  await preset('count-window', '0.25');
  assert.equal(whole(await out('count-window', 3)), 644, 'the text says: five lines are apart');
  assert.deepEqual(combCount({theta: .25, u: 6}).lines, [3, 7]);
  assert.equal(combCount({theta: .5, u: 6}).lines, null, 'the text says: every cell is occupied');
  const before = await picture('count-window');
  await slide('count-window', 1, 9);
  assert.equal(whole(await out('count-window', 3)), combCount({theta: .25, u: 9}).N);
  assert.notEqual(await picture('count-window'), before, 'the cell size changes the picture');
  for (const theta of [.1, .25, .4, .6]) {
    await slide('count-slope', 0, theta);
    const s = Number(await out('count-slope', 1)), f = Number(await out('count-slope', 2));
    assert.equal(f.toFixed(2), combSpectrum(theta).toFixed(2));
    assert.ok(Math.abs(s - f) < .06, `the slope ${s} for θ = ${theta} is near ${f}`);
  }

  // step 2: the two rules in the pictures of the dust; the region and its reading
  let last = 0;
  for (let v = 1; v <= 8; v++) { await slide('rules-window', 0, v); const n = Number(await out('rules-window', 1)); assert.ok(n >= last, 'rule 1: a larger window holds at least as many cells'); last = n; }
  last = 101;
  for (let v = 2; v <= 5; v++) { await slide('rules-grain', 0, v); const share = parseFloat(await out('rules-grain', 2)); assert.ok(share <= last, 'rule 2: the occupied share does not go up'); last = share; }
  const reading = (t0, v, probe) => { const a = lowerEnvelope(2, t0, v, probe), b = upperEnvelope(2, t0, v, probe); return b - a < .005 ? `the value must be ${a.toFixed(2)}` : `between ${a.toFixed(2)} and ${b.toFixed(2)}`; };
  for (const button of await page.locator('button.set[data-for="rules-region"]').all()) {
    const o = JSON.parse(await button.getAttribute('data-set'));
    await button.click(); await pause(80);
    const state = {t0: .5, v: 1, probe: .6, ...o};
    assert.ok((await out('rules-region', 1)).includes(reading(state.t0, state.v, state.probe)), `the reading for ${JSON.stringify(o)}`);
  }
  await page.locator('button.set[data-for="rules-region"]').first().click(); await pause(80);
  const region = await picture('rules-region'), box = await page.locator('#rules-region canvas').boundingBox();
  await page.mouse.click(box.x + box.width * .3, box.y + box.height * .3); await pause(80);
  assert.notEqual(await picture('rules-region'), region, 'a click beside the point moves the reading line');
  assert.match(await out('rules-region', 1), /θ = 0\.[23]\d/);

  // step 3: more families come closer to the target, for each target
  for (const target of ['Wave', 'Comb', 'Line', 'Constant']) {
    await press('build-families', target);
    await slide('build-families', 0, 1); const one = Number(await out('build-families', 1));
    await slide('build-families', 0, 31); const many = Number(await out('build-families', 1));
    assert.ok(many <= one / 3 && many <= .25, `${target}: the distance falls from ${one} to ${many}`);
  }

  // step 4: the third rule separates the five functions
  for (const [name, fails] of [['Line', true], ['Fast drop', true], ['Wave', true], ['Comb', false], ['Constant', false]]) {
    await press('chain-gallery', name);
    const lines = await page.locator('#chain-gallery .verdicts p').allTextContents();
    assert.match(lines[0], /holds/, `${name} obeys rule 1`); assert.match(lines[1], /holds/, `${name} obeys rule 2`);
    assert.match(lines[2], fails ? /fails/ : /holds/, `${name} and the third rule`);
    assert.match(lines[3], fails ? /whole set: no/ : /does not exclude/);
  }
  await preset('chain-gallery', 'Line');
  assert.equal(await page.locator('#chain-gallery .fig-buttons button[aria-pressed="true"]').textContent(), 'Line');

  // step 5: the grid buttons and the slider change the picture
  const hidden = await picture('hidden-scales');
  await press('hidden-scales', 'Grid 4'); const four = await picture('hidden-scales'); assert.notEqual(four, hidden);
  await slide('hidden-scales', 0, .3); assert.notEqual(await picture('hidden-scales'), four);

  // step 6: the readings of the last figure
  for (const theta of [.15, .25, .4]) {
    await slide('typical-peel', 0, theta);
    assert.equal(await out('typical-peel', 1), combSpectrum(theta).toFixed(2));
    assert.equal(await out('typical-peel', 2), '1.00');
    assert.match(await out('typical-peel', 3), /r = 2−\d+/);
  }

  // the closing part: evidence, the list of all results with this page marked, and downloads that answer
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
  const downloads = await page.locator('#checked a[href^="lean/"]').count();
  assert.ok(downloads >= 12, `${downloads} downloads`);

  // the status marks: every theorem card is marked as a result of this project, and none as a published result
  assert.ok(await page.locator('.result-card').count() >= 6);
  assert.equal(await page.locator('.result-card:not(:has(.status-ours))').count(), 0, 'a theorem card without the mark Ours');
  assert.equal(await page.locator('.result-card .status-proved').count(), 0, 'a theorem card that claims a published result');

  // no width makes the page scroll sideways
  for (const width of [1440, 1100, 820, 390]) {
    await page.setViewportSize({width, height: 900}); await pause(250);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1), `the page is wider than a window of ${width} pixels`);
  }
  assert.deepEqual(errors, [], 'page errors');
  console.log(`browser-pointwise: ${KEYS.length} steps and ${FIGURES.length} figures passed, ${local} local links answer`);
} finally { await browser.close(); }
