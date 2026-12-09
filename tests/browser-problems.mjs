// The page "The open problems, stated exactly": it is built from research/2026-12-03-problems/problems.md.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox']});
const page = await browser.newPage({viewport: {width: 1300, height: 1000}, reducedMotion: 'reduce'}), errors = [];
page.on('pageerror', e => errors.push(e.message));
page.on('response', r => { if (r.status() >= 400 && r.url().startsWith(base)) errors.push(`${r.status()} ${r.url()}`); });
try {
  await page.goto(base + '/open/research/problems/');
  assert.match(await page.locator('h1').textContent(), /The open problems,\s*stated exactly\./);
  // nine parts after the notation, thirty numbered problems, each with a statement in a box
  assert.deepEqual(await page.locator('main > section').evaluateAll(list => list.map(s => s.id)), ['notation', 'part-a', 'part-b', 'part-c', 'part-d', 'part-e', 'part-f', 'part-g', 'part-h', 'part-i']);
  const ids = await page.locator('h4.problem').evaluateAll(list => list.map(h => h.id));
  assert.deepEqual(ids, ['a1', 'a2', 'a3', 'a4', 'b1', 'b2', 'b3', 'b4', 'b5', 'b6', 'b7', 'c1', 'c2', 'c3', 'd1', 'd2', 'd3', 'd4', 'd5', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'i1', 'i2', 'i3', 'i4', 'i5']);
  for (const id of ids) assert.ok(await page.locator(`#${id} + .theorem, #${id} + p + .theorem, #${id} + p + p + .theorem`).count() >= 1, `problem ${id} has no statement in a box`);
  // no Markdown is left in the text
  const text = await page.locator('main').innerText();
  assert.ok(!/`|\*\*|\*has|^#+ /m.test(text), 'Markdown marks are left in the page');
  // the results of 3 December are in the list of known results on shadows
  assert.equal(await page.locator('#part-b .theorem ol > li').count(), 8);
  assert.match(await page.locator('#part-b .theorem ol > li').nth(3).textContent(), /for every third direction/);
  assert.match(await page.locator('#part-b .theorem ol > li').nth(5).textContent(), /local profile/);
  assert.match(await page.locator('#part-b .theorem ol > li').nth(7).textContent(), /arbitrary real cross-ratios/);
  // every link of the page leads to a page and an anchor that exist
  const links = await page.locator('main a[href], .masthead a[href]').evaluateAll(list => [...new Set(list.map(a => a.getAttribute('href')))]);
  assert.ok(links.length >= 14, `${links.length} links`);
  for (const href of links) {
    const target = new URL(href, page.url()), res = await page.request.get(target.href);
    assert.equal(res.status(), 200, href);
    if (target.hash) assert.ok((await res.text()).includes(`id="${target.hash.slice(1)}"`), `${href}: no such anchor`);
  }
  // the research guide leads here
  await page.goto(base + '/open/research/'); await page.locator('.route-list a[href="problems/"]').click(); await page.waitForURL(/\/open\/research\/problems\/$/);
  // the page is not wider than the window, on a desk and on a phone
  for (const width of [1300, 820, 390]) {
    await page.setViewportSize({width, height: 900});
    const over = await page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
    assert.ok(over <= 1, `the page is ${over} px wider than a window of ${width} px`);
  }
  assert.deepEqual(errors, []);
  console.log('PASS (Problem list): ten sections, thirty problems with statements, eight known results on shadows, every link and anchor, the way in from the research guide, no overflow at three widths');
} finally { await browser.close(); }
