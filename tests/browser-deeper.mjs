import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir, copyFile} from 'node:fs/promises';
const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox']});
const page = await browser.newPage({viewport: {width: 1300, height: 1000}, reducedMotion: 'reduce'}), errors = [];
page.on('pageerror', e => errors.push(e.message));
page.on('response', r => { if (r.status() >= 400 && r.url().startsWith(base)) errors.push(`${r.status()} ${r.url()}`); });
const url = base + '/open/research/deeper/print.html';
try {
  await page.goto(url); await page.waitForSelector('html[data-ready=true]');
  // figure 1: at most one point in between, at every tilt
  for (const tilt of [0, 150, 400, 650, 900, 1000]) {
    await page.locator('#block-tilt').fill(String(tilt));
    const text = await page.locator('#block-reading').textContent();
    assert.match(text, /· [01] in between/, text);
  }
  await page.locator('#block-aligned').click(); assert.match(await page.locator('#block-reading').textContent(), /^0 points spread/);
  await page.locator('#block-away').click(); assert.match(await page.locator('#block-tilt-value').textContent(), /90/); assert.match(await page.locator('#block-reading').textContent(), /· 0 in between \(violet\) · 0 placed/);
  await page.locator('#block-n').fill('3'); assert.match(await page.locator('#block-n-value').textContent(), /8 points/);
  // figure 2: four crossings, ten transitions
  assert.match(await page.locator('#cross-reading').textContent(), /^4 crossings at t = 0\.580, 1\.925, 2\.758, 3\.791 · 5 parts · 10 transitions/);
  await page.locator('[data-mode=touch]').click(); assert.match(await page.locator('#cross-reading').textContent(), /touch at t = 0 to order four/);
  for (const eps of [20, 55, 100]) {
    await page.locator('#cross-eps').fill(String(eps));
    assert.match(await page.locator('#cross-reading').textContent(), /^4 crossings/);
    assert.equal(await page.locator('[data-mode=unfold]').getAttribute('aria-pressed'), 'true');
  }
  await page.locator('[data-mode=certified]').click();
  // bounds
  for (const [n, lo, hi] of [[5, 6, 6], [6, 10, 10], [7, 12, 20], [8, 16, 26], [9, 18, 38], [40, 112, 1406]]) {
    await page.locator('#bound-n').fill(String(n));
    assert.equal(await page.locator('#bound-lower').textContent(), String(lo));
    assert.equal(await page.locator('#bound-upper').textContent(), String(hi));
  }
  await page.locator('#bound-n').fill('6');
  await mkdir('artifacts', {recursive: true});
  await page.locator('#block-lab').scrollIntoViewIfNeeded(); await page.screenshot({path: 'artifacts/deeper-block-desktop.png'});
  await page.locator('#cross-lab').scrollIntoViewIfNeeded(); await page.screenshot({path: 'artifacts/deeper-cross-desktop.png'});
  await page.evaluate(() => scrollTo(0, 0)); await page.screenshot({path: 'artifacts/deeper-top-desktop.png'});
  for (const width of [390, 768, 1300]) { await page.setViewportSize({width, height: 900}); assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth + 1), false, `overflow ${width}`); }
  await page.setViewportSize({width: 390, height: 844}); await page.locator('#results').scrollIntoViewIfNeeded(); await page.screenshot({path: 'artifacts/deeper-mobile.png'});
  await page.setViewportSize({width: 1300, height: 1000});
  await page.pdf({path: 'artifacts/deeper-note.pdf', format: 'A4', printBackground: true, margin: {top: '14mm', bottom: '14mm', left: '12mm', right: '12mm'}});
  const links = await page.locator('main a, .masthead a').evaluateAll(as => [...new Set(as.map(a => a.getAttribute('href')).filter(h => !h.startsWith('http')))]);
  for (const href of links) { const u = new URL(href, url), r = await page.request.get(u.href); assert.equal(r.status(), 200, href); if (u.hash) assert.ok((await r.text()).includes(`id="${u.hash.slice(1)}"`), href); }
  const cert = await (await page.request.get(new URL('ten-transition-certificate.json', url).href)).json();
  assert.deepEqual(cert.carpets.map(c => c.transitions), [10, 12]); assert.deepEqual(cert.carpets[0].sample_signs, [-1, 1, -1, 1, -1]);
  const cert16 = await (await page.request.get(new URL('sixteen-transition-certificate.json', url).href)).json();
  assert.deepEqual(cert16.carpets.map(c => c.transitions_at_least), [16, 18]); assert.equal(cert16.carpets[0].lowest_column_at_samples.join(''), '12c2c1c1');
  const chain = await (await page.request.get(new URL('chain-model.json', url).href)).json();
  assert.deepEqual(chain.map(r => r.parts), [5, 8, 11, 14, 17, 20, 23, 26]);
  assert.match(await (await page.request.get(new URL('envelope-search.txt', url).href)).text(), /No envelope with more than 3k \+ 2 parts was found\.\s*$/);
  // the additions of 3 December 2026: a box in the results, no Markdown left in the proofs
  assert.match(await page.locator('#december').textContent(), /every third shadow is strictly larger/);
  // Part V: the box of results, its anchors, the result file of the numerical test
  assert.match(await page.locator('#local').textContent(), /local profile[\s\S]*Theorem 12[\s\S]*Theorem 14[\s\S]*Theorem 16/);
  for (const href of await page.locator('#local a[href^="#"]').evaluateAll(list => list.map(a => a.getAttribute('href'))))
    assert.equal(await page.locator(href).count(), 1, href);
  assert.match(await (await page.request.get(new URL('arithmetic-shadows.txt', url).href)).text(), /largest value 1\.6309; log 6 \/ log 3 = 1\.6309/);
  assert.equal((await page.request.get(new URL('arithmetic_shadows.py', url).href)).status(), 200);
  const partSix = await page.locator('#part-vi').innerText();
  for (const result of ['Theorem 17', 'Theorem 18', 'Corollary 18a', 'Proposition 19', 'Proposition 20', 'Proposition 21', 'Corollary 21a'])
    assert.ok(partSix.includes(result), result);
  const partSeven = await page.locator('#part-vii').innerText();
  for (const result of ['Theorem 22', 'Corollary 22a', 'Theorem 23', 'Theorem 24', 'Corollary 24a', 'Proposition 25', 'Corollary 25a', 'Proposition 26', 'Corollary 26a'])
    assert.ok(partSeven.includes(result), result);
  const proofsText = await page.locator('#part-ii').innerText() + await page.locator('#part-iv').innerText() + await page.locator('#part-v').innerText();
  assert.ok(!/\*[A-Z][^*]*\*/.test(proofsText), 'italic marks are left in the proofs');
  assert.ok(!/`|\*\*|<<|^#+ /m.test(await page.locator('#part-v').innerText()), 'Markdown marks are left in Part V');
  // the proofs are readable without scripts
  const plain = await browser.newContext({javaScriptEnabled: false}); const p = await plain.newPage(); await p.goto(url);
  const text = await p.locator('main').textContent();
  for (const needle of ['Theorem 1 (classification)', 'Lemma B (blocks)', 'Lemma G (gluing)', 'at most one element', 'Lemma D.', 'Theorem 2.', 'Theorem 3 (certified carpets)', 'Theorem 4 (every number of maps)', 'Lemma M (from a model to carpets)', 'Lemma K (a chain with', 'A scan is not a proof', 'Proposition E (the model gives no more than', 'Theorem 9 (three shadows)', 'Theorem H', 'Lemma P', 'Theorem 10', 'IV.7 What is open for profiles', 'Proposition 11 (first properties)', 'Lemma Q (digit sets of real numbers)', 'Theorem 12 (dictionary)', 'Corollary 13 (four directions)', 'Lemma R (a product with several small sums)', 'Theorem 14 (finitely many special directions)', 'Proposition 15 (one transcendental cross-ratio)', 'Theorem 16 (three shadows, local form)', 'V.7 What is open after Part V'])
    assert.ok(text.includes(needle), needle);
  await plain.close(); assert.deepEqual(errors, []);
  if (process.argv.includes('--export-pdf')) {
    await copyFile('artifacts/deeper-note.pdf', 'research/2026-11-15-deeper/deeper-note.pdf');
    await copyFile('artifacts/deeper-note.pdf', 'memory-lab/open/research/deeper/deeper-note.pdf');
  }
  console.log('PASS: deeper note — figures, bounds, links, certificate, responsive layout, proofs without scripts, PDF export');
} finally { await browser.close(); }
