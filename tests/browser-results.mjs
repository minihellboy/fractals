// The five short result pages and the forwarding pages of the retired notes.
// Serve memory-lab first; LAB_URL defaults to http://127.0.0.1:8765.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const PAGES = ['profiles', 'fixed-dimension', 'local-shadows', 'carpet-bounds', 'four-crossings'];
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox']});
const errors = [];
let links = 0;
try {
  const page = await browser.newPage({viewport: {width: 1300, height: 900}, reducedMotion: 'reduce'});
  page.on('pageerror', e => errors.push(e.message));
  page.on('console', m => { if (m.type() === 'error') errors.push(m.text()); });
  page.on('response', r => { if (r.status() >= 400 && r.url().startsWith(base)) errors.push(`${r.status()} ${r.url()}`); });
  for (const slug of PAGES) {
    const url = `${base}/open/research/${slug}/`;
    await page.goto(url);
    // every exhibit section has a figure, and every canvas gets drawn once it is in view
    const sections = await page.locator('section.exhibit').count();
    assert.ok(sections >= 3, `${slug}: ${sections} exhibit sections`);
    assert.equal(await page.locator('section.exhibit:not(:has(figure))').count(), 0, `${slug}: an exhibit without a figure`);
    for (const canvas of await page.locator('section.exhibit canvas').all()) {
      await canvas.scrollIntoViewIfNeeded(); await page.waitForTimeout(150);
      const inked = await canvas.evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4 * 97) if (d[i] < 200) n++; return n; });
      assert.ok(inked > 5, `${slug}: canvas ${await canvas.getAttribute('id')} is blank`);
    }
    // the coda: evidence, downloads, the list of all results with this page marked
    assert.ok(await page.locator('#checked table.evidence').count(), `${slug}: no evidence table`);
    assert.equal(await page.locator('#checked [aria-current="page"]').count(), 1, `${slug}: all-results list does not mark this page`);
    // every local link and download answers, and every anchor exists
    const hrefs = await page.locator('main a[href]').evaluateAll(as => as.map(a => a.href));
    for (const href of new Set(hrefs)) {
      const u = new URL(href);
      if (u.origin !== new URL(base).origin) continue;
      const r = await page.request.get(u.href);
      assert.equal(r.status(), 200, `${slug}: ${href}`);
      if (u.hash && u.pathname.endsWith('/')) assert.ok((await r.text()).includes(`id="${decodeURIComponent(u.hash.slice(1))}"`), `${slug}: ${href}`);
      links++;
    }
  }
  // old addresses forward to the new pages; without a known anchor they list them
  const forwards = [['deeper/#part-i', 'profiles'], ['deeper/#vii-3-four-pressure-intersections-and-the-exact-six-map-maximum', 'four-crossings'],
    ['contributions/#carpets', 'carpet-bounds'], ['structural/#binary', 'profiles'], ['deeper/#part-v', 'local-shadows'], ['deeper/#part-iv', 'fixed-dimension']];
  for (const [from, to] of forwards) {
    await page.goto(`${base}/open/research/${from}`); await page.waitForURL(`**/open/research/${to}/`);
  }
  for (const old of ['deeper', 'contributions', 'structural', 'overview']) {
    await page.goto(`${base}/open/research/${old}/`);
    assert.equal(await page.locator('main li a[href="/open/research/profiles/"]').count(), 1, `${old}: no list of new pages`);
    for (const href of await page.locator('main a[download]').evaluateAll(as => as.map(a => a.href))) assert.equal((await page.request.get(href)).status(), 200, `${old}: ${href}`);
  }
  assert.deepEqual(errors, []);
  console.log(`PASS: ${PAGES.length} result pages, ${links} local links, ${forwards.length} forwarded anchors, 4 retired notes`);
} finally { await browser.close(); }
