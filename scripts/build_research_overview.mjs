// Export the static research overview and validate its local routes and responsive layout.
// Serve memory-lab first; LAB_URL defaults to http://127.0.0.1:8765.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir, readFile, copyFile, writeFile} from 'node:fs/promises';
import {createHash} from 'node:crypto';

const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const url = base + '/open/research/overview/print.html';
const audit = 'research/2026-11-15-overview';
const dest = 'memory-lab/open/research/overview';
await mkdir(audit, {recursive: true});
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome',
  headless: true, args: ['--no-sandbox']});
try {
  const page = await browser.newPage({viewport: {width: 1300, height: 1000}, javaScriptEnabled: false});
  const errors = [];
  page.on('pageerror', e => errors.push(e.message));
  page.on('response', r => {if (r.status() >= 400 && r.url().startsWith(base)) errors.push(`${r.status()} ${r.url()}`);});
  await page.goto(url);
  for (const width of [390, 768, 1300]) {
    await page.setViewportSize({width, height: 1000});
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth > innerWidth + 1), false,
      `horizontal overflow at ${width}px`);
  }
  await page.screenshot({path: `${audit}/overview-desktop.png`});
  await page.setViewportSize({width: 390, height: 844});
  await page.screenshot({path: `${audit}/overview-mobile.png`});
  await page.setViewportSize({width: 1300, height: 1000});
  await page.pdf({path: `${audit}/overview.pdf`, format: 'A4', printBackground: true,
    margin: {top: '14mm', bottom: '14mm', left: '12mm', right: '12mm'}});
  await copyFile(`${audit}/overview.pdf`, `${dest}/overview.pdf`);
  const links = await page.locator('a').evaluateAll(as => [...new Set(as.map(a => a.getAttribute('href')))]);
  const checked = [];
  for (const href of links) {
    const target = new URL(href, url);
    if (target.origin !== new URL(base).origin) continue;
    const response = await page.request.get(target.href);
    assert.equal(response.status(), 200, href);
    if (target.hash) assert.ok((await response.text()).includes(`id="${target.hash.slice(1)}"`), href);
    if (target.pathname.endsWith('.pdf')) assert.equal((await response.body()).subarray(0,4).toString(), '%PDF', href);
    checked.push(href);
  }
  assert.deepEqual(errors, []);
  const hashes = {};
  for (const name of ['print.html', 'page.css', 'overview.pdf']) {
    hashes[name] = createHash('sha256').update(await readFile(`${dest}/${name}`)).digest('hex');
  }
  const report = {date: new Date().toISOString().slice(0, 10), passed: true, script: 'scripts/build_research_overview.mjs',
    scope: 'Static page without JavaScript, local links and anchors, PDF downloads, three viewport widths and PDF export. Mathematical verification is recorded separately in the linked proof notes.',
    internal_links: checked, artifacts: hashes};
  await writeFile(`${audit}/verification.json`, JSON.stringify(report, null, 2) + '\n');
  await copyFile(`${audit}/verification.json`, `${dest}/verification.json`);
  console.log(`PASS: research overview — ${checked.length} local links, responsive layout, no-script reading, PDF export`);
} finally {await browser.close();}
