// Browser checks for a topic laid out as one long article (memory-lab/article.mjs). Each chapter has its own checks
// in tests/browser-<topic>/<key>.mjs, which export check(tools). The harness opens the whole page, or with a key the
// development page of that chapter, waits until every live figure of a chapter is built, runs its check, and
// fails on any page error. On the whole page it also checks that no width makes the page scroll sideways.
import {chromium} from 'playwright';
import assert from 'node:assert/strict';

export async function runArticle({topic, title, menu, keys, only}) {
  const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
  const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', headless: true, args: ['--no-sandbox']});
  const page = await browser.newPage({viewport: {width: 1440, height: 1000}, deviceScaleFactor: 1, reducedMotion: 'reduce'});
  const errors = []; page.on('pageerror', e => errors.push(e.message)); page.on('console', m => { if (m.type() === 'error' && !(only && /Failed to load resource/.test(m.text()))) errors.push(m.text()); });  // the development page probes for an optional style sheet
  const text = sel => page.locator(sel).first().textContent();
  const number = async sel => Number((await text(sel)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?(e-?\d+)?/)?.[0]);
  const pause = ms => page.waitForTimeout(ms);
  const until = (sel, test) => page.waitForFunction(([s, t]) => new RegExp(t).test(document.querySelector(s)?.textContent || ''), [sel, test]);
  const visit = async sel => { await page.evaluate(s => document.querySelector(s).scrollIntoView({block: 'center'}), sel); await page.waitForTimeout(300); };
  // the number of painted pixels of a canvas that are not paper (cleared pixels are transparent and do not count)
  const ink = sel => page.locator(sel).first().evaluate(c => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i + 3] > 40 && (d[i] < 215 || d[i + 2] < 215)) n++; return n; });
  // a picture of a canvas, to see whether a control changed it
  const picture = sel => page.locator(sel).first().evaluate(c => c.toDataURL());
  // build every live figure of a chapter: bring each one to the screen and wait for it
  const buildAll = async key => {
    const n = await page.locator(`#${key} figure.live`).count();
    for (let i = 0; i < n; i++) {
      const fig = page.locator(`#${key} figure.live`).nth(i);
      await fig.scrollIntoViewIfNeeded(); await page.waitForTimeout(120);
      await page.waitForFunction(el => el.dataset.built === 'true' || el.dataset.built === 'error', await fig.elementHandle());
      assert.equal(await fig.getAttribute('data-built'), 'true', `figure ${i + 1} of ${key} (${await fig.getAttribute('data-fig')}) failed to build`);
    }
    return n;
  };
  const tools = {page, assert, text, number, pause, until, visit, ink, picture};
  try {
    await page.goto(base + (only ? `/${topic}/dev.html?x=${only}` : `/${topic}/`));
    await page.waitForSelector('html[data-ready="true"]'); await page.evaluate(() => document.fonts.ready);
    if (!only) {
      assert.equal(await text('h1'), title);
      assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(), menu);
      assert.equal(await page.locator('#progress-ticks li').count(), keys.length + 1);
    }
    for (const key of only ? [only] : keys) {
      const figures = await buildAll(key);
      assert.ok(figures >= 3, `${key} has ${figures} live figures; a chapter needs at least 3`);
      const {check} = await import(`./browser-${topic}/${key}.mjs`);
      await check(tools);
      assert.deepEqual(errors, [], `page errors in the chapter ${key}`);
    }
    for (const width of [1440, 1100, 820, 390]) {
      await page.setViewportSize({width, height: 900}); await pause(200);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= window.innerWidth + 1), `the page is wider than a window of ${width} pixels`);
    }
    console.log(only ? `browser-${topic}: the chapter ${only} passed` : `browser-${topic}: ${keys.length} chapters passed`);
  } finally { await browser.close(); }
}
