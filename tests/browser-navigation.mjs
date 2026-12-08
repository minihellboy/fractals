import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {chromium} from 'playwright';
import {carpet, carpetDimensions} from '../memory-lab/zoom/engine.mjs';
import {central, shadow, unionLength} from '../memory-lab/projections/engine.mjs';
const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const catalogue = JSON.parse(await readFile(new URL('../memory-lab/pages.json', import.meta.url)));
const routes = group => Object.entries(group).flatMap(([key, value]) => typeof value === 'object' ? routes(value) : [key]);
const urls = Object.values(catalogue).flatMap(routes);
const browser = await chromium.launch({executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome', args: ['--no-sandbox']});
const errors = [];
try {
  const page = await browser.newPage({colorScheme:'light', reducedMotion:'reduce'});
  page.on('pageerror', e => errors.push(e.message));
  for (const path of ['/', ...urls]) {
    await page.goto(base + path);
    assert.deepEqual(await page.locator('.topics a').evaluateAll(as => as.map(a => a.getAttribute('href'))), urls);
    assert.equal(await page.locator('.masthead [aria-current=page]').getAttribute('href'), path);
    await page.evaluate(() => document.fonts.ready);
    for (const width of [320,390,820,1280,1440]) {
      await page.setViewportSize({width,height:820});
      await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))));
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth+1), `${path} at ${width}px`);
    }
  }
  for (const width of [320,390,820,1280,1440]) {
    await page.setViewportSize({width,height:780});
    // one menu per group; opening one closes the others; every panel fits the screen
    const summaries = page.locator('.menu summary');
    assert.equal(await summaries.count(), Object.keys(catalogue).length);
    for (let i = 0; i < Object.keys(catalogue).length; i++) {
      await summaries.nth(i).focus();
      await page.keyboard.press('Enter');
      assert.equal(await page.locator('.menu[open]').count(), 1);
      const panel = page.locator('.menu[open] .topics');
      assert.ok(await panel.isVisible());
      assert.ok(await panel.evaluate(nav => nav.scrollWidth <= nav.clientWidth+1 && nav.getBoundingClientRect().right <= innerWidth && nav.getBoundingClientRect().left >= 0), `menu ${i} at ${width}px`);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth+1));
    }
    await page.keyboard.press('Escape');
    assert.equal(await page.locator('.menu[open]').count(), 0);
    assert.equal(await summaries.last().evaluate(el => el === document.activeElement), true);
  }
  await page.goto(base + '/experiments/carpet/');
  const dim = id => page.locator('#'+id).textContent();
  while (await page.locator('.cells [aria-pressed=true]').count()) await page.locator('.cells [aria-pressed=true]').first().click();
  assert.equal(await dim('box'),'—');
  const chosen = [[0,0],[1,0],[1,2],[2,4]];
  for (const [x,y] of chosen) await page.getByRole('button',{name:`Column ${x+1}, row ${y+1}`,exact:true}).click();
  const expected = carpetDimensions(carpet(3,5,chosen));
  for (const id of ['lower','hausdorff','box','assouad']) assert.equal(await dim(id),expected[id].toFixed(4));
  const figure = page.locator('canvas');
  const background = () => figure.evaluate(c => [...c.getContext('2d').getImageData(c.width-1,0,1,1).data]);
  const original = await background();
  await page.selectOption('.theme-choice select','dark');
  assert.notDeepEqual(await background(), original);
  assert.equal(await page.locator('.cells [aria-pressed=true]').count(), chosen.length);
  assert.equal(await dim('box'),expected.box.toFixed(4));
  await page.emulateMedia({media:'print'});
  await page.waitForFunction(() => getComputedStyle(document.body).backgroundColor === 'rgb(255, 255, 255)');
  await page.waitForTimeout(100);
  assert.deepEqual(await background(),original);
  await page.emulateMedia({media:'screen'});

  await page.goto(base + '/experiments/shadows/');
  assert.equal(await page.locator('html').getAttribute('data-theme'),'dark');
  const rightLength = await page.locator('.length').nth(1).textContent();
  await page.locator('#angle-1').fill('26');
  const projected = shadow(central(.25),central(.25),26*Math.PI/180,4);
  assert.equal(await page.locator('.length').first().textContent(),unionLength(projected.starts,projected.width).toFixed(5));
  assert.equal(await page.locator('.length').nth(1).textContent(),rightLength);
  await page.selectOption('.theme-choice select','system');
  await page.emulateMedia({colorScheme:'dark'});
  await page.waitForFunction(() => document.documentElement.dataset.theme === 'dark');
  await page.emulateMedia({colorScheme:'light'});
  await page.waitForFunction(() => document.documentElement.dataset.theme === 'light');
  await page.goto(base + '/');
  const paused = page.locator('[data-anim=fern]');
  await page.waitForSelector('[data-anim=fern][data-drawn=true]');
  const frame = await paused.evaluate(c => c.toDataURL());
  const light = await paused.screenshot();
  await page.selectOption('.theme-choice select','dark');
  const dark = await paused.screenshot();
  assert.notDeepEqual(light,dark);
  assert.equal(await paused.evaluate(c => c.toDataURL()),frame);
  assert.equal(await page.locator('#motion').getAttribute('aria-pressed'),'false');
  await page.locator('#idea-query').fill('shadow');
  assert.ok(await page.locator('.idea-results a[href="/experiments/shadows/"]').isVisible());
  assert.ok(await page.locator('.idea-results a[href^="/open/research/profiles/"]').first().isVisible());
  await page.locator('#idea-query').fill('nosuchmathematics');
  assert.match(await page.locator('.idea-results').textContent(),/No matches/);
  await page.locator('#idea-query').fill('');
  assert.ok(await page.locator('.idea-results').isHidden());
  const index = await (await page.request.get(base+'/overview/search-index.json')).json();
  const documents = new Map();
  for (const {url} of index) {
    const [path,id] = url.split('#');
    if (!documents.has(path)) {
      const response = await page.request.get(base+path);
      assert.equal(response.status(),200,path); documents.set(path,await response.text());
    }
    if (id) assert.ok(documents.get(path).includes(`id="${id}"`),url);
  }
  await page.close();
  const plain = await browser.newPage({javaScriptEnabled:false, colorScheme:'dark', viewport:{width:320,height:780}});
  await plain.goto(base + '/');
  await plain.getByText('Start with a question',{exact:true}).click();
  assert.ok(await plain.getByRole('link',{name:'Count boxes along a coast'}).isVisible());
  await plain.locator('.menu summary',{hasText:'Research'}).click();
  await plain.locator('.topics a[href="/open/research/profiles/"]').click();
  assert.equal(await plain.locator('main h1').textContent(),'Which shadow profiles exist');
  await plain.locator('.menu summary',{hasText:'Research'}).click();
  await plain.locator('.topics a[href="/notes/six-maps/"]').click();
  assert.equal(await plain.locator('main h1').textContent(),'Why six maps give ten transitions');
  assert.equal(await plain.locator('body').evaluate(el => getComputedStyle(el).backgroundColor),'rgb(21, 26, 33)');
  assert.deepEqual(errors,[]);
  console.log(`PASS: ${urls.length+1} page headers, ${index.length} search destinations, keyboard navigation, 5 widths, standalone mathematics, live and print themes, paused figures, and no-script routes`);
} finally { await browser.close(); }
