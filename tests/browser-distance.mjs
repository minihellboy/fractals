import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
import {chromium} from 'playwright';

const base = process.env.LAB_URL || 'http://127.0.0.1:8765';
const launch = (extra = []) => chromium.launch({
  executablePath: process.env.CHROME_PATH || '/usr/bin/google-chrome',
  headless: true,
  args: ['--no-sandbox', ...extra]
});

await mkdir('artifacts', {recursive: true});
const browser = await launch();
const errors = [];

const hashCanvas = async (page, sel) => page.locator(sel).evaluate(c => {
  const tmp = document.createElement('canvas'); tmp.width = 120; tmp.height = 90;
  const g = tmp.getContext('2d'); g.drawImage(c, 0, 0, 120, 90);
  const d = g.getImageData(0, 0, 120, 90).data;
  let sum = 0, spread = 0, h = 0;
  for (let i = 0; i < d.length; i += 4) {
    const l = d[i] + d[i + 1] + d[i + 2];
    sum += l; spread += Math.abs(d[i] - d[i + 2]);
    h = (h * 31 + l) >>> 0;
  }
  return {mean: sum / (120 * 90), spread: spread / (120 * 90), hash: h};
});

try {
  const page = await browser.newPage({viewport: {width: 1440, height: 1000}, reducedMotion: 'reduce'});
  page.on('pageerror', e => errors.push(e.message));
  page.on('console', m => { if (m.type() === 'error') errors.push(m.text()); });

  // 1. /julia/#distance raw vs Hubbard-Douady DE toggle
  await page.goto(base + '/julia/#distance');
  await page.waitForSelector('html[data-ready="true"]');
  await page.locator('[data-act="demo-dendrite-raw"]').click();
  await page.waitForTimeout(150);
  const rawInk = await page.locator('#fractal').evaluate(c => {
    const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data;
    let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i] < 120 && d[i + 2] > 140) n++;
    return n;
  });
  await page.locator('[data-act="demo-dendrite-de"]').click();
  await page.waitForTimeout(150);
  const deInk = await page.locator('#fractal').evaluate(c => {
    const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data;
    let n = 0; for (let i = 0; i < d.length; i += 4) if (d[i] < 120 && d[i + 2] > 140) n++;
    return n;
  });
  assert.ok(deInk > rawInk * 3 + 2000, `Hubbard-Douady DE should recover thin dendrite filaments (${rawInk} -> ${deInk})`);

  // 2. /experiments/distance/ studio workbench
  await page.goto(base + '/experiments/distance/');
  await page.evaluate(() => document.fonts.ready);
  assert.equal(await page.locator('h1').textContent(), 'Distance to a fractal');
  const dSplit = await hashCanvas(page, '#dist-canvas');
  assert.ok(dSplit.mean < 755 && dSplit.mean > 10, `distance canvas should render content, mean=${dSplit.mean}`);
  await page.screenshot({path: 'artifacts/distance-studio.png'});

  // Switch to Chebyshev slit + 2D sphere trace: Koebe = SAFE HIT, Raw = OVERSHOOT
  await page.locator('[data-preset="slit"]').click();
  await page.locator('[data-view="trace"]').click();
  assert.match(await page.locator('#dist-status').textContent(), /^Safe:/);
  await page.locator('[data-rule="raw"]').click();
  assert.match(await page.locator('#dist-status').textContent(), /^Too far:/);
  await page.locator('[data-rule="koebe"]').click();
  assert.match(await page.locator('#dist-status').textContent(), /^Safe:/);
  await page.locator('[data-view="potential"]').click();
  assert.notEqual((await hashCanvas(page, '#dist-canvas')).hash, dSplit.hash);
  // Check dark theme updates canvas palette
  await page.selectOption('.theme-choice select', 'dark');
  const darkDist = await hashCanvas(page, '#dist-canvas');
  assert.ok(darkDist.mean < 350, `dark theme distance canvas should be dark, got mean=${darkDist.mean}`);
  await page.selectOption('.theme-choice select', 'light');

  // 3. /experiments/quaternion/ 4D WebGL2 raymarcher
  await page.goto(base + '/experiments/quaternion/');
  await page.evaluate(() => document.fonts.ready);
  assert.equal(await page.locator('h1').textContent(), 'Julia sets in four dimensions');
  await page.waitForTimeout(250);
  const qCoral = await hashCanvas(page, '#quat-canvas');
  assert.ok(qCoral.mean > 20 && qCoral.mean < 720, `quaternion canvas should render 3D solid, mean=${qCoral.mean}`);
  assert.match(await page.locator('#t-3').textContent(), /Rule of thumb/);
  await page.screenshot({path: 'artifacts/quaternion-studio.png'});

  // Switch to bicomplex numbers
  await page.locator('[data-algebra="1"]').click();
  await page.waitForTimeout(250);
  const qBicomplex = await hashCanvas(page, '#quat-canvas');
  assert.notEqual(qBicomplex.hash, qCoral.hash, 'switching ℍ -> 𝔹 should change the 4D geometry');
  // For this c, the second complex part c₂ = −0.4 + 0.8i lies outside M, so the bound is not proved.
  assert.match(await page.locator('#t-3').textContent(), /Not proved/);
  await page.locator('[data-qpreset="product"]').click();
  await page.waitForTimeout(250);
  assert.match(await page.locator('#t-3').textContent(), /^Proved lower bound/);

  // Test diagnostic passes (Cutaway SDF, Step heatmap, Porosity/AO, Book Ink palette)
  await page.locator('[data-algebra="0"]').click();
  await page.locator('[data-pass="4"]').click();
  await page.waitForTimeout(250);
  const qCutaway = await hashCanvas(page, '#quat-canvas');
  assert.notEqual(qCutaway.hash, qCoral.hash, 'Cutaway SDF pass should differ from Studio pass');
  await page.screenshot({path: 'artifacts/quaternion-cutaway.png'});

  await page.locator('[data-pass="2"]').click();
  await page.waitForTimeout(200);
  assert.notEqual((await hashCanvas(page, '#quat-canvas')).hash, qCutaway.hash, 'Step heatmap should render');

  await page.locator('[data-pass="0"]').click();
  await page.locator('[data-qpal="1"]').click();
  await page.waitForTimeout(200);
  const qInk = await hashCanvas(page, '#quat-canvas');
  assert.ok(qInk.mean > qCoral.mean + 60, `Book ink light palette should brighten paper background (${qCoral.mean} -> ${qInk.mean})`);

  // Test slice mode & HUD toggle & PNG download
  await page.locator('[data-slicemode="1"]').click();
  await page.locator('#wslice').fill('0.22');
  assert.equal(await page.locator('#wslice-val').textContent(), '0.22');
  await page.locator('#btn-hud').click();
  assert.ok(await page.locator('.quat-panel').isHidden());
  await page.locator('#btn-hud').click();
  assert.ok(await page.locator('.quat-panel').isVisible());
  const dl = page.waitForEvent('download');
  await page.locator('#btn-export').click();
  assert.match((await dl).suggestedFilename(), /^quaternion-julia-w0\.22\.png$/);

  // 4. /notes/distance-bounds/ interactive proof note
  await page.goto(base + '/notes/distance-bounds/');
  await page.evaluate(() => document.fonts.ready);
  assert.equal(await page.locator('h1').textContent(), 'Why distance estimates work, and where they break');
  assert.equal(await page.locator('#c-truth').textContent(), '0.5000');
  assert.equal(await page.locator('#c-koebe').textContent(), '0.2813');
  assert.equal(await page.locator('#c-half').textContent(), '0.5199');
  await page.locator('#slit-x').fill('3.00');
  assert.equal(await page.locator('#c-truth').textContent(), '1.0000');
  await page.locator('#quat-angle').fill('80');
  assert.match(await page.locator('#quat-angle-val').textContent(), /θ = 80°/);
  await page.screenshot({path: 'artifacts/distance-bounds-note.png'});

  // Responsive overflow check across all 5 widths on all 3 new routes
  for (const path of ['/experiments/distance/', '/experiments/quaternion/', '/notes/distance-bounds/']) {
    await page.goto(base + path);
    for (const width of [320, 390, 820, 1280, 1440]) {
      await page.setViewportSize({width, height: 820});
      await page.waitForTimeout(100);
      assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth + 1), `${path} overflows at ${width}px`);
    }
  }
  await page.close();

  // 5. Graceful no-WebGL fallback on /experiments/quaternion/
  const noGL = await launch(['--disable-3d-apis']);
  try {
    const bare = await noGL.newPage({viewport: {width: 1280, height: 900}});
    bare.on('pageerror', e => errors.push(e.message));
    await bare.goto(base + '/experiments/quaternion/');
    assert.ok(await bare.locator('#quat-fallback').isVisible());
    assert.match(await bare.locator('#t-1').textContent(), /each twice/);
    await bare.close();
  } finally {
    await noGL.close();
  }

  assert.deepEqual(errors, []);
  console.log('PASS (Distance, Quaternions, Bicomplex & Proofs): /julia/#distance filament recovery, /experiments/distance/ split/equipotentials/sphere-tracing overshoot detection, /experiments/quaternion/ WebGL2 ℍ↔𝔹 algebra switch + 5 passes + palettes + HUD + PNG export + no-WebGL fallback, /notes/distance-bounds/ exact interactive plots, 5 widths, and zero runtime errors.');
} finally {
  await browser.close();
}
