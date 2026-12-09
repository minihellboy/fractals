// Browser check of the chapter "Rare large jumps": every control and every value in the text once, and the readings
// against the engine. The samples come from fixed seeds, so the numbers repeat. The harness runs with reduced
// motion, so each animation jumps to its end state.
import {LAWS, runner, runWidthStudy, widthSlope, widthExponent, ALPHA, sizes, tailSlope, above, TAIL_N, flight} from '../../memory-lab/noise/engine-levy.mjs';

const SUP = {'⁻': '-', '⁰': 0, '¹': 1, '²': 2, '³': 3, '⁴': 4, '⁵': 5, '⁶': 6, '⁷': 7, '⁸': 8, '⁹': 9};
// a number as the figures print it: "−0.389", "79,684", "8.00 × 10⁶", "1.3 %"
const parse = s => {
  s = s.replace(/−/g, '-').replace(/,/g, '').trim();
  const m = s.match(/^(-?[\d.]+) × 10([⁻⁰¹²³⁴⁵⁶⁷⁸⁹]+)$/);
  if (m) return Number(m[1]) * 10 ** Number([...m[2]].map(c => SUP[c]).join(''));
  return Number(s.match(/-?\d+(\.\d+)?(e[-+]?\d+)?/)[0]);
};

export async function check({page, assert, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const rel = (x, y, tol, what) => near(x, y, tol * Math.abs(y), what);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const value = async (fig, i) => parse(await out(fig, i));
  const setButton = (fig, label) => page.locator(`#levy button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const data = (fig, key) => page.locator(`#${fig}`).getAttribute(`data-${key}`);
  const waitData = (fig, key, v) => page.waitForFunction(([f, k, v]) => document.getElementById(f).dataset[k] === v, [fig, key, String(v)], {timeout: 60000});

  // 1. the three running means: the end state, the values in the text, a new sample and a new run
  await visit('#levy-run');
  await waitData('levy-run', 'n', 1000000);
  const means = async (seed, n) => {
    for (const [i, law] of LAWS.entries()) {
      const r = runner(law, seed).step(Math.max(n, 1)), m = r.at(n).mean;
      rel(await value('levy-run', i), m, .006, `seed ${seed}, n = ${n}: the ${law} mean`);
    }
    assert.match(await page.locator('#levy-run .levy-n').textContent(), new RegExp(`n = ${n.toLocaleString('en')}$`));
  };
  await means(1, 1e6);
  for (const c of await page.locator('#levy-run canvas').all()) assert.ok(await c.evaluate(c => c.width) > 0);
  for (const law of LAWS) assert.ok(await ink(`#levy-run [data-panel=${law}] canvas`) > 3000, `the ${law} panel is drawn`);
  for (const [label, n] of [['n = 100', 100], ['10,000', 1e4], ['1,000,000', 1e6]]) {
    await setButton('levy-run', label); await pause(80);
    assert.equal(await data('levy-run', 'n'), String(n)); await means(1, n);
  }
  let before = await picture('#levy-run [data-panel=cauchy] canvas');
  await page.locator('#levy [data-hl="band"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#levy-run [data-panel=cauchy] canvas'), before, 'pointing at "band" lights the green band');
  await page.mouse.move(5, 5);
  await page.locator('#levy-run .fig-step', {hasText: 'New sample'}).click();
  await waitData('levy-run', 'seed', 2); await waitData('levy-run', 'n', 1000000); await means(2, 1e6);
  await setButton('levy-run', 'n = 100'); await pause(60); await means(2, 100);
  await page.locator('#levy-run .fig-step', {hasText: 'Run again'}).click();
  await waitData('levy-run', 'n', 1000000); await means(2, 1e6);

  // 2. the width of the mean: all three studies run to their end; the buttons in the text and in the figure
  await visit('#levy-width');
  await waitData('levy-width', 'studied', 1);
  const width = async (law, seed) => {
    const rows = runWidthStudy(law, seed);
    assert.equal(await page.locator('#levy-width .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), law);
    near(await value('levy-width', 0), widthSlope(rows), .0006, `seed ${seed}: measured slope of the ${law} law`);
    near(await value('levy-width', 1), widthExponent(ALPHA[law]), 1e-9, `the exact exponent of the ${law} law`);
    rel(await value('levy-width', 2), rows.at(-1).iqr, .006, `seed ${seed}: IQR of the ${law} law at n = 10,000`);
  };
  await width('cauchy', 1);
  // the slopes quoted in the text
  const quoted = {gauss: '-0.51', cauchy: '-0.01', levy: '1.00'};
  for (const [law, label] of [['gauss', 'Gaussian'], ['levy', 'Lévy'], ['cauchy', 'Cauchy']]) {
    await setButton('levy-width', label); await pause(60);
    await width(law, 1);
    assert.equal((await value('levy-width', 0)).toFixed(2), quoted[law]);
  }
  assert.ok(await ink('#levy-width canvas') > 3000, 'the widths are drawn');
  before = await picture('#levy-width canvas');
  await page.locator('#levy [data-hl="slope"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#levy-width canvas'), before, 'pointing at the exponent lights the green line');
  await page.mouse.move(5, 5);
  await page.locator('#levy-width .fig-buttons button[data-value="levy"]').click(); await pause(60);
  await width('levy', 1);
  await page.locator('#levy-width .fig-step', {hasText: 'New sample'}).click();
  await waitData('levy-width', 'studied', 2); await width('levy', 2);

  // the derivations open
  for (const d of await page.locator('#levy details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // 3. heavy tails: the fitted slopes and the counts above 3 (quoted in the text for seed 1)
  await visit('#levy-tail');
  const tails = async seed => {
    near(await value('levy-tail', 0), tailSlope(sizes('cauchy', TAIL_N, seed)), .0006, `seed ${seed}: Cauchy slope`);
    near(await value('levy-tail', 1), tailSlope(sizes('levy', TAIL_N, seed)), .0006, `seed ${seed}: Lévy slope`);
    const counts = ['gauss', 'cauchy'].map(l => Math.round(above(sizes(l, TAIL_N, seed), 3) * TAIL_N).toLocaleString('en')).join(' · ');
    assert.equal(await out('levy-tail', 2), counts);
  };
  await tails(1);
  assert.equal(await out('levy-tail', 2), '277 · 20,492');
  assert.ok(await ink('#levy-tail canvas') > 3000, 'the tails are drawn');
  before = await picture('#levy-tail canvas');
  await page.locator('#levy [data-hl="tail"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#levy-tail canvas'), before, 'pointing at the exponent lights the exact tails');
  await page.mouse.move(5, 5);
  await page.locator('#levy-tail .fig-step', {hasText: 'New sample'}).click(); await pause(150);
  assert.equal(await data('levy-tail', 'seed'), '2'); await tails(2);

  // 4. the Lévy flight: readings against the engine for the buttons in the text, both sliders and a new sample
  await visit('#levy-flight');
  const walk = async (alpha, steps, seed) => {
    const f = flight(steps, alpha, seed);
    assert.equal(await data('levy-flight', 'alpha'), String(alpha)); assert.equal(await data('levy-flight', 'steps'), String(steps));
    rel(await value('levy-flight', 0), f.longest, .002, `α = ${alpha}, N = ${steps}: longest step`);
    rel(await value('levy-flight', 1), f.total, .002, `α = ${alpha}, N = ${steps}: distance`);
    near(await value('levy-flight', 2), 100 * f.share, .051, `α = ${alpha}, N = ${steps}: share`);
  };
  await walk(1.5, 3000, 1);
  assert.ok(await ink('#levy-flight canvas') > 1500, 'the path is drawn');
  for (const [label, alpha, steps] of [['α = 2.5', 2.5, 3000], ['α = 1.5', 1.5, 3000], ['α = 0.7', .7, 3000], ['N = 300', .5, 300], ['N = 10,000', .5, 10000]]) {
    await setButton('levy-flight', label); await pause(80);
    await walk(alpha, steps, 1);
  }
  // at α = 0.5 one step is a large share of 10,000; at α = 2.5 a small one
  assert.ok(await value('levy-flight', 2) > 20);
  await page.locator('#levy-flight input[type=range]').nth(0).fill('2'); await pause(60);
  await walk(2, 10000, 1);
  assert.ok(await value('levy-flight', 2) < 5);
  await page.locator('#levy-flight input[type=range]').nth(1).fill('2'); await pause(80);
  await walk(2, 1000, 1);
  await page.locator('#levy-flight .fig-step', {hasText: 'New sample'}).click(); await pause(80);
  await walk(2, 1000, 2);
  before = await picture('#levy-flight canvas');
  await page.locator('#levy [data-hl="longest"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#levy-flight canvas'), before, 'pointing at "longest step" lights it');
  await page.mouse.move(5, 5);

  // 5. the zoom: three panels drawn, and a new sample changes them
  await visit('#levy-zoom');
  for (let i = 0; i < 3; i++) assert.ok(await ink(`#levy-zoom [data-panel="${i}"] canvas`) > 1500, `zoom panel ${i} is drawn`);
  before = await picture('#levy-zoom [data-panel="1"] canvas');
  await page.locator('#levy [data-hl="zoom"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#levy-zoom [data-panel="1"] canvas'), before, 'pointing at "purple frame" lights the frames');
  await page.mouse.move(5, 5); await pause(40);
  before = await picture('#levy-zoom [data-panel="0"] canvas');
  await page.locator('#levy-zoom .fig-step', {hasText: 'New sample'}).click(); await pause(150);
  assert.equal(await data('levy-zoom', 'seed'), '2');
  assert.notEqual(await picture('#levy-zoom [data-panel="0"] canvas'), before, 'a new sample draws a new path');
}
