// Browser check of the chapter "The St. Petersburg game": every control and every value in the text once, and the
// readings against the engine. The games come from fixed seeds, so the numbers repeat.
import {games, median, cappedExpectation, logGrid, runStudy, seedList, meansAt, ratioAt, priceTable, N_MAX, PRICE, RATIO} from '../../memory-lab/noise/engine-petersburg.mjs';

export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const val = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, label) => page.locator(`#petersburg button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const waitData = (fig, key, value) => page.waitForFunction(([f, k, v]) => document.getElementById(f)?.dataset[k] === v, [fig, key, String(value)], {timeout: 60000});

  // games one by one: 200 games of seed 2, then a new sample
  await visit('#petersburg-games');
  await waitData('petersburg-games', 'shown', 200);
  const sample = async seed => {
    const {pays} = games(200, seed), mean = pays.reduce((a, b) => a + b, 0) / 200;
    assert.equal(await val('petersburg-games', 0), 200);
    assert.equal(await val('petersburg-games', 1), median(pays), `seed ${seed}: median`);
    assert.ok([2, 4].includes(await val('petersburg-games', 1)), 'the median is 2 or 4');
    near(await val('petersburg-games', 2), mean, .005, `seed ${seed}: mean`);
  };
  await sample(2);
  assert.ok(await ink('#petersburg-games canvas') > 3000, 'the bars are drawn');
  let before = await picture('#petersburg-games canvas');
  await page.locator('#petersburg-games .fig-step', {hasText: 'New sample'}).click();
  await waitData('petersburg-games', 'seed', 3); await waitData('petersburg-games', 'shown', 200);
  await sample(3);
  assert.notEqual(await picture('#petersburg-games canvas'), before, 'a new sample draws new bars');
  before = await picture('#petersburg-games canvas');
  await page.locator('#petersburg [data-hl="rec"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#petersburg-games canvas'), before, 'pointing at "purple bars" lights the records');
  await page.mouse.move(5, 5); await pause(40);

  // the terms of the expectation and the cap
  await visit('#petersburg-terms');
  const capped = async m => {
    assert.equal(await page.locator('#petersburg-terms').getAttribute('data-m'), String(m));
    assert.equal(await val('petersburg-terms', 0), 2 ** m, `m = ${m}: the largest payout`);
    assert.equal(await val('petersburg-terms', 1), cappedExpectation(m), `m = ${m}: the expectation`);
    assert.equal(await val('petersburg-terms', 1), m + 1);
  };
  await capped(10);
  for (const [label, m] of [['m = 3', 3], ['30', 30], ['10', 10]]) { await setButton('petersburg-terms', label); await pause(40); await capped(m); }
  assert.equal(await out('petersburg-terms', 0), '1,024');
  await setButton('petersburg-terms', '30'); await pause(40);
  assert.equal(await out('petersburg-terms', 0), '1,073,741,824', 'a bank of about a billion');
  assert.equal(await out('petersburg-terms', 1), '31', 'makes the game worth 31');
  await page.locator('#petersburg-terms input[type=range]').fill('20'); await pause(40); await capped(20);
  before = await picture('#petersburg-terms canvas');
  await page.locator('#petersburg [data-hl="E"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#petersburg-terms canvas'), before, 'pointing at the capped expectation lights the green sum');
  await page.mouse.move(5, 5);
  assert.ok(await ink('#petersburg-terms canvas') > 3000, 'the bars are drawn');

  // the running means: 6 runs, then 1 and 24 from the text, then a new sample
  const grid = logGrid(N_MAX, 48), last = grid.length - 1, all = runStudy(seedList(1, 24), grid);
  await visit('#petersburg-means');
  const means = async (runs, first, list) => {
    await waitData('petersburg-means', 'runs', runs); await waitData('petersburg-means', 'first', first); await waitData('petersburg-means', 'n', N_MAX);
    assert.equal(await val('petersburg-means', 0), N_MAX);
    assert.equal(await out('petersburg-means', 1), '20.00');
    near(await val('petersburg-means', 2), median(meansAt(list, last)), .005, `${runs} runs from seed ${first}: median`);
  };
  await means(6, 1, all.slice(0, 6));
  await setButton('petersburg-means', '1 run'); await means(1, 1, all.slice(0, 1));
  await setButton('petersburg-means', '24 runs'); await means(24, 1, all);
  assert.equal(await out('petersburg-means', 2), '22.84', 'the median quoted in the text');
  assert.ok(await ink('#petersburg-means canvas') > 5000, 'the runs are drawn');
  await page.locator('#petersburg-means .fig-buttons button', {hasText: '6 runs'}).click();
  await page.locator('#petersburg-means .fig-step', {hasText: 'New sample'}).click();
  await means(6, 101, runStudy(seedList(101, 6), grid));
  assert.equal(await page.locator('#petersburg-means .fig-buttons button[aria-pressed="true"]').textContent(), '6 runs');

  // Feller's ratio: 64 runs to 2^20, then a new sample
  const rgrid = logGrid(N_MAX, 24), rlast = rgrid.length - 1;
  await visit('#petersburg-ratio');
  const ratio = async first => {
    await waitData('petersburg-ratio', 'first', first); await waitData('petersburg-ratio', 'n', N_MAX);
    const [q10, q50, q90] = ratioAt(runStudy(seedList(first, RATIO.runs), rgrid), rgrid, rlast);
    near(await val('petersburg-ratio', 1), q50, .005, `seeds from ${first}: median ratio`);
    assert.equal(await out('petersburg-ratio', 2), `${q10.toFixed(2)} to ${q90.toFixed(2)}`);
  };
  await ratio(RATIO.first);
  assert.equal(await out('petersburg-ratio', 1), '1.17'); assert.equal(await out('petersburg-ratio', 2), '0.99 to 1.81');
  await page.locator('#petersburg-ratio .fig-step', {hasText: 'New sample'}).click();
  await ratio(RATIO.first + RATIO.runs);

  // the price table: 200 runs of 100,000 games
  const pgrid = logGrid(1e5, 12, PRICE.sizes);
  await visit('#petersburg-price');
  const table = async first => {
    await waitData('petersburg-price', 'first', first); await waitData('petersburg-price', 'done', 'true');
    const rows = priceTable(runStudy(seedList(first, PRICE.runs), pgrid), pgrid, PRICE.sizes);
    const cells = await page.locator('#petersburg-price tbody tr').evaluateAll(trs => trs.map(tr => [...tr.cells].map(c => c.textContent)));
    assert.equal(cells.length, PRICE.sizes.length);
    rows.forEach((r, i) => {
      assert.equal(Number(cells[i][0].replace(/,/g, '')), r.n);
      assert.equal(cells[i][1], r.fee.toFixed(2));
      assert.equal(cells[i][2], r.median.toFixed(2));
      assert.equal(cells[i][3], `${Math.round(r.ahead * 100)}%`);
    });
    return rows;
  };
  const rows = await table(PRICE.first);
  for (const r of rows) assert.ok(r.median - r.fee > 2.6 && r.median - r.fee < 3.4 && r.ahead > .5, 'about 3 above the fee, most runs ahead');
  assert.ok(await ink('#petersburg-price canvas') > 800, 'the plot is drawn');
  await page.locator('#petersburg-price .fig-step', {hasText: 'New sample'}).click();
  await table(PRICE.first + PRICE.runs);

  // the derivations open
  for (const d of await page.locator('#petersburg details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
