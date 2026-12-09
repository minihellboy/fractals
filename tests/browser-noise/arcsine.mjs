// Browser check of the chapter "How unfair a fair game looks": every control and every value in the text once, and
// the readings against the engine. The games come from fixed seeds, so the numbers repeat.
import {game, createExperiment, leaderAtLeast, leaderAtLeastLimit} from '../../memory-lab/noise/engine-arcsine.mjs';

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const pct = v => `${(100 * v).toFixed(1)} %`;
  const setButton = (fig, set) => page.locator(`#arcsine button.set[data-for="${fig}"][data-set='${set}']`).click();

  // one game: the first view is the whole game of seed 1
  await visit('#arcsine-game');
  assert.ok(await ink('#arcsine-game canvas') > 3000, 'the game is drawn');
  const shows = async seed => {
    await page.waitForFunction(s => { const el = document.querySelector('#arcsine-game'); return el.dataset.seed === s && el.dataset.shown === '1000'; }, String(seed));
    const g = game(1000, seed);
    assert.equal(await out('arcsine-game', 0), pct(g.ahead / 1000), `seed ${seed}: blue ahead`);
    assert.equal(await out('arcsine-game', 1), pct(1 - g.ahead / 1000), `seed ${seed}: ochre ahead`);
    assert.equal(await out('arcsine-game', 2), String(g.lastTie), `seed ${seed}: last tie`);
  };
  await shows(1);
  assert.equal(await out('arcsine-game', 0), '91.8 %'); assert.equal(await out('arcsine-game', 2), '376');
  let before = await picture('#arcsine-game canvas');
  await page.locator('#arcsine [data-hl="tie"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#arcsine-game canvas'), before, 'pointing at "last tie" lights the purple line');
  await page.mouse.move(5, 5); await pause(40);
  before = await picture('#arcsine-game canvas');
  await page.locator('#arcsine-game .fig-step', {hasText: 'New game'}).click();
  await shows(2);
  assert.notEqual(await picture('#arcsine-game canvas'), before, 'a new game is drawn');

  // many games: the experiment runs to its end (at once under reduced motion), and the readings are the engine's
  await visit('#arcsine-many');
  const ran = async (mode, seed) => {
    await page.waitForFunction(([m, s]) => { const el = document.querySelector('#arcsine-many'); return el.dataset.mode === m && el.dataset.seed === s && el.dataset.games === '4000'; }, [mode, String(seed)], {timeout: 30000});
    const ex = createExperiment({mode, N: 200, seed}).play(4000);
    assert.equal(await out('arcsine-many', 0), '4,000');
    assert.equal(await out('arcsine-many', 1), pct(ex.ends / 4000), `${mode}, seed ${seed}: ends`);
    assert.equal(await out('arcsine-many', 2), pct(ex.middle / 4000), `${mode}, seed ${seed}: middle`);
    assert.equal(await page.locator('#arcsine-many .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), mode);
    return ex;
  };
  let ex = await ran('ahead', 1);
  assert.ok(ex.ends / ex.middle > 2.8, 'the ends hold about three times as many games as the middle');
  assert.ok(await ink('#arcsine-many canvas') > 4000, 'the bars and the curve are drawn');
  await setButton('arcsine-many', '{"mode":"coin"}');
  ex = await ran('coin', 1);
  assert.equal(await out('arcsine-many', 1), '0.0 %'); assert.ok(ex.middle / 4000 > .99);
  await setButton('arcsine-many', '{"mode":"tie"}'); await ran('tie', 1);
  await setButton('arcsine-many', '{"mode":"ahead"}'); await ran('ahead', 1);
  await page.locator('#arcsine-many .fig-buttons button[data-value="coin"]').click(); await ran('coin', 1);
  await page.locator('#arcsine-many .fig-buttons button[data-value="ahead"]').click(); await ran('ahead', 1);
  await page.locator('#arcsine-many .fig-step', {hasText: 'New sample'}).click(); await ran('ahead', 2);
  before = await picture('#arcsine-many canvas');
  await page.locator('#arcsine [data-hl="density"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#arcsine-many canvas'), before, 'pointing at f lights the green curve');
  await page.mouse.move(5, 5); await pause(40);

  // the exact law, three sizes
  for (const id of ['arcsine-exact-10', 'arcsine-exact-40', 'arcsine-exact-200']) { await visit(`#${id}`); assert.ok(await ink(`#${id} canvas`) > 1500, `${id} is drawn`); }
  before = await picture('#arcsine-exact-40 canvas');
  await page.locator('#arcsine [data-hl="law"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#arcsine-exact-40 canvas'), before, 'pointing at the law lights the stems');
  await page.mouse.move(5, 5);

  // the derivation opens
  for (const d of await page.locator('#arcsine details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // the tails: the values in the text, the slider and the lengths
  await visit('#arcsine-tails');
  const tails = async (a, n) => {
    assert.equal(await page.locator('#arcsine-tails').getAttribute('data-a'), a.toFixed(2));
    assert.equal(await page.locator('#arcsine-tails').getAttribute('data-n'), String(n));
    assert.equal(await out('arcsine-tails', 0), pct(leaderAtLeast(n, a)), `exact, a = ${a}, 2n = ${2 * n}`);
    assert.equal(await out('arcsine-tails', 1), pct(leaderAtLeastLimit(a)), `limit, a = ${a}`);
  };
  await tails(.9, 100);
  assert.equal(await out('arcsine-tails', 0), '42.4 %'); assert.equal(await out('arcsine-tails', 1), '41.0 %');
  assert.match(await text('#arcsine-tails .fig-readout'), /Exact, 2n = 200/);
  await setButton('arcsine-tails', '{"a":0.75,"n":100}'); await pause(40); await tails(.75, 100);
  assert.equal(await out('arcsine-tails', 1), '66.7 %');
  await setButton('arcsine-tails', '{"a":0.99,"n":10}'); await pause(40); await tails(.99, 10);
  await setButton('arcsine-tails', '{"a":0.99,"n":1000}'); await pause(40); await tails(.99, 1000);
  assert.match(await text('#arcsine-tails .fig-readout'), /Exact, 2n = 2,000/);
  await setButton('arcsine-tails', '{"a":0.9,"n":100}'); await pause(40); await tails(.9, 100);
  await page.locator('#arcsine-tails input[type=range]').fill('0.6'); await pause(40); await tails(.6, 100);
  await page.locator('#arcsine-tails .fig-buttons button', {hasText: '2n = 20'}).click(); await pause(40); await tails(.6, 10);
  before = await picture('#arcsine-tails canvas');
  await page.locator('#arcsine [data-hl="a"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#arcsine-tails canvas'), before, 'pointing at a lights the thresholds');
  await page.mouse.move(5, 5);
  assert.ok(await ink('#arcsine-tails canvas') > 1500);
}
