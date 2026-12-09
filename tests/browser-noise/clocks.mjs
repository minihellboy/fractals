// Browser check of the chapter "Pink noise from many clocks": every control and every value in the text once, and the
// readings against the engine. The measurements come from fixed seeds, so the numbers repeat.
import {coefficient, cornerFrequency, clockSpectrum, spacing, sumSpectrum, clockSum, middleBand, measuredSpectrum, bandSlope, theorySlope,
  bumpSum, bumpSpread, diceSignal, diceBand, ctz, MANY, DICE} from '../../memory-lab/noise/engine-clocks.mjs';

export async function check({page, assert, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').replace(/,/g, '').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, text) => page.locator(`#clocks button.set[data-for="${fig}"]`, {hasText: text}).first().click();
  const measuredState = (fig, value) => page.waitForFunction(([f, v]) => document.getElementById(f).dataset.measured === v, [fig, value], {timeout: 30000});

  // one clock: the readings are exact, the measurement finishes, and the slider and the new sample change the picture
  await visit('#clocks-one');
  const oneReadings = async tau => {
    near(await num('clocks-one', 0), coefficient(tau), 6e-5, `a for τ = ${tau}`);
    near(await num('clocks-one', 1), cornerFrequency(tau), cornerFrequency(tau) * 4e-3, `f_c for τ = ${tau}`);
    near(await num('clocks-one', 2), clockSpectrum(tau, cornerFrequency(tau)) / clockSpectrum(tau, 0), 6e-4, `S(f_c)/S(0) for τ = ${tau}`);
  };
  await measuredState('clocks-one', '32,1');
  await oneReadings(32);
  assert.equal(await out('clocks-one', 2), '0.500');
  assert.ok(await ink('#clocks-one canvas') > 6000, 'the trace and the spectrum are drawn');
  for (const tau of [4, 256, 32]) {
    await setButton('clocks-one', `= ${tau}`); await measuredState('clocks-one', `${tau},1`);
    await oneReadings(tau);
  }
  let before = await picture('#clocks-one canvas');
  await page.locator('#clocks-one input[type=range]').fill('7'); await measuredState('clocks-one', '128,1');
  await oneReadings(128);
  assert.notEqual(await picture('#clocks-one canvas'), before, 'the slider changes the figure');
  before = await picture('#clocks-one canvas');
  await page.locator('#clocks-one .fig-step', {hasText: 'New sample'}).click(); await measuredState('clocks-one', '128,2');
  assert.notEqual(await picture('#clocks-one canvas'), before, 'a new sample changes the trace');
  before = await picture('#clocks-one canvas');
  await page.locator('#clocks [data-hl="fc"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#clocks-one canvas'), before, 'pointing at f_c lights the corner');
  await page.mouse.move(5, 5);

  // many clocks: the fitted slope against the engine, for log and linear spacing
  await visit('#clocks-many');
  const manyReadings = async (K, mode, seed) => {
    await measuredState('clocks-many', `${K},${mode},${seed}`);
    const taus = spacing(K, mode), band = middleBand(taus);
    if (!band) { assert.match(await out('clocks-many', 0), /no band/); return; }
    const m = measuredSpectrum(clockSum(MANY.segment * MANY.count, taus, seed), MANY.segment);
    near(await num('clocks-many', 0), bandSlope(m, ...band), .006, `measured slope, K = ${K}, ${mode}`);
    near(await num('clocks-many', 1), theorySlope(f => sumSpectrum(taus, f), ...band), .006, `theory slope, K = ${K}, ${mode}`);
  };
  await manyReadings(10, 'log', 1);
  assert.equal(await out('clocks-many', 1), '−1.00');
  near(await num('clocks-many', 0), -1, .1, 'the measured slope for log spacing is near −1');
  await setButton('clocks-many', 'K = 1'); await manyReadings(1, 'log', 1);
  await setButton('clocks-many', 'Linear spacing'); await manyReadings(10, 'linear', 1);
  assert.equal(await out('clocks-many', 1), '−1.55');
  assert.match(await out('clocks-many', 2), /^2, 116, 229, …, 1,024$/);
  await setButton('clocks-many', 'K = 10'); await manyReadings(10, 'log', 1);
  await page.locator('#clocks-many input[type=range]').fill('6'); await manyReadings(6, 'log', 1);
  await page.locator('#clocks-many .fig-buttons button[data-value="linear"]').click(); await manyReadings(6, 'linear', 1);
  await page.locator('#clocks-many .fig-step', {hasText: 'New sample'}).click(); await manyReadings(6, 'linear', 2);
  assert.ok(await ink('#clocks-many canvas') > 6000, 'the spectra are drawn');

  // the bumps
  await visit('#clocks-bumps');
  const bumps = async mode => {
    const taus = spacing(10, mode), band = middleBand(spacing(10));
    near(await num('clocks-bumps', 0), bumpSum(taus, Math.sqrt(band[0] * band[1])), 6e-4, `sum at the middle, ${mode}`);
    near(await num('clocks-bumps', 1), bumpSpread(taus, band), .006, `spread, ${mode}`);
    assert.equal(await page.locator('#clocks-bumps').getAttribute('data-mode'), mode);
  };
  await bumps('log');
  before = await picture('#clocks-bumps canvas');
  await setButton('clocks-bumps', 'linear spacing'); await pause(40); await bumps('linear');
  assert.notEqual(await picture('#clocks-bumps canvas'), before, 'linear spacing changes the bumps');
  await setButton('clocks-bumps', 'log spacing'); await pause(40); await bumps('log');
  await page.locator('#clocks-bumps .fig-buttons button[data-value="linear"]').click(); await pause(40); await bumps('linear');

  // the derivation opens
  for (const d of await page.locator('#clocks details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // the dice: the program trace, the rerolled rows, and the fitted slope against the engine
  await visit('#clocks-dice');
  const dice = async (K, seed) => {
    await measuredState('clocks-dice', `${K},${seed}`);
    const band = diceBand(K);
    if (!band) assert.match(await out('clocks-dice', 2), /no band/);
    else {
      const m = measuredSpectrum(diceSignal(DICE.segment * DICE.count, K, seed), DICE.segment);
      near(await num('clocks-dice', 2), bandSlope(m, ...band), .006, `dice slope, K = ${K}, seed ${seed}`);
    }
    // under reduced motion the table shows the first 24 steps; step 24 = 11000₂ rerolls rows 0 and 4 (if K > 4)
    assert.equal(await out('clocks-dice', 0), '24 = 11000₂');
    assert.equal(await out('clocks-dice', 1), 1 + ctz(24) < K ? '0 and 4' : '0');
    const x = diceSignal(24, K, seed);
    assert.match(await page.locator('#clocks-dice .clocks-code').textContent(), new RegExp(`output ${x[23]}$`));
  };
  await dice(8, 1);
  assert.ok(await ink('#clocks-dice .clocks-table canvas') > 2000 && await ink('#clocks-dice .clocks-spec canvas') > 3000, 'the table and the spectrum are drawn');
  for (const K of [4, 12, 8]) { await setButton('clocks-dice', K === 4 ? 'K = 4' : String(K)); await dice(K, 1); }
  await page.locator('#clocks-dice input[type=range]').fill('10'); await dice(10, 1);
  await page.locator('#clocks-dice .fig-step', {hasText: 'New sample'}).click(); await dice(10, 2);
  before = await picture('#clocks-dice .clocks-table canvas');
  await page.locator('#clocks [data-hl="ctz"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#clocks-dice .clocks-table canvas'), before, 'pointing at ctz lights the rerolled cells');
  await page.mouse.move(5, 5);
  // the sound: a press starts it, the button becomes a stop, a second press stops it
  const listen = page.locator('#clocks-dice .clocks-listen');
  assert.equal(await listen.getAttribute('data-playing'), 'false');
  await listen.click(); await pause(100);
  assert.equal(await listen.getAttribute('data-playing'), 'true');
  assert.equal((await listen.textContent()).trim(), '■ Stop');
  await listen.click(); await pause(60);
  assert.equal(await listen.getAttribute('data-playing'), 'false');
  // it stops when the figure leaves the screen
  await listen.click(); await pause(60);
  await visit('#clocks-one'); await pause(200);
  assert.equal(await listen.getAttribute('data-playing'), 'false', 'the sound stops off the screen');

  // the small multiples: the slopes against the engine
  for (const K of [6, 9, 12]) {
    await visit(`#clocks-k${K}`);
    await page.waitForFunction(id => document.getElementById(id).dataset.slope, `clocks-k${K}`, {timeout: 30000});
    const m = measuredSpectrum(diceSignal(DICE.segment * DICE.count, K, 1), DICE.segment);
    near(Number(await page.locator(`#clocks-k${K}`).getAttribute('data-slope')), bandSlope(m, ...diceBand(K)), 6e-4, `small multiple K = ${K}`);
    assert.ok(await ink(`#clocks-k${K} canvas`) > 1500);
  }
}
