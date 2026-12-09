// Browser check of the chapter "The colours of noise": every control and every value in the text once, and the
// readings against the engine. The signals come from fixed seeds, so the numbers repeat.
import {signal, spectralSlope, spectrumOf, octavePowers, octaveRatio, theoryRatio, runningSum, fittedSlope, SUM_FMAX} from '../../memory-lab/noise/engine-colors.mjs';
import {whiteNoise, powerSpectrum} from '../../memory-lab/noise/engine.mjs';

const f2 = v => (Math.abs(v) < .005 ? 0 : v).toFixed(2).replace('-', '−');

export async function check({page, assert, text, pause, visit, ink, picture}) {
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const setButton = (fig, label) => page.locator(`#colors button.set[data-for="${fig}"]`, {hasText: label}).first().click();
  const pressed = fig => page.locator(`#${fig} .fig-buttons button[aria-pressed="true"]`).getAttribute('data-value');

  // the program and its signal
  await visit('#colors-make');
  assert.equal(await out('colors-make', 0), '1.00');
  assert.equal(await out('colors-make', 1), f2(spectralSlope(powerSpectrum(signal(1, 1)))));
  assert.match(await text('#colors-make .colors-code'), /f−0\.50/);
  assert.match(await text('#colors-make .colors-code'), /# pink noise/);
  assert.ok(await ink('#colors-make canvas') > 3000, 'the signal is drawn');
  for (const [label, beta, name] of [['white', 0, 'white'], ['brown', 2, 'brown'], ['black', 3, 'black'], ['pink', 1, 'pink']]) {
    await setButton('colors-make', label); await pause(60);
    assert.equal(await out('colors-make', 0), beta.toFixed(2), `β after ${label}`);
    assert.equal(await out('colors-make', 1), f2(spectralSlope(powerSpectrum(signal(beta, 1)))), `slope after ${label}`);
    assert.equal(await pressed('colors-make'), String(beta));
    assert.match(await text('#colors-make .colors-code'), new RegExp(`# ${name} noise`));
  }
  await page.locator('#colors-make .fig-buttons button[data-value="2"]').click(); await pause(60);
  assert.equal(await out('colors-make', 0), '2.00');
  await page.locator('#colors-make input[type=range]').fill('1.5'); await pause(60);
  assert.equal(await out('colors-make', 0), '1.50');
  assert.equal(await out('colors-make', 1), f2(spectralSlope(powerSpectrum(signal(1.5, 1)))));
  assert.match(await text('#colors-make .colors-code'), /between two colours/);
  let before = await picture('#colors-make canvas');
  await page.locator('#colors-make .fig-step', {hasText: 'New sample'}).click(); await pause(60);
  assert.match(await text('#colors-make .colors-code'), /seed = 2/);
  assert.equal(await out('colors-make', 1), f2(spectralSlope(powerSpectrum(signal(1.5, 2)))));
  assert.notEqual(await picture('#colors-make canvas'), before, 'a new sample changes the signal');
  // sound: the button turns into a stop button and back
  const listen = page.locator('#colors-make .colors-listen');
  assert.equal(await listen.textContent(), '♪ Listen');
  await listen.click(); await pause(150);
  assert.equal(await listen.textContent(), '■ Stop'); assert.equal(await listen.getAttribute('aria-pressed'), 'true');
  await page.locator('#colors-make .fig-buttons button[data-value="0"]').click(); await pause(150);
  assert.equal(await listen.textContent(), '■ Stop', 'a colour button while playing plays the new colour');
  await listen.click(); await pause(100);
  assert.equal(await listen.textContent(), '♪ Listen'); assert.equal(await listen.getAttribute('aria-pressed'), 'false');
  // pointing at β lights it in the program
  await page.locator('#colors .row .text [data-hl="beta"]').first().hover(); await pause(60);
  assert.equal(await page.locator('#colors-make .colors-code .lit').count(), 1, 'β is lit in the program');
  await page.mouse.move(5, 5); await pause(40);

  // the spectrum
  await visit('#colors-spectrum');
  const spec = async (beta, seed, what) => {
    assert.equal(await out('colors-spectrum', 0), String(beta), `${what}: β`);
    assert.equal(await out('colors-spectrum', 1), f2(spectrumOf(signal(beta, seed)).slope), `${what}: slope`);
    assert.equal(await out('colors-spectrum', 2), String(seed), `${what}: seed`);
  };
  await spec(1, 1, 'first view');
  assert.ok(await ink('#colors-spectrum canvas') > 3000, 'the spectrum is drawn');
  for (const [label, beta] of [['white', 0], ['brown', 2], ['black', 3], ['pink', 1]]) {
    await setButton('colors-spectrum', label); await pause(60); await spec(beta, 1, label);
    assert.equal(await pressed('colors-spectrum'), String(beta));
  }
  await page.locator('#colors-spectrum .fig-buttons button[data-value="2"]').click(); await pause(60); await spec(2, 1, 'the brown button');
  await page.locator('#colors-spectrum .fig-step', {hasText: 'New sample'}).click(); await pause(60); await spec(2, 2, 'a new sample');
  before = await picture('#colors-spectrum canvas');
  await page.locator('#colors [data-hl="slope"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#colors-spectrum canvas'), before, 'pointing at the slope lights the green line');
  await page.mouse.move(5, 5); await pause(40);

  // power per octave
  await visit('#colors-octaves');
  const octs = async (beta, seed, what) => {
    assert.equal(await out('colors-octaves', 0), octaveRatio(octavePowers(powerSpectrum(signal(beta, seed)))).toFixed(2), `${what}: measured ratio`);
    assert.equal(await out('colors-octaves', 1), String(theoryRatio(beta)), `${what}: theory`);
  };
  await octs(1, 1, 'first view');
  assert.equal(await out('colors-octaves', 0), '1.06');
  for (const [label, beta, shown] of [['white', 0, '2.13'], ['brown', 2, '0.53'], ['pink', 1, '1.06']]) {
    await setButton('colors-octaves', label); await pause(60); await octs(beta, 1, label);
    assert.equal(await out('colors-octaves', 0), shown);
  }
  await page.locator('#colors-octaves .fig-buttons button[data-value="3"]').click(); await pause(60); await octs(3, 1, 'the black button');
  await page.locator('#colors-octaves .fig-step', {hasText: 'New sample'}).click(); await pause(60); await octs(3, 2, 'a new sample');
  assert.ok(await ink('#colors-octaves canvas') > 3000, 'the bars are drawn');

  // the running sum
  await visit('#colors-sum');
  const sums = async (seed, what) => {
    const x = whiteNoise(4096, seed), sx = fittedSlope(x, SUM_FMAX), sy = fittedSlope(runningSum(x), SUM_FMAX);
    assert.equal(await out('colors-sum', 0), f2(sx), `${what}: slope of x`);
    assert.equal(await out('colors-sum', 1), f2(sy), `${what}: slope of y`);
    assert.equal(await out('colors-sum', 2), '−2.00', `${what}: the difference`);
  };
  await sums(1, 'first view');
  assert.ok(await ink('#colors-sum [data-panel=time] canvas') > 3000 && await ink('#colors-sum [data-panel=spectrum] canvas') > 1500, 'both panels are drawn');
  await setButton('colors-sum', 'seed 2'); await pause(60); await sums(2, 'seed 2');
  await setButton('colors-sum', 'seed 3'); await pause(60); await sums(3, 'seed 3');
  await page.locator('#colors-sum .fig-step', {hasText: 'New sample'}).click(); await pause(60); await sums(4, 'a new sample');
  before = await picture('#colors-sum [data-panel=time] canvas');
  await page.locator('#colors-sum .fig-step', {hasText: 'Run the loop'}).click(); await pause(60);
  assert.equal(await picture('#colors-sum [data-panel=time] canvas'), before, 'under reduced motion the loop jumps to its end');

  // the zoom trio
  await visit('#colors-zoom-brown');
  for (const kind of ['white', 'pink', 'brown']) assert.ok(await ink(`#colors-zoom-${kind} canvas`) > 2000, `${kind} zoom is drawn`);
  before = await picture('#colors-zoom-brown canvas');
  await page.locator('#colors [data-hl="window"]').hover(); await pause(60);
  assert.notEqual(await picture('#colors-zoom-brown canvas'), before, 'pointing at the quarter lights it');
  await page.mouse.move(5, 5);

  // the derivations open
  for (const d of await page.locator('#colors details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }
}
