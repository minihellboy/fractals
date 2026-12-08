// Browser check of the chapter "Put a power law on trial": every control and every value in the text once, and the
// readings against the engine. The samples come from fixed seeds, so the numbers repeat.
import {logLogSlope, semilogSlope, paretoSample, mle, histogramFit, complementaryFit, logNormalTail, runStudy} from '../../memory-lab/scaling/engine-trial.mjs';

export async function check({page, assert, text, number, pause, visit, ink, picture}) {
  const near = (x, y, tol, what) => assert.ok(Math.abs(x - y) <= tol, `${what}: ${x} is not within ${tol} of ${y}`);
  const out = (fig, i) => page.locator(`#${fig} .fig-readout output`).nth(i).textContent();
  const num = async (fig, i) => Number((await out(fig, i)).replace(/−/g, '-').match(/-?\d+(\.\d+)?/)[0]);
  const setButton = (fig, label) => page.locator(`#trial button.set[data-for="${fig}"]`, {hasText: label}).first().click();

  // the three small panels: three curves on each kind of axes
  for (const id of ['trial-linear', 'trial-semilog', 'trial-loglog']) assert.ok(await ink(`#${id} canvas`) > 1500, `${id} is drawn`);
  // pointing at a curve's name in the text emphasises it in the panels
  await visit('#trial-loglog');
  let before = await picture('#trial-loglog canvas');
  await page.locator('#trial .prose [data-hl="exponential"]').hover(); await pause(60);
  assert.notEqual(await picture('#trial-loglog canvas'), before, 'pointing at "exponential" lights the curve');
  await page.mouse.move(5, 5); await pause(40);

  // the probe: the values in the text, the curve buttons, the slider and a drag
  await visit('#trial-probe');
  near(await num('trial-probe', 0), 3, 1e-9, 'first probe at x = 3');
  assert.equal(await out('trial-probe', 1), '−1.50');
  near(await num('trial-probe', 2), -.5, 1e-9, 'd ln y / dx = −1.5/3');
  const steps = [['power', '60', 60], ['power', '3', 3], ['exponential', '5', 5], ['exponential', '60', 60], ['broken', '10', 10], ['broken', '40', 40]];
  for (const [curve, label, x] of steps) {
    await page.locator(`#trial button.set[data-for="trial-probe"][data-set*='"${curve}"']`, {hasText: `= ${label}`}).click(); await pause(40);
    assert.equal(await page.locator('#trial-probe .fig-buttons button[aria-pressed="true"]').getAttribute('data-value'), curve);
    near(await num('trial-probe', 1), logLogSlope(curve, x), .005, `local slope of the ${curve} at x = ${x}`);
    near(await num('trial-probe', 2), semilogSlope(curve, x), .0005, `semilog slope of the ${curve} at x = ${x}`);
  }
  near(await num('trial-probe', 1), -2, 1e-9, 'the broken power law beyond the break');
  await page.locator('#trial-probe .fig-buttons button[data-value="exponential"]').click(); await pause(40);
  near(await num('trial-probe', 1), -2, 1e-9, 'the exponential at x = 40 has s = −40/20');
  await page.locator('#trial-probe input[type=range]').fill('2'); await pause(40);
  near(await num('trial-probe', 1), -5, 1e-9, 'the exponential at x = 100 has s = −5');
  await page.locator('#trial-probe .fig-buttons button[data-value="power"]').click(); await pause(40);
  before = await picture('#trial-probe canvas');
  const box = await page.locator('#trial-probe canvas').boundingBox();
  await page.mouse.click(box.x + box.width * .3, box.y + box.height * .3); await pause(60);
  assert.notEqual(await picture('#trial-probe canvas'), before, 'a click on the picture moves the probe');
  assert.ok(await num('trial-probe', 0) < 10, 'the probe moved to the left');
  assert.equal(await out('trial-probe', 1), '−1.50', 'the power law has the same slope everywhere');

  // one sample, three estimates
  await visit('#trial-fit');
  const estimates = async () => [await num('trial-fit', 0), await num('trial-fit', 1), await num('trial-fit', 2)];
  const expect = (n, alpha, seed, what) => {
    const xs = paretoSample(n, alpha, seed);
    return [histogramFit(xs).alpha, complementaryFit(xs).alpha, mle(xs).alpha, what];
  };
  const agree = async ([h, c, m, what]) => {
    const [H, C, M] = await estimates();
    near(H, h, .005, `${what}: histogram line`); near(C, c, .005, `${what}: line through P(x)`); near(M, m, .0005, `${what}: maximum likelihood`);
  };
  await agree(expect(1000, 2.5, 1, 'the first view'));
  assert.match(await text('#trial-fit .trial-code'), new RegExp(`# → ${mle(paretoSample(1000, 2.5, 1)).alpha.toFixed(3)}`));
  assert.ok(await ink('#trial-fit [data-panel=histogram] canvas') > 1500 && await ink('#trial-fit [data-panel=complementary] canvas') > 1500, 'both panels are drawn');
  for (const [label, n] of [['n = 100', 100], ['100,000', 100000], ['1,000', 1000]]) {
    await setButton('trial-fit', label); await pause(80);
    await agree(expect(n, 2.5, 1, `n = ${n}`));
  }
  // the histogram line is too low at n = 100,000; maximum likelihood is close
  const [h5, , m5] = expect(100000, 2.5, 1, '');
  assert.ok(h5 < 2.45 && Math.abs(m5 - 2.5) < .01);
  await page.locator('#trial-fit .fig-step', {hasText: 'New seed'}).click(); await pause(60);
  await agree(expect(1000, 2.5, 2, 'seed 2'));
  assert.match(await text('#trial-fit .trial-code'), /2\.5, 1000, 2, 1/);
  await page.locator('#trial-fit input[type=range]').nth(1).fill('3'); await pause(60);
  await agree(expect(1000, 3, 2, 'α = 3'));
  await page.locator('#trial-fit input[type=range]').nth(0).fill('6'); await pause(80);
  await agree(expect(10000, 3, 2, 'n = 10,000 from the slider'));
  before = await picture('#trial-fit [data-panel=histogram] canvas');
  await page.locator('#trial [data-hl="mle"]').first().hover(); await pause(60);
  assert.notEqual(await picture('#trial-fit [data-panel=histogram] canvas'), before, 'pointing at maximum likelihood lights the green line');
  await page.mouse.move(5, 5);

  // many seeds: the study runs to its end (at once under reduced motion), and its means are the readings
  await visit('#trial-converge');
  const studied = alpha => page.waitForFunction(a => document.querySelector('#trial-converge').dataset.studied === a, String(alpha), {timeout: 60000});
  const means = async alpha => {
    await studied(alpha);
    const last = runStudy(alpha).at(-1);
    near(await num('trial-converge', 0), last.histogram.mean, .005, `α = ${alpha}: histogram line at n = ${last.n}`);
    near(await num('trial-converge', 1), last.complementary.mean, .005, `α = ${alpha}: line through P(x)`);
    near(await num('trial-converge', 2), last.mle.mean, .0005, `α = ${alpha}: maximum likelihood`);
    assert.equal(await page.locator('#trial-converge').getAttribute('data-n'), '100000');
  };
  await means(2.5);
  assert.ok(await ink('#trial-converge canvas') > 4000, 'the lines and bands are drawn');
  await setButton('trial-converge', 'α = 2.0'); await means(2);
  await setButton('trial-converge', '3.0'); await means(3);
  await page.locator('#trial-converge .fig-buttons button', {hasText: '2.5'}).click(); await means(2.5);

  // the derivations open
  for (const d of await page.locator('#trial details.derive').all()) { await d.locator('summary').click(); assert.ok(await d.evaluate(e => e.open)); }

  // a straight line is not proof: r² above 0.99 for both samples
  await visit('#trial-impostor');
  const pair = async n => {
    const p = paretoSample(n, 2.5, 1), q = logNormalTail(n);
    for (const [i, xs] of [[0, p], [1, q]]) {
      const [a, r2] = (await out('trial-impostor', i)).split(',').map(Number);
      near(a, mle(xs).alpha, .005, `n = ${n}, sample ${i}: α̂`); near(r2, complementaryFit(xs).r2, 5e-5, `n = ${n}, sample ${i}: r²`);
      assert.ok(r2 > .99);
    }
  };
  await pair(1000);
  await setButton('trial-impostor', '100,000'); await pause(150); await pair(100000);
  await setButton('trial-impostor', '1,000'); await pause(80); await pair(1000);
  await page.locator('#trial-impostor .fig-buttons button', {hasText: '100,000'}).click(); await pause(150);
  assert.equal(await page.locator('#trial-impostor .fig-buttons button[aria-pressed="true"]').textContent(), '100,000');
  assert.ok(await ink('#trial-impostor canvas') > 3000, 'both samples are drawn');
}
