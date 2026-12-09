// Unit tests of the chapter "The colours of noise": every number of the text, from fixed seeds or exact formulas.
import test from 'node:test';
import assert from 'node:assert/strict';
import {N, COLOURS, colourOf, signal, spectralSlope, spectrumOf, fittedSlope, octavePowers, octaveRatio, theoryRatio, expectedOctave,
  runningSum, sumGain, SUM_FMAX, spread, windowRatio, walkVariance, zoomSignal, ZOOM_FACTOR, hurst, shapedNoise} from '../memory-lab/noise/engine-colors.mjs';
import {whiteNoise, powerSpectrum, colouredNoise} from '../memory-lab/noise/engine.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const mean = a => a.reduce((s, v) => s + v, 0) / a.length;

test('the four colours and their exponents', () => {
  assert.deepEqual(COLOURS.map(([, b]) => b), [0, 1, 2, 3]);
  assert.equal(colourOf(1), 'pink'); assert.equal(colourOf(1.5), null);
  assert.deepEqual(signal(2, 4), colouredNoise(N, 2, 4));
});

test('the slope fit is exact on an exact power law, and has no bias on noise', () => {
  for (const beta of [0, .5, 1, 2, 3]) {
    const p = Float64Array.from({length: N / 2 + 1}, (_, k) => k ? 7 * k ** -beta : 0);
    near(spectralSlope(p), -beta, 1e-12, `power law β = ${beta}`);
  }
  // 200 seeds: the mean fitted slope is −β within 0.02, for every colour (the phases are the same, so the error is too)
  for (const [, beta] of COLOURS) {
    const s = Array.from({length: 200}, (_, i) => spectralSlope(powerSpectrum(signal(beta, i + 1))) + beta);
    near(mean(s), 0, .02, `bias for β = ${beta}`);
  }
});

test('the fitted spectral slopes of the figures for the seed 1', () => {
  for (const [name, beta] of COLOURS) {
    const s = spectrumOf(signal(beta, 1)).slope;
    near(s, -beta, .06, name);
    near(s, -beta - .038, .001, `${name}: the reading`);
  }
});

test('power per octave: the exact ratio 2^(1 − β), the expected sums, and the measured ratios for the seed 1', () => {
  assert.equal(theoryRatio(0), 2); assert.equal(theoryRatio(1), 1); assert.equal(theoryRatio(2), .5); assert.equal(theoryRatio(3), .25);
  // white noise: the expected octave power counts the bins, so it doubles exactly
  for (let K = 1; K <= 1024; K *= 2) assert.equal(expectedOctave(2 * K, 0) / expectedOctave(K, 0), 2);
  // pink: the numbers of the text, 0.977 (bins 16 and 8) and 0.999 (bins 512 and 256), and ln 2 in the limit
  near(expectedOctave(16, 1) / expectedOctave(8, 1), .977, .0005);
  near(expectedOctave(512, 1) / expectedOctave(256, 1), .999, .0005);
  near(expectedOctave(1 << 16, 1), Math.LN2, 1e-5);
  for (const beta of [2, 3]) near(expectedOctave(1 << 12, beta) / expectedOctave(1 << 11, beta), theoryRatio(beta), .002 * theoryRatio(beta));
  // the octaves of the sample: 11 octaves from bin 1 to bin 2047
  const oct = octavePowers(powerSpectrum(signal(1, 1)));
  assert.equal(oct.length, 11); assert.deepEqual([oct[0].lo, oct.at(-1).lo, oct.at(-1).hi], [1, 1024, 2048]);
  // measured ratio within a factor 2^0.15 of the theory for the seeds 1 to 3
  for (const seed of [1, 2, 3]) for (const [name, beta] of COLOURS) {
    const r = octaveRatio(octavePowers(powerSpectrum(signal(beta, seed))));
    near(Math.log2(r), 1 - beta, .15, `${name}, seed ${seed}`);
  }
  // the readings of seed 1
  const read = beta => octaveRatio(octavePowers(powerSpectrum(signal(beta, 1)))).toFixed(2);
  assert.deepEqual(COLOURS.map(([, b]) => read(b)), ['2.13', '1.06', '0.53', '0.26']);
});

test('the running sum: P_y = P_x / (4 sin²(πk/n)) exactly, and the slope drops by 1.997 for every seed', () => {
  for (const seed of [1, 2, 3, 17]) {
    const x = whiteNoise(N, seed), y = runningSum(x), px = powerSpectrum(x), py = powerSpectrum(y);
    near(y[N - 1], 0, 1e-9, 'the sum ends at 0');
    for (const k of [1, 2, 5, 100, 1000, 2047]) near(py[k], px[k] * sumGain(k, N), 1e-9 * py[k], `bin ${k}`);
    const d = fittedSlope(y, SUM_FMAX) - fittedSlope(x, SUM_FMAX);
    near(d, -1.997, .0005, `seed ${seed}`);
    assert.equal((-d).toFixed(2), '2.00');
  }
  // the same for pink noise: a running sum turns β = 1 into β ≈ 3
  const p = signal(1, 5);
  near(fittedSlope(runningSum(p), SUM_FMAX) - fittedSlope(p, SUM_FMAX), -1.997, .0005);
  // 2 sin(πf) is within 3 % of 2πf up to f = 1/8
  near(Math.sin(Math.PI / 8) / (Math.PI / 8), 1, .03);
  // the readings of the first view (seed 1)
  const x = whiteNoise(N, 1);
  near(fittedSlope(x, SUM_FMAX), 0, .1); near(fittedSlope(runningSum(x), SUM_FMAX), -2, .1);
});

test('the zoom trio: the spread of a quarter, and the factor 4^H', () => {
  near(hurst(2), .5, 0); near(4 ** hurst(2), 2, 1e-15); near(hurst(3), 1, 0);
  // a random walk: the expected sample variance of a quarter is 1/4 of the whole (exact formula and 400 seeds)
  near(walkVariance(N / 4) / walkVariance(N), .25, 1e-6);
  let vq = 0, vw = 0;
  for (let seed = 1; seed <= 400; seed++) { const y = zoomSignal('brown', seed); vq += spread(y, 0, N / 4) ** 2; vw += spread(y) ** 2; }
  near(vq / 400, walkVariance(N / 4), .08 * walkVariance(N / 4)); near(vw / 400, walkVariance(N), .08 * walkVariance(N));
  // white noise: the same spread; pink: a little less
  let w = 0, p = 0;
  for (let seed = 1; seed <= 200; seed++) { w += windowRatio(zoomSignal('white', seed)) ** 2; p += windowRatio(zoomSignal('pink', seed)) ** 2; }
  near(w / 200, 1, .02); assert.ok(p / 200 > .8 && p / 200 < .95, `pink ${p / 200}`);
  // the seed of the figures, 3: the stretched quarter has about the spread of the whole
  for (const kind of ['white', 'pink', 'brown']) {
    const r = ZOOM_FACTOR[kind] * windowRatio(zoomSignal(kind, 3));
    assert.ok(r > .85 && r < 1.15, `${kind}: ${r}`);
  }
  near(windowRatio(zoomSignal('brown', 3)), .5, .03, 'without the factor 2 the brown quarter is half as wide');
});

test('the noise for the loudspeaker: the same shaping, the low bins removed, peak 1', () => {
  const a = shapedNoise(1024, 1, 3, 1), b = colouredNoise(1024, 1, 3);
  let c = 0, sa = 0, sb = 0; for (let i = 0; i < 1024; i++) { c += a[i] * b[i]; sa += a[i] ** 2; sb += b[i] ** 2; }
  near(c / Math.sqrt(sa * sb), 1, 1e-12, 'lowBin 1 gives colouredNoise up to scale');
  const y = shapedNoise(1 << 12, 2, 1, 10), p = powerSpectrum(y);
  for (let k = 0; k < 10; k++) assert.ok(p[k] < 1e-20, `bin ${k} is empty`);
  near(Math.max(...y.map(Math.abs)), 1, 1e-12);
});
