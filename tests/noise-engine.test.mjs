// Unit tests of the shared tools of the topic "Noise and chance".
import test from 'node:test';
import assert from 'node:assert/strict';
import {seededRandom, gaussian, whiteNoise, powerSpectrum, colouredNoise, logBins, logSlope, spectrumSlope} from '../memory-lab/noise/engine.mjs';

test('the seeded generator repeats, and Gaussian numbers have mean 0 and variance 1', () => {
  assert.deepEqual(whiteNoise(8, 3), whiteNoise(8, 3));
  const r = seededRandom(9); let s = 0, s2 = 0; const n = 200000;
  for (let i = 0; i < n; i++) { const g = gaussian(r); s += g; s2 += g * g; }
  assert.ok(Math.abs(s / n) < 0.01); assert.ok(Math.abs(s2 / n - 1) < 0.01);
});

test('the power spectrum satisfies Parseval: the powers add up to the sum of squares', () => {
  const x = whiteNoise(1024, 4), p = powerSpectrum(x);
  let energy = 0; for (const v of x) energy += v * v;
  let total = p[0] + p[512]; for (let k = 1; k < 512; k++) total += 2 * p[k];
  assert.ok(Math.abs(total - energy) < 1e-8 * energy);
});

test('coloured noise has the spectral slope −β it was made with', () => {
  // Same seed, same phases: the shaping alone multiplies bin k by c · k^−β, exactly.
  const p0 = powerSpectrum(colouredNoise(1 << 14, 0, 7));
  for (const beta of [.5, 1, 2, 3]) {
    const p = powerSpectrum(colouredNoise(1 << 14, beta, 7));
    const s = spectrumSlope(p.map((v, k) => k ? v / p0[k] : 0));
    assert.ok(Math.abs(s + beta) < 1e-9, `β = ${beta}: shaping slope ${s}`);
    // and one sample, fitted without bias, is near −β
    assert.ok(Math.abs(spectrumSlope(p) + beta) < 0.08, `β = ${beta}: fitted slope ${spectrumSlope(p)}`);
  }
});

test('coloured noise has mean 0 and standard deviation 1, and keeps its phases when β changes', () => {
  const a = colouredNoise(256, 1, 5); let m = 0, v = 0; for (const t of a) { m += t; v += t * t; }
  assert.ok(Math.abs(m / 256) < 1e-12); assert.ok(Math.abs(v / 256 - 1) < 1e-12);
  const w = colouredNoise(256, 0, 5), z = whiteNoise(256, 5);
  let c = 0; for (let i = 0; i < 256; i++) c += w[i] * z[i];
  assert.ok(c / 256 > 0.99, 'β = 0 gives back the white noise of the same seed, centred and scaled');
});

test('spectrumSlope has no bias over many seeds; the binned fit is about 0.035 too high', () => {
  for (const beta of [0, 1, 2]) {
    let fair = 0, fair2 = 0, binned = 0; const R = 60;
    for (let seed = 1; seed <= R; seed++) {
      const p = powerSpectrum(colouredNoise(1 << 14, beta, seed)), {fs, ps} = logBins(p, 3), e = spectrumSlope(p) + beta;
      fair += e; fair2 += e * e; binned += logSlope(fs, ps) + beta;
    }
    const mean = fair / R, se = Math.sqrt((fair2 / R - mean * mean) / (R - 1));
    assert.ok(Math.abs(mean) < 3 * se, `β = ${beta}: mean error ${mean} with standard error ${se}`);
    assert.ok(binned / R > 0.02 && binned / R < 0.05, `β = ${beta}: binned bias ${binned / R}`);
  }
});
