import {sampleGraph, graphBoxDimension, zeroTiltRoot} from '../engine.mjs';

export const GAP_PARAMETER = zeroTiltRoot('1111000') / 2;

// The special lower bound belongs to one algebraic parameter, not its rounded neighbors.
export function dimensionEvidence(a, exactGap = false) {
  if (!(a > 0 && a < 1)) throw new RangeError('Expected 0 < a < 1');
  const box = graphBoxDimension(a, 2);
  if (a <= .5) return {box, lower: 1, upper: 1, status: 'Exact value in Jiang’s preprint', note: 'A = 1. The critical boundary a = 1/2 is included.'};
  if (exactGap && Math.abs(a - GAP_PARAMETER) < 1e-14) return {box, lower: 8 / 7, upper: 2, status: 'Local formal example', note: 'A ≥ 8/7; A < 2. The decimal shown denotes the algebraic root, not a nearby rounded parameter.'};
  if (a === .7) return {box, lower: box, upper: 1 + Math.log2(1.4882), status: 'Local formal upper bound', note: 'D ≤ A ≤ 1 + log₂(1.4882) ≈ 1.573568424. Freshly rebuilt on 15 November; the explicit certificate uses native_decide.'};
  return {box, lower: box, upper: 2, status: 'Exact value open', note: 'D ≤ A < 2. The upper endpoint is excluded; its distance from A is not given by this band.'};
}

// A finite experiment on limiting Takagi tilts. All rows use the SAME vertical coordinates.
// Endpoint half-weights make the quadrature symmetric under x -> 1-x.
export function occupationFamily(a, bins = 128, rows = 41, depth = 13) {
  if (!(a > .5 && a < 1) || !Number.isInteger(bins) || bins < 2 || !Number.isInteger(rows) || rows < 2) throw new RangeError('Invalid occupation grid');
  const values = sampleGraph({wave: 'tent', a, b: 2, depth}), n = values.length;
  const reach = 1 / (2 * a - 1), min = -reach / 2, max = .5 / (1 - a) + reach / 2, dy = (max - min) / bins;
  const profiles = [];
  for (let row = 0; row < rows; row++) {
    const tilt = -reach + 2 * reach * row / (rows - 1), density = new Float64Array(bins);
    for (let k = 0; k <= n; k++) {
      const y = (k === n ? values[0] : values[k]) + tilt * (k / n - .5);
      const cell = Math.max(0, Math.min(bins - 1, Math.floor((y - min) / dy)));
      density[cell] += (k === 0 || k === n ? .5 : 1) / (n * dy);
    }
    const l2 = Math.sqrt(density.reduce((sum, v) => sum + v * v * dy, 0));
    profiles.push({tilt, density, l2, peak: Math.max(...density)});
  }
  return {min, max, dy, reach, profiles, bins, rows, samples: n + 1, peak: Math.max(...profiles.map(p => p.peak)), maxL2: Math.max(...profiles.map(p => p.l2))};
}

export const claimedSegmentBound = (theta, gamma = .5) => 1 + theta * (1 - gamma) / (1 - theta);
