// An upper bound for the Assouad dimension of the graph of the Takagi function
//   T(x) = Σ aʲ · dist(2ʲ x, ℤ),   1/2 < a < 1,
// from the formula of the chapter "Open problems":
//   dim_A = 1 + inf over n of log₂(S_n) / n,
// where S_n is the largest number of columns of level n that one line meets in a zoomed column.
// A zoomed column of this function is the graph of T(u) + t·u on [0, 1], with a tilt t between
// −τ and τ, τ = 1 / (2a − 1). The script bounds S_n from above over every tilt in that interval.
//
//   node scripts/takagi_bound.mjs [a] [n] [extra]
//
// How the bound is made safe:
//   - The tilts are cut into cells [t, t + δ]. On a cell, T(u) + t'·u ≤ T(u) + t·u + δ.
//   - T is sampled at the points k / 2^(n + extra), where the sum is finite and exact. Between two
//     samples, T lies above the straight line through them, and at most a^(n + extra) · max T above.
//   - Each column gets the interval [lowest sample, highest sample + both margins]. The largest
//     number of these intervals with a common point bounds the count for every tilt of the cell.
//   - T(1 − u) = T(u), so a tilt and its negative give the same counts. Only t ≥ 0 is examined.
// The arithmetic is in floating point. The margins are many orders larger than its rounding error,
// but the result is a computation, not a proof checked by a second party.
import {sampleGraph, stabbing} from '../memory-lab/open/engine.mjs';

const a = Number(process.argv[2] || .7), n = Number(process.argv[3] || 10), extra = Number(process.argv[4] || 10);
if (!(a > .5 && a < 1)) throw new RangeError('a must lie between 1/2 and 1');
const depth = n + extra, total = 2 ** depth, columns = 2 ** n, per = total / columns, tau = 1 / (2 * a - 1);
const T = sampleGraph({wave: 'tent', a, b: 2, depth});
const value = k => T[k === total ? 0 : k];

// Lower and upper convex hull of the samples of each column: the lowest and the highest value of
// T(u) + t·u over the samples is attained at a hull vertex, for every t.
const cross = (o, p, q) => (p[0] - o[0]) * (q[1] - o[1]) - (p[1] - o[1]) * (q[0] - o[0]);
const hulls = [];
for (let c = 0; c < columns; c++) {
  const lower = [], upper = [];
  for (let k = c * per; k <= (c + 1) * per; k++) {
    const p = [k / total, value(k)];
    while (lower.length >= 2 && cross(lower.at(-2), lower.at(-1), p) <= 0) lower.pop();
    while (upper.length >= 2 && cross(upper.at(-2), upper.at(-1), p) >= 0) upper.pop();
    lower.push(p); upper.push(p);
  }
  hulls.push({lower: Float64Array.from(lower.flat()), upper: Float64Array.from(upper.flat())});
}

const columnHeight = a ** n, delta = columnHeight / 200, margin = delta + a ** depth / (2 * (1 - a)) + 1e-12;
const lo = new Float64Array(columns), hi = new Float64Array(columns);
let bound = 0, boundAt = 0, found = 0, foundAt = 0;
for (let t = 0; t <= tau; t += delta) {
  for (let c = 0; c < columns; c++) {
    const {lower, upper} = hulls[c]; let min = Infinity, max = -Infinity;
    for (let i = 0; i < lower.length; i += 2) { const v = lower[i + 1] + t * lower[i]; if (v < min) min = v; }
    for (let i = 0; i < upper.length; i += 2) { const v = upper[i + 1] + t * upper[i]; if (v > max) max = v; }
    lo[c] = min; hi[c] = max;
  }
  const seen = stabbing(lo, hi).count; if (seen > found) { found = seen; foundAt = t; }
  for (let c = 0; c < columns; c++) hi[c] += margin;
  const safe = stabbing(lo, hi).count; if (safe > bound) { bound = safe; boundAt = t; }
}
const box = 2 + Math.log(a) / Math.log(2);
const K = 1 / (2 * a - 1), M = 1 / (3 * (1 - a)), nABK = Math.ceil(Math.log(2 * (K + M)) / -Math.log(a));
console.log(`Takagi function, a = ${a}, columns of level ${n} (${columns}), samples of level ${depth}, ${Math.ceil(tau / delta)} cells of tilt`);
console.log(`  largest count found on the samples:   ${found}  at tilt ${foundAt.toFixed(4)}   → 1 + log₂/n = ${(1 + Math.log2(found) / n).toFixed(4)}`);
console.log(`  upper bound for S_${n} over all tilts:   ${bound}  at tilt ${boundAt.toFixed(4)}`);
console.log(`  upper bound for the Assouad dimension: ${(1 + Math.log2(bound) / n).toFixed(4)}`);
console.log(`  box and Hausdorff dimension:           ${box.toFixed(4)}`);
console.log(`  explicit bound of Anttila, Bárány and Käenmäki (n = ${nABK}): ${(1 + Math.log(2 ** nABK - 1) / Math.log(2 ** nABK)).toFixed(4)}`);
