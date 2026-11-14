// When the pieces overlap: the arithmetic behind each exhibit, free of any drawing code.
import {seededRandom} from '../engine.mjs';

// ---------- 1. Bernoulli convolutions ----------
// The Bernoulli convolution with parameter λ is the distribution of ±1 ± λ ± λ² ± … with fair, independent
// signs. Multiplied by (1 − λ) it lives on [−1, 1]. The histogram is built one term at a time: adding ±t to a
// random variable replaces its distribution by the average of two copies, shifted by −t and by +t.
// `terms` stops the sum early; by default terms are added until the rest is smaller than a fine bin.
// Each bin is computed from `fine` sub-bins, so the rounding of the shifts stays well below one bin.
export function bernoulliHistogram(lambda, {bins = 512, fine = 16, terms = Infinity} = {}) {
  const B = bins * fine, pad = 8, size = B + 2 * pad, half = B / 2;
  const needed = Math.ceil(Math.log(4 * B) / Math.log(1 / lambda)), used = Math.min(terms, needed);
  let mass = new Float64Array(size), next = new Float64Array(size);
  // The point 0 sits on the edge between the two centre bins.
  mass[pad + half - 1] = mass[pad + half] = .5;
  const put = (array, i, m) => { array[i < 0 ? 0 : i >= size ? size - 1 : i] += m; };
  for (let k = used - 1; k >= 0; k--) {
    const shift = (1 - lambda) * lambda ** k * half, whole = Math.floor(shift), f = shift - whole;
    next.fill(0);
    for (let i = 0; i < size; i++) {
      const m = mass[i]; if (!m) continue;
      const near = .5 * m * (1 - f), far = .5 * m * f;
      put(next, i + whole, near); put(next, i + whole + 1, far); put(next, i - whole, near); put(next, i - whole - 1, far);
    }
    [mass, next] = [next, mass];
  }
  const out = new Float64Array(bins);
  for (let i = 0; i < size; i++) out[Math.max(0, Math.min(bins - 1, Math.floor((i - pad) / fine)))] += mass[i];
  return {mass: out, terms: used, complete: used === needed};
}
// Mean and variance of a histogram on [−1, 1], each bin taken as uniform.
export function histogramMoments(mass) {
  const n = mass.length; let total = 0, mean = 0, square = 0;
  for (let i = 0; i < n; i++) { const x = -1 + (2 * i + 1) / n; total += mass[i]; mean += mass[i] * x; square += mass[i] * x * x; }
  mean /= total;
  return {total, mean, variance: square / total - mean * mean + (2 / n) ** 2 / 12};
}
// Self-similarity: the distribution is the average of its images under x → λx − (1 − λ) and x → λx + (1 − λ).
// Returns the share of each bin that comes from the left copy and from the right copy.
export function selfSimilarParts(mass, lambda) {
  const n = mass.length, cdf = new Float64Array(n + 1);
  for (let i = 0; i < n; i++) cdf[i + 1] = cdf[i] + mass[i];
  const F = x => { const t = Math.max(0, Math.min(n, (x + 1) / 2 * n)), i = Math.min(n - 1, Math.floor(t)); return cdf[i] + (t - i) * mass[i]; };
  const left = new Float64Array(n), right = new Float64Array(n), c = 1 - lambda;
  for (let j = 0; j < n; j++) {
    const a = -1 + 2 * j / n, b = a + 2 / n;
    left[j] = .5 * (F((b + c) / lambda) - F((a + c) / lambda));
    right[j] = .5 * (F((b - c) / lambda) - F((a - c) / lambda));
  }
  return {left, right};
}
// What Moran's equation would give for k maps of ratio r, whether or not the pieces are separated.
export const similarityDimension = (k, r) => Math.log(k) / Math.log(1 / r);

// ---------- 2. Exact overlaps ----------
// Exact arithmetic needs λ to be a root of xᵈ = c₀ + c₁x + … + c_{d−1}x^{d−1}, with integer coefficients and
// a polynomial that cannot be factored. Then every sum of powers of λ is, in exactly one way, an integer
// combination of 1, λ, …, λ^{d−1}: two sums are equal when their coefficient vectors are equal, and only then.
// `reduce` is the list c₀ … c_{d−1}.
export const units = {
  golden: {reduce: [1, -1], relation: 'λ + λ² = 1', name: 'inverse golden ratio'},
  tribonacci: {reduce: [1, -1, -1], relation: 'λ + λ² + λ³ = 1', name: 'inverse tribonacci constant'},
  plastic: {reduce: [1, 0, -1], relation: 'λ² + λ³ = 1', name: 'inverse of the smallest Pisot number'}
};
// The multinacci number ω_m is the positive root of x + x² + … + xᵐ = 1; ω₂ is the inverse golden ratio.
export const multinacci = m => Array.from({length: m}, (_, i) => i ? -1 : 1);
// The root between 0 and 1.
export function rootOf(reduce) {
  const d = reduce.length, f = x => x ** d - reduce.reduce((s, c, i) => s + c * x ** i, 0);
  let lo = 0, hi = 1;
  for (let k = 0; k < 80; k++) { const mid = (lo + hi) / 2; if (f(lo) * f(mid) <= 0) hi = mid; else lo = mid; }
  return (lo + hi) / 2;
}
// The coefficient vectors of 1, λ, λ², …, λ^{n−1}.
export function powers(reduce, n) {
  const d = reduce.length, out = [];
  let v = Array.from({length: d}, (_, i) => i ? 0 : 1);
  for (let k = 0; k < n; k++) { out.push(v); const top = v[d - 1], prev = v; v = prev.map((_, i) => (i ? prev[i - 1] : 0) + top * reduce[i]); }
  return out;
}
// The distinct points Σ_{k<n} λᵏ·a_k, where each a_k is one of `digits` (lists of m integers: one coordinate
// on the line, two in the plane). Levels 0 … n; each level lists its points as
// {x: the m coordinates as numbers, count: how many words reach the point}.
// The list stops early at the first level with more than `limit` points.
export function exactLevels(reduce, digits, n, limit = 3e5) {
  const d = reduce.length, m = digits[0].length, lambda = rootOf(reduce), pow = powers(reduce, n);
  let level = [{v: new Array(m * d).fill(0), x: new Array(m).fill(0), count: 1}];
  const out = [level];
  for (let k = 0; k < n; k++) {
    const seen = new Map(), scale = lambda ** k;
    for (const p of level) for (const digit of digits) {
      const v = p.v.slice();
      for (let j = 0; j < m; j++) if (digit[j]) for (let i = 0; i < d; i++) v[j * d + i] += digit[j] * pow[k][i];
      const key = v.join(), hit = seen.get(key);
      if (hit) hit.count += p.count; else seen.set(key, {v, x: p.x.map((c, j) => c + digit[j] * scale), count: p.count});
    }
    level = [...seen.values()]; out.push(level);
    if (level.length > limit) break;
  }
  return out;
}
export const LINE = [[0], [1]], TRIANGLE = [[0, 0], [1, 0], [0, 1]];
// Shannon entropy, in bits, of the distribution that gives each point the share count / total.
export function entropyBits(counts) {
  let total = 0; for (const c of counts) total += c;
  let h = 0; for (const c of counts) if (c) h -= c / total * Math.log2(c / total);
  return h;
}
// For the two maps λx and λx + 1 with equal weights: number of distinct points and entropy at each level.
// The last column estimates the dimension h / log₂(1/λ) from the entropy gained in the last step.
export function overlapTable(reduce, n) {
  const lambda = rootOf(reduce), levels = exactLevels(reduce, LINE, n), bitsPerLevel = Math.log2(1 / lambda);
  return levels.map((level, k) => ({n: k, words: 2 ** k, points: level.length, entropy: entropyBits(level.map(p => p.count))}))
    .map((row, k, rows) => ({...row, estimate: k ? (row.entropy - rows[k - 1].entropy) / bitsPerLevel : NaN}));
}

// ---------- 3. Shadows of a gasket ----------
// The three maps (x, y)/3, (x + 1, y)/3, (x, y + 1)/3 make a gasket of dimension 1. Its image under
// (x, y) → x + u·y is the attractor of x/3, (x + 1)/3, (x + u)/3.
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a);
export const lowestTerms = (p, q) => { const g = gcd(p, q) || 1; return [p / g, q / g]; };
// For u = p/q the level-n pieces, multiplied by q·3ⁿ, start at the integers Σ_{k=1..n} d_k 3^{n−k} with each
// d_k one of 0, q, p. Levels 0 … n: the distinct integers in increasing order, and how many words give each.
export function shadowLevels(p, q, n) {
  [p, q] = lowestTerms(p, q);
  const digits = [0, q, p].sort((a, b) => a - b);
  let values = Float64Array.of(0), counts = Float64Array.of(1);
  const out = [{values, counts}];
  for (let k = 0; k < n; k++) {
    const size = values.length, v = new Float64Array(3 * size), c = new Float64Array(3 * size), at = [0, 0, 0];
    let length = 0;
    // merge the three increasing lists 3·values + digit
    for (;;) {
      let best = -1, low = Infinity;
      for (let j = 0; j < 3; j++) if (at[j] < size) { const x = 3 * values[at[j]] + digits[j]; if (x < low) { low = x; best = j; } }
      if (best < 0) break;
      if (length && v[length - 1] === low) c[length - 1] += counts[at[best]]; else { v[length] = low; c[length++] = counts[at[best]]; }
      at[best]++;
    }
    values = v.slice(0, length); counts = c.slice(0, length); out.push({values, counts});
  }
  return out;
}
export const shadowCounts = (p, q, n) => shadowLevels(p, q, n).map(level => level.values.length);
// The total length of the level-n pieces of the shadow for u = p/q. Each piece is the smallest interval that
// holds the shadow, shrunk by 3ⁿ. The shadow lies inside the pieces of every level, so this is an upper bound
// for its length, and it falls as n grows. When 3 divides p + q the length of the shadow is 1/q (Głąb and Kula,
// preprint 2025); otherwise it is zero.
export function shadowCover(p, q, n) {
  [p, q] = lowestTerms(p, q);
  const {values} = shadowLevels(p, q, n).at(-1), width = Math.max(p, q) / 2; let total = 0, reach = -Infinity;
  for (const v of values) if (v + width > reach) { total += v + width - Math.max(v, reach); reach = v + width; }
  return total / (q * 3 ** n);
}
// Kenyon (1997): for u = p/q in lowest terms there is an exact overlap unless 3 divides p + q.
export const kenyonSeparated = (p, q) => { [p, q] = lowestTerms(p, q); return (p + q) % 3 === 0; };
// Left ends of all 3ⁿ level-n pieces for any real u (in double precision), in the order of their words.
export function shadowPieces(u, n) {
  let points = Float64Array.of(0);
  for (let k = 1; k <= n; k++) {
    const step = 3 ** -k, next = new Float64Array(points.length * 3);
    for (let i = 0; i < points.length; i++) { next[3 * i] = points[i]; next[3 * i + 1] = points[i] + step; next[3 * i + 2] = points[i] + u * step; }
    points = next;
  }
  return points;
}
// The shadow lies between 0 and max(1, u)/2 when u is not negative.
export const shadowWidth = u => Math.max(1, u) / 2;

// ---------- 4. How close two pieces come ----------
// For the two maps λx and λx + (1 − λ), whose attractor is [0, 1] when λ ≥ ½: Δₙ is the smallest distance
// between the level-n points of two different words. Each level is the last one merged with a shifted copy
// of itself, so the points stay in order. Double precision: trustworthy while Δₙ is far above 1e−15.
export function minGaps(lambda, nMax) {
  let points = Float64Array.of(0); const out = [];
  for (let n = 1; n <= nMax; n++) {
    const shift = (1 - lambda) * lambda ** (n - 1), size = points.length, next = new Float64Array(2 * size);
    let i = 0, j = 0, length = 0, gap = Infinity;
    while (i < size || j < size) {
      const x = j >= size || (i < size && points[i] <= points[j] + shift) ? points[i++] : points[j++] + shift;
      if (length) gap = Math.min(gap, x - next[length - 1]);
      next[length++] = x;
    }
    points = next; out.push({n, gap});
  }
  return out;
}
// The same for λ = p/q, in whole numbers: the level-n points times qⁿ⁻¹/(1 − λ) are Σ b_k pᵏ q^{n−1−k}.
// Exact while qⁿ stays below 2⁵³.
export function minGapsRational(p, q, nMax) {
  let points = Float64Array.of(0); const out = [], lambda = p / q;
  for (let n = 1; n <= nMax && q ** n < 2 ** 53; n++) {
    const shift = p ** (n - 1), scale = n > 1 ? q : 1, size = points.length, next = new Float64Array(2 * size);
    let i = 0, j = 0, length = 0, gap = Infinity;
    while (i < size || j < size) {
      const x = j >= size || (i < size && scale * points[i] <= scale * points[j] + shift) ? scale * points[i++] : scale * points[j++] + shift;
      if (length) gap = Math.min(gap, x - next[length - 1]);
      next[length++] = x;
    }
    points = next; out.push({n, whole: gap, gap: gap * (1 - lambda) / q ** (n - 1)});
  }
  return out;
}
// The same when λ allows exact overlaps: `gap` is 0 from the first level at which two words meet, and
// `distinct` is the smallest distance between two different points.
export function minGapsExact(reduce, nMax) {
  const lambda = rootOf(reduce);
  return exactLevels(reduce, LINE, nMax).slice(1).map((level, k) => {
    const xs = Float64Array.from(level, p => p.x[0]).sort(); let distinct = Infinity;
    for (let i = 1; i < xs.length; i++) distinct = Math.min(distinct, xs[i] - xs[i - 1]);
    distinct *= 1 - lambda;
    return {n: k + 1, gap: level.length < 2 ** (k + 1) ? 0 : distinct, distinct};
  });
}

// ---------- 5. A fat gasket ----------
// Three maps x → λx + (1 − λ)·corner, for the corners of an equilateral triangle of side 1.
export const CORNERS = [[0, 0], [1, 0], [.5, Math.sqrt(3) / 2]];
// The chaos game, counted on a grid of `size` columns that spans the triangle.
export function fatGasketDensity(lambda, {size = 384, samples = 1.5e6, seed = 7} = {}) {
  const height = Math.round(size * Math.sqrt(3) / 2), counts = new Uint32Array(size * height), random = seededRandom(seed), c = 1 - lambda;
  let x = .3, y = .2, max = 0;
  for (let k = -30; k < samples; k++) {
    const corner = CORNERS[Math.floor(3 * random())];
    x = lambda * x + c * corner[0]; y = lambda * y + c * corner[1];
    if (k < 0) continue;
    const i = Math.min(size - 1, Math.floor(x * size)), j = Math.min(height - 1, Math.floor(y / (Math.sqrt(3) / 2) * height));
    const hit = ++counts[(height - 1 - j) * size + i]; if (hit > max) max = hit;
  }
  // share of the grid cells whose centre lies in the triangle that were visited
  let inside = 0, reached = 0;
  for (let j = 0; j < height; j++) for (let i = 0; i < size; i++) {
    const px = (i + .5) / size, py = (j + .5) / height * Math.sqrt(3) / 2;
    if (py <= Math.sqrt(3) * px && py <= Math.sqrt(3) * (1 - px)) { inside++; if (counts[(height - 1 - j) * size + i]) reached++; }
  }
  return {counts, size, height, max, reached: reached / inside};
}
// Thresholds proved by Broomhead, Montaldi and Sidorov (2004).
export const ZERO_AREA_BELOW = 1 / Math.sqrt(3);
// λ* is the root of x³ − x² + x = ½; from λ* on, the fat gasket contains a disc.
export const INTERIOR_FROM = (() => { let lo = .6, hi = .7; for (let k = 0; k < 60; k++) { const x = (lo + hi) / 2; if (x ** 3 - x * x + x < .5) lo = x; else hi = x; } return (lo + hi) / 2; })();
// At λ = ω_m the dimension is log τ / log ω, where τ is the smallest positive root of 3z^{m+1} − 3z + 1 (same paper).
export function goldenGasketDimension(m) {
  const f = z => 3 * z ** (m + 1) - 3 * z + 1; let lo = 1 / 3, hi = .5;
  for (let k = 0; k < 80; k++) { const mid = (lo + hi) / 2; if (f(mid) > 0) lo = mid; else hi = mid; }
  const tau = (lo + hi) / 2;
  return {tau, omega: rootOf(multinacci(m)), dimension: Math.log(tau) / Math.log(rootOf(multinacci(m)))};
}
// Number of distinct level-n pieces of the fat gasket at λ = ω_m, by exact arithmetic.
export const gasketPieceCounts = (m, n) => exactLevels(multinacci(m), TRIANGLE, n).map(level => level.length);
