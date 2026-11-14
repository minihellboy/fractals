// Iterated function systems of affine maps of the plane.
// A map is [a, b, c, d, e, f]:  (x, y) ↦ (a·x + b·y + e,  c·x + d·y + f).
import {seededRandom} from '../engine.mjs';

export const identity = [1, 0, 0, 1, 0, 0];
export const apply = (m, [x, y]) => [m[0] * x + m[1] * y + m[4], m[2] * x + m[3] * y + m[5]];
// compose(m, n) is m ∘ n: n acts first.
export const compose = (m, n) => [
  m[0] * n[0] + m[1] * n[2], m[0] * n[1] + m[1] * n[3],
  m[2] * n[0] + m[3] * n[2], m[2] * n[1] + m[3] * n[3],
  m[0] * n[4] + m[1] * n[5] + m[4], m[2] * n[4] + m[3] * n[5] + m[5]
];
export const det = m => m[0] * m[3] - m[1] * m[2];
export function invert(m) {
  const D = det(m); if (Math.abs(D) < 1e-12) return null;
  const a = m[3] / D, b = -m[1] / D, c = -m[2] / D, d = m[0] / D;
  return [a, b, c, d, -(a * m[4] + b * m[5]), -(c * m[4] + d * m[5])];
}
// Singular values of the linear part, largest first. The largest is the Lipschitz constant of the map.
export function singularValues(m) {
  const s = m[0] ** 2 + m[1] ** 2 + m[2] ** 2 + m[3] ** 2, D = det(m), root = Math.sqrt(Math.max(0, s * s - 4 * D * D));
  return [Math.sqrt((s + root) / 2), Math.sqrt(Math.max(0, (s - root) / 2))];
}
export const ratio = m => singularValues(m)[0];
// A similarity scales every distance by the same factor: both singular values agree.
export function isSimilarity(m, tolerance = 1e-6) {
  const [big, small] = singularValues(m);
  return big > 0 && big - small <= tolerance * Math.max(1, big);
}
// The fixed point solves (I − A)x = t. It exists and is unique for every contraction.
export function fixedPoint(m) {
  const a = 1 - m[0], b = -m[1], c = -m[2], d = 1 - m[3], D = a * d - b * c;
  if (Math.abs(D) < 1e-12) return null;
  return [(d * m[4] - b * m[5]) / D, (a * m[5] - c * m[4]) / D];
}
export const contractionRatio = maps => Math.max(...maps.map(ratio));
export const isContractive = maps => maps.length > 0 && maps.every(m => ratio(m) < 1 - 1e-9);
// Moran's equation Σ rᵢ^s = 1. The left side decreases strictly in s, so bisection finds its one root.
// Defined only when every map is a similarity; it equals the Hausdorff dimension under the open set condition.
export function similarityDimension(maps) {
  if (!maps.length || !maps.every(m => isSimilarity(m))) return null;
  const r = maps.map(ratio);
  if (r.some(x => x <= 0 || x >= 1)) return null;
  if (maps.length === 1) return 0;
  let lo = 0, hi = 64;
  for (let k = 0; k < 200; k++) { const mid = (lo + hi) / 2; if (r.reduce((sum, x) => sum + x ** mid, 0) > 1) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}
// Chaos-game probabilities proportional to the area factor |det A|, with a floor so that
// singular maps (the fern's stem) are still chosen.
export function weights(maps) {
  const areas = maps.map(m => Math.abs(det(m))), total = areas.reduce((a, b) => a + b, 0);
  if (total < 1e-12) return maps.map(() => 1 / maps.length);
  const floored = areas.map(a => Math.max(a, .012 * total)), sum = floored.reduce((a, b) => a + b, 0);
  return floored.map(a => a / sum);
}
// x₀, then xₖ = T_{iₖ}(xₖ₋₁) with iₖ random. points holds x₁ … xₙ; last[k] is the map that produced point k.
export function chaosGame(maps, n, {start = [.5, .5], seed = 2026, burn = 0, probabilities = weights(maps)} = {}) {
  const random = seededRandom(seed), points = new Float64Array(2 * n), last = new Uint8Array(n);
  let [x, y] = start;
  for (let step = -burn; step < n; step++) {
    let p = random(), i = maps.length - 1;
    for (let k = 0; k < maps.length; k++) { p -= probabilities[k]; if (p < 0) { i = k; break; } }
    const m = maps[i], nx = m[0] * x + m[1] * y + m[4]; y = m[2] * x + m[3] * y + m[5]; x = nx;
    if (step >= 0) { points[2 * step] = x; points[2 * step + 1] = y; last[step] = i; }
  }
  return {points, last};
}
// The smallest centred square that holds the attractor: {x, y, size} of its lower-left corner.
// A single point (one map) or a runaway system falls back to the unit square.
export function frame(maps) {
  const unit = {x: 0, y: 0, size: 1};
  if (!isContractive(maps)) return unit;
  const {points} = chaosGame(maps, 6000, {burn: 60, seed: 7});
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  const include = (x, y) => { x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); };
  for (let i = 0; i < points.length; i += 2) include(points[i], points[i + 1]);
  // A random orbit rarely reaches the extreme points. Fixed points and their images are exact points
  // of the attractor, and for the classics they are its corners and tips.
  let exact = maps.map(fixedPoint).filter(Boolean);
  for (let level = 0; level < 4 && exact.length <= 4096; level++) {
    exact.forEach(([x, y]) => include(x, y));
    exact = exact.flatMap(p => maps.map(m => apply(m, p)));
  }
  const size = Math.max(x1 - x0, y1 - y0);
  if (!Number.isFinite(size) || size < 1e-6) return unit;
  // Sampling undershoots the true extent slightly; snap to a tidy value when one is that close.
  // (Adding 0 turns a rounded −0 into 0.)
  const snap = v => Math.abs(v - Math.round(v * 12) / 12) < 4e-3 * size ? Math.round(v * 12) / 12 + 0 : v;
  const s = snap(size);
  return {x: snap((x0 + x1) / 2 - s / 2), y: snap((y0 + y1) / 2 - s / 2), size: s};
}
// How far the attractor can move when the maps change: a consequence of the collage theorem.
// Let δ be the largest distance between Tᵢ(x) and T′ᵢ(x) over the maps i and the points x of the first
// attractor, and let r′ be the contraction ratio of the second system. Then the two attractors are at most
// δ / (1 − r′) apart in Hausdorff distance. δ is taken over a sample of the first attractor: a random orbit
// together with the fixed points and their first images, which reach its extreme points.
export function perturbationBound(maps, other, samples = 4000) {
  if (maps.length !== other.length || !isContractive(maps) || !isContractive(other)) return null;
  const {points} = chaosGame(maps, samples, {burn: 60, seed: 11});
  let exact = maps.map(fixedPoint).filter(Boolean), delta = 0;
  const measure = p => { for (let i = 0; i < maps.length; i++) { const a = apply(maps[i], p), b = apply(other[i], p); delta = Math.max(delta, Math.hypot(a[0] - b[0], a[1] - b[1])); } };
  for (let k = 0; k < samples; k++) measure([points[2 * k], points[2 * k + 1]]);
  for (let level = 0; level < 4 && exact.length <= 4096; level++) { exact.forEach(measure); exact = exact.flatMap(p => maps.map(m => apply(m, p))); }
  return delta / (1 - contractionRatio(other));
}
// Every composite T_{i₁} ∘ … ∘ T_{iₙ} of length n, with its address i₁…iₙ (digits from 1).
// Addresses read outermost map first, so the first digit is the map applied last.
export function pieces(maps, depth) {
  let level = [{map: identity, word: ''}];
  for (let k = 0; k < depth; k++) {
    const next = [];
    for (const p of level) maps.forEach((t, i) => next.push({map: compose(p.map, t), word: p.word + (i + 1)}));
    level = next;
  }
  return level;
}
export const compositeOf = (maps, word) => [...word].reduce((m, digit) => compose(m, maps[Number(digit) - 1]), identity);
// The deepest iterate that stays within a drawing budget of pieces.
export function maxDepth(count, budget = 40000) {
  if (count <= 1) return 24;
  return Math.max(1, Math.min(12, Math.floor(Math.log(budget) / Math.log(count) + 1e-9)));
}
// An address of length ≤ depth for the point p: descend through pieces whose image of the frame contains p.
// Where pieces touch or overlap a point has several addresses; this returns the first found, or the longest prefix.
export function addressAt(maps, box, p, depth) {
  const inverses = maps.map(invert), slack = .001 * box.size;
  const inside = ([x, y]) => x >= box.x - slack && x <= box.x + box.size + slack && y >= box.y - slack && y <= box.y + box.size + slack;
  if (!inside(p)) return '';
  let best = '';
  const descend = (q, word) => {
    if (word.length > best.length) best = word;
    if (word.length === depth) return true;
    for (let i = 0; i < maps.length; i++) {
      if (!inverses[i]) continue;
      const back = apply(inverses[i], q);
      if (inside(back) && descend(back, word + (i + 1))) return true;
    }
    return false;
  };
  descend(p, '');
  return best;
}
