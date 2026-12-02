// Nearest-point search with a hierarchy of nets. Pure functions, no DOM.
// A point set is a Float64Array of n · dim coordinates. All distances are Euclidean.
import {seededRandom} from '../engine.mjs';

// The data sets of the figure. `dim` is the number of coordinates of a point, `expected` the
// dimension of the set that the points are drawn from.
export const SETS = {
  circle: {dim: 2, expected: 1},
  gasket: {dim: 2, expected: Math.log(3) / Math.log(2)},
  square: {dim: 2, expected: 2},
  cube: {dim: 8, expected: 8},
  line: {dim: 2, expected: 1}
};
const CORNERS = [[0, .067], [1, .067], [.5, .067 + Math.sqrt(3) / 2]];

// Returns n random points of the set `kind` as a Float64Array of n · dim coordinates in [0, 1].
// The same seed gives the same points. Another seed gives new points with the same law.
export function sample(kind, n, seed = 1) {
  const {dim} = SETS[kind], random = seededRandom(seed), points = new Float64Array(n * dim);
  if (kind === 'circle') for (let i = 0; i < n; i++) { const t = 2 * Math.PI * random(); points[2 * i] = .5 + .4 * Math.cos(t); points[2 * i + 1] = .5 + .4 * Math.sin(t); }
  else if (kind === 'line') for (let i = 0; i < n; i++) { points[2 * i] = random(); points[2 * i + 1] = .5; }
  else if (kind === 'gasket') {
    // the chaos game: jump half the way to a corner chosen at random
    let x = .3, y = .3;
    for (let i = -40; i < n; i++) { const c = CORNERS[Math.floor(3 * random())]; x = (x + c[0]) / 2; y = (y + c[1]) / 2; if (i >= 0) { points[2 * i] = x; points[2 * i + 1] = y; } }
  } else for (let i = 0; i < n * dim; i++) points[i] = random();
  return points;
}

// Returns the distance between point i of the set and the query q, an array of dim numbers.
export function distanceTo(points, dim, i, q) {
  let s = 0;
  for (let k = 0, o = i * dim; k < dim; k++) { const d = points[o + k] - q[k]; s += d * d; }
  return Math.sqrt(s);
}

// Returns {index, distance} of the point nearest to q, found by computing all n distances.
export function bruteNearest(points, dim, q) {
  let index = -1, distance = Infinity;
  for (let i = 0, n = points.length / dim; i < n; i++) { const d = distanceTo(points, dim, i, q); if (d < distance) { distance = d; index = i; } }
  return {index, distance};
}

// Returns the hierarchy of nets of a point set. Level i has the radius 2^i. Its net is a set of points
// that are more than 2^i apart, such that every point of the set is within 2^i of a net point.
// The nets are nested: the net of level i contains the net of level i + 1.
//   top, bottom   the coarsest level (one point) and the finest level (all points)
//   level[p]      the coarsest level whose net contains the point p
//   parent[p]     a point of the net of level[p] + 1 within the radius of that level (−1 for the root)
//   order         the points sorted from coarse to fine: the net of level i is order[0 … size(i) − 1]
//   sizes[k]      the number of points in the net of level top − k
//   kids, kidStart   the children of p are kids[kidStart[p] … kidStart[p + 1] − 1], coarsest first
// The construction is greedy, from coarse to fine. A point joins the net of a level if no earlier
// point of that net is within the radius. To find the net points near a point without a full scan,
// the construction lists, for a net point of a level, the net points of that level within four radii.
// Such a list is made from the list of the level above, and only when it is needed.
export function buildNets(points, dim, options) {
  const steps = buildNetsSteps(points, dim, options); let step;
  do step = steps.next(); while (!step.done);
  return step.value;
}

// Returns a generator that builds the same hierarchy in small steps, so that a page can stay responsive.
// Each step yields the share of the points that are already in a net. The return value is the hierarchy.
export function* buildNetsSteps(points, dim, {maxLevels = 48, slice = 20000} = {}) {
  const n = points.length / dim;
  const dist = dim === 2
    ? (a, b) => { const x = points[2 * a] - points[2 * b], y = points[2 * a + 1] - points[2 * b + 1]; return Math.sqrt(x * x + y * y); }
    : (a, b) => { let s = 0; for (let k = 0, i = a * dim, j = b * dim; k < dim; k++) { const d = points[i + k] - points[j + k]; s += d * d; } return Math.sqrt(s); };
  // assign[p] is a net point of the level above the one being built, within its radius of p; gap[p] is their distance.
  // up[p] is the distance from p to its parent. children[u] lists the children of u from coarse to fine.
  const level = new Int16Array(n), parent = new Int32Array(n).fill(-1), assign = new Int32Array(n), gap = new Float64Array(n), up = new Float64Array(n), children = new Array(n);
  let far = 0;
  for (let p = 1; p < n; p++) { gap[p] = dist(0, p); if (gap[p] > far) far = gap[p]; }
  const top = far > 0 ? Math.ceil(Math.log2(far)) || 0 : 0, order = [0], sizes = [1], lists = [new Map([[0, {list: [0], gaps: [0]}]])];
  level[0] = top;
  // The net points of level j within 4 · 2^j of the net point q, with their distances. A net point within
  // 4 · 2^j of q has itself, or its parent, within 4 · 2^(j+1) of q or of the parent of q.
  function near(j, q) {
    const known = lists[top - j].get(q); if (known) return known;
    const r = 2 ** j, fresh = level[q] === j, shift = fresh ? up[q] : 0, {list, gaps} = near(j + 1, fresh ? parent[q] : q), mine = [], mineGap = [];
    for (let k = 0; k < list.length; k++) {
      const g = gaps[k] - shift; if (g > 6 * r) continue;
      const u = list[k], du = !fresh ? gaps[k] : g <= 4 * r ? dist(q, u) : Infinity, born = children[u];
      if (du <= 4 * r) { mine.push(u); mineGap.push(du); }
      if (born) for (let c = 0; c < born.length && level[born[c]] >= j; c++) if (level[born[c]] === j) { const v = born[c], d = v === q ? 0 : dist(q, v); if (d <= 4 * r) { mine.push(v); mineGap.push(d); } }
    }
    const made = {list: mine, gaps: mineGap}; lists[top - j].set(q, made); return made;
  }
  let rest = Array.from({length: n - 1}, (_, k) => k + 1), i = top, work = 0;
  while (rest.length) {
    i--; lists.push(new Map());
    const r = 2 ** i, left = [], forced = i <= top - maxLevels;
    for (const p of rest) {
      const a = assign[p], da = gap[p], {list, gaps} = near(i + 1, a);
      if ((work += list.length) > slice) { work = 0; yield order.length / n; }
      // the nearest point within r of p in the net of this level, as far as it is built
      let best = da <= r ? da : Infinity, at = da <= r ? a : -1;
      for (let k = 0; k < list.length; k++) {
        // u and its new children can be within r of p only if u is this close to a
        const g = gaps[k]; if (g > da + 3 * r) continue;
        const u = list[k], born = children[u];
        if (u !== a && g <= da + r) { const d = dist(p, u); if (d <= r && d < best) { best = d; at = u; } }
        if (born) for (let c = born.length - 1; c >= 0 && level[born[c]] === i; c--) { const d = dist(p, born[c]); if (d <= r && d < best) { best = d; at = born[c]; } }
      }
      if (at >= 0 && !forced) { assign[p] = at; gap[p] = best; left.push(p); continue; }
      level[p] = i; parent[p] = a; up[p] = da; order.push(p);
      if (children[a]) children[a].push(p); else children[a] = [p];
    }
    sizes.push(order.length);
    for (let k = sizes.at(-2); k < order.length; k++) { assign[order[k]] = order[k]; gap[order[k]] = 0; }
    rest = left;
  }
  const bottom = i, kidStart = new Int32Array(n + 1), kids = new Int32Array(Math.max(0, n - 1));
  for (let p = 0, k = 0; p < n; p++) { kidStart[p] = k; if (children[p]) for (const v of children[p]) kids[k++] = v; kidStart[p + 1] = k; }
  return {points, dim, n, top, bottom, level, parent, order: Int32Array.from(order), sizes, kids, kidStart};
}

// Returns the number of points in the net of level i.
export const netSize = (nets, i) => nets.sizes[Math.max(0, Math.min(nets.sizes.length - 1, nets.top - i))];

// Returns the net of level i as a list of point indices.
export const netPoints = (nets, i) => nets.order.subarray(0, netSize(nets, i));

// Returns the exact nearest point to q: {index, distance, computed, steps}. `computed` is the number
// of distances that the search computed. The search goes down the levels. At level i it computes the
// distance to the children of the candidates that it kept, and keeps every candidate u with
// d(q, u) ≤ best + 2 · 2^i, where best is the smallest distance found so far. Every point below a net
// point of level i is within 2 · 2^i of it, so the nearest point is never lost.
// With trace = true, steps[k] describes level top − k: {level, radius, examined, kept, best,
// bestIndex, limit, computed}, where examined and kept are lists of point indices.
export function nearest(nets, q, trace = false) {
  const {points, dim, top, bottom, level, kids, kidStart} = nets;
  let cand = [0], candGap = [distanceTo(points, dim, 0, q)], next = [kidStart[0]], best = candGap[0], index = 0, computed = 1;
  const steps = trace ? [{level: top, radius: 2 ** top, examined: [0], kept: [0], best, bestIndex: 0, limit: best + 2 * 2 ** top, computed}] : null;
  for (let i = top - 1; i >= bottom; i--) {
    const r = 2 ** i, held = cand.length, examined = trace ? [] : null;
    for (let c = 0; c < held; c++) {
      const u = cand[c], end = kidStart[u + 1];
      while (next[c] < end && level[kids[next[c]]] === i) {
        const v = kids[next[c]++], d = distanceTo(points, dim, v, q);
        computed++; cand.push(v); candGap.push(d); next.push(kidStart[v]);
        if (d < best) { best = d; index = v; }
        if (trace) examined.push(v);
      }
    }
    const limit = best + 2 * r; let m = 0;
    for (let c = 0; c < cand.length; c++) if (candGap[c] <= limit) { cand[m] = cand[c]; candGap[m] = candGap[c]; next[m] = next[c]; m++; }
    cand.length = candGap.length = next.length = m;
    if (trace) steps.push({level: i, radius: r, examined, kept: cand.slice(), best, bestIndex: index, limit, computed});
  }
  return {index, distance: best, computed, steps};
}

// Returns the mean number of distances that `nearest` computes for the queries, an array of points.
export function meanCost(nets, queries) {
  let sum = 0;
  for (const q of queries) sum += nearest(nets, q).computed;
  return sum / queries.length;
}

// Returns m query points drawn by the same law as the set `kind`, as an array of arrays.
export function sampleQueries(kind, m, seed = 77) {
  const {dim} = SETS[kind], flat = sample(kind, m, seed);
  return Array.from({length: m}, (_, k) => Array.from(flat.subarray(k * dim, k * dim + dim)));
}

// Returns {dimension, levels} measured from the sizes of the nets. levels lists {level, size, used}.
// When the radius is halved, the net of a set of dimension D grows by about the factor 2^D. So the
// dimension is the slope of log2(size) against the number of halvings. Only levels with at least
// `least` net points and at most the share `share` of all points are used: a coarser net has too few
// points to count, and a finer net runs out of data. With fewer than two such levels the dimension is NaN.
export function netDimension(nets, {least = 8, share = 1 / 8} = {}) {
  const levels = nets.sizes.map((size, k) => ({level: nets.top - k, size, used: size >= least && size <= share * nets.n}));
  const used = levels.filter(l => l.used), m = used.length;
  if (m < 2) return {dimension: NaN, levels};
  const mx = used.reduce((a, l) => a - l.level, 0) / m, my = used.reduce((a, l) => a + Math.log2(l.size), 0) / m;
  let num = 0, den = 0;
  for (const l of used) { num += (-l.level - mx) * (Math.log2(l.size) - my); den += (-l.level - mx) ** 2; }
  return {dimension: num / den, levels};
}
