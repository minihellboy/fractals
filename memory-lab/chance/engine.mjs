// Fractals made by chance: the random processes behind each exhibit, free of any drawing code.
// Every function is deterministic for a given seed.
import {seededRandom} from '../engine.mjs';
import {slope, boxCounts, boxDimension} from '../work/engine.mjs';
export {slope, boxCounts, boxDimension};

const normalFrom = random => () => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());

// ---------- Brownian motion ----------
// A Brownian path on [0, 1] sampled at n + 1 equally spaced times: independent Gaussian steps of variance 1/n.
export function brownianPath(n, seed = 1) {
  const normal = normalFrom(seededRandom(seed)), path = new Float64Array(n + 1), s = Math.sqrt(1 / n);
  for (let k = 1; k <= n; k++) path[k] = path[k - 1] + s * normal();
  return path;
}
// The piece of the path over [start, start + width], moved to the origin and enlarged: time by 1/width,
// height by 1/√width. Brownian scaling says the result is again a Brownian path on [0, 1].
// With equal = true the height is enlarged by 1/width instead, as for an ordinary picture.
export function enlarge(path, start, width, equal = false) {
  const n = path.length - 1, first = Math.round(start * n), m = Math.round(width * n), out = new Float64Array(m + 1), k = equal ? 1 / width : 1 / Math.sqrt(width);
  for (let i = 0; i <= m; i++) out[i] = (path[first + i] - path[first]) * k;
  return out;
}
export function rangeOf(path, from = 0, to = path.length - 1) {
  let low = Infinity, high = -Infinity;
  for (let i = from; i <= to; i++) { if (path[i] < low) low = path[i]; if (path[i] > high) high = path[i]; }
  return {low, high, size: high - low};
}
// How many boxes of side 1/2^k meet the graph of the path. In each column of that width the graph
// passes through every box between its lowest and its highest value there.
export function graphBoxCounts(path, levels) {
  const n = path.length - 1;
  return levels.map(k => {
    const columns = 2 ** k, per = n / columns, size = 1 / columns; let count = 0;
    for (let c = 0; c < columns; c++) { const r = rangeOf(path, c * per, (c + 1) * per); count += Math.floor(r.high / size) - Math.floor(r.low / size) + 1; }
    return {size, count};
  });
}
// How many intervals of length 1/2^k contain a time at which the path crosses the level.
export function levelBoxCounts(path, level, levels) {
  const n = path.length - 1;
  return levels.map(k => {
    const columns = 2 ** k, per = n / columns; let count = 0;
    for (let c = 0; c < columns; c++) {
      let hit = false;
      for (let i = c * per; i < (c + 1) * per && !hit; i++) hit = (path[i] - level) * (path[i + 1] - level) <= 0;
      if (hit) count++;
    }
    return {size: 1 / columns, count};
  });
}
// The exponent D in count ∝ size^−D, fitted to a list of {size, count}.
export const scalingDimension = counts => { const used = counts.filter(c => c.count > 0); return slope(used.map(c => -Math.log(c.size)), used.map(c => Math.log(c.count))); };

// ---------- The outer boundary of a planar random walk ----------
// The trace of a walk is drawn on a grid of twice the resolution: a cell with two even offsets from
// the centre is a site of the lattice, a cell with one odd offset is the edge between two sites, and a
// cell with two odd offsets is a face. A walk can then enclose a face without filling it.
function traceOn(side) {
  const grid = new Uint8Array(side * side), c = side / 2; let x = 0, y = 0, steps = 0;
  grid[c * side + c] = 1;
  return {
    grid, side,
    step(dx, dy) { grid[(c + 2 * y + dy) * side + c + 2 * x + dx] = 1; x += dx; y += dy; grid[(c + 2 * y) * side + c + 2 * x] = 1; steps++; },
    get x() { return x; }, get y() { return y; }, get steps() { return steps; }
  };
}
const gridFor = reach => 2 ** Math.ceil(Math.log2(4 * reach + 8));
// A simple random walk from the centre, stopped when it first reaches distance `radius`
// (or after `limit` steps, to replay the beginning of the same walk).
export function walkTrace(radius, seed = 1, limit = Infinity) {
  const random = seededRandom(seed), t = traceOn(gridFor(radius));
  while (t.x * t.x + t.y * t.y < radius * radius && t.steps < limit) { const k = Math.floor(random() * 4); t.step((k === 0) - (k === 1), (k === 2) - (k === 3)); }
  return {grid: t.grid, side: t.side, steps: t.steps, end: [t.x, t.y]};
}
// The trace of a given list of unit steps [dx, dy], for checking the geometry on small examples.
export function pathTrace(moves) {
  let x = 0, y = 0, reach = 1;
  for (const [dx, dy] of moves) { x += dx; y += dy; reach = Math.max(reach, Math.abs(x), Math.abs(y)); }
  const t = traceOn(gridFor(reach + 1));
  for (const [dx, dy] of moves) t.step(dx, dy);
  return {grid: t.grid, side: t.side, steps: t.steps, end: [t.x, t.y]};
}
// Everything that can be reached from the border of the grid without crossing the trace.
export function outsideOf(grid, side) {
  const out = new Uint8Array(side * side), stack = new Int32Array(side * side); let top = 0;
  const push = i => { if (!grid[i] && !out[i]) { out[i] = 1; stack[top++] = i; } };
  for (let k = 0; k < side; k++) { push(k); push((side - 1) * side + k); push(k * side); push(k * side + side - 1); }
  while (top) {
    const i = stack[--top], x = i % side, y = (i - x) / side;
    if (x > 0) push(i - 1); if (x < side - 1) push(i + 1); if (y > 0) push(i - side); if (y < side - 1) push(i + side);
  }
  return out;
}
// The frontier: the cells of the trace that touch the outside.
export function frontierOf(grid, outside, side) {
  const frontier = new Uint8Array(side * side);
  for (let y = 1; y < side - 1; y++) for (let x = 1; x < side - 1; x++) {
    const i = y * side + x;
    if (grid[i] && (outside[i - 1] || outside[i + 1] || outside[i - side] || outside[i + side])) frontier[i] = 1;
  }
  return frontier;
}
export const countCells = grid => { let n = 0; for (let i = 0; i < grid.length; i++) if (grid[i]) n++; return n; };

// ---------- Uniform spanning trees and loop-erased walks ----------
// Wilson's algorithm on the n × n grid graph. From each vertex not yet in the tree, walk at random until the
// tree is reached, and remember only the last step taken from each vertex: that erases every loop the walk made.
// The remembered steps join the tree. Every spanning tree is equally likely. parent[root] = −1.
export function wilson(n, seed = 1, root = n * n - 1) {
  const N = n * n, random = seededRandom(seed), parent = new Int32Array(N).fill(-1), inTree = new Uint8Array(N), next = new Int32Array(N);
  inTree[root] = 1;
  const neighbour = v => {
    const x = v % n, y = (v - x) / n;
    for (;;) {
      const k = Math.floor(random() * 4);
      if (k === 0 && x < n - 1) return v + 1; if (k === 1 && x > 0) return v - 1; if (k === 2 && y < n - 1) return v + n; if (k === 3 && y > 0) return v - n;
    }
  };
  for (let start = 0; start < N; start++) {
    let v = start;
    while (!inTree[v]) { next[v] = neighbour(v); v = next[v]; }
    for (v = start; !inTree[v]; v = next[v]) { inTree[v] = 1; parent[v] = next[v]; }
  }
  return parent;
}
// The branch of the tree from a vertex to the root. It is a loop-erased random walk.
export function branch(parent, from) {
  const path = [from];
  while (parent[path.at(-1)] >= 0) path.push(parent[path.at(-1)]);
  return path;
}
// The average number of steps on the branch between opposite corners of the n × n grid.
export function meanBranchLength(n, samples, seed = 1) {
  let total = 0;
  for (let s = 0; s < samples; s++) total += branch(wilson(n, seed + 7919 * s), 0).length - 1;
  return total / samples;
}

// ---------- Schramm–Loewner evolution ----------
// A standard Brownian motion at n + 1 equally spaced times on [0, T].
export function drivingMotion(n, seed = 1, T = 1) {
  const normal = normalFrom(seededRandom(seed)), b = new Float64Array(n + 1), s = Math.sqrt(T / n);
  for (let k = 1; k <= n; k++) b[k] = b[k - 1] + s * normal();
  return b;
}
// The curve in the upper half-plane whose Loewner driving function is `driving`, known at the increasing
// times `times`. Over one time step the driving point stands still and the curve grows a short vertical slit there;
// the map z ↦ w + √((z − w)² − 4·dt) puts that slit back. The tip at time t_m is the image of the
// driving point under the maps of steps m, m − 1, …, 1. Points `from` to `to` are computed, so a long
// curve can be computed a part at a time.
export function loewnerTraceAt(times, driving, from = 1, to = times.length - 1, xs = new Float64Array(times.length), ys = new Float64Array(times.length)) {
  const four = new Float64Array(to + 1);
  for (let k = 1; k <= to; k++) four[k] = 4 * (times[k] - times[k - 1]);
  xs[0] = driving[0]; ys[0] = 0;
  for (let m = from; m <= to; m++) {
    let x = driving[m - 1], y = 0;
    for (let k = m; k >= 1; k--) {
      const w = driving[k - 1], u = x - w, re = u * u - y * y - four[k], im = 2 * u * y, r = Math.hypot(re, im);
      // the square root of re + i·im that lies in the closed upper half-plane
      let a, b;
      if (re >= 0) { a = Math.sqrt((r + re) / 2); b = a ? Math.abs(im) / (2 * a) : 0; } else { b = Math.sqrt((r - re) / 2); a = Math.abs(im) / (2 * b); }
      if (im < 0 || (im === 0 && u < 0)) a = -a;
      x = w + a; y = b;
    }
    xs[m] = x; ys[m] = y;
  }
  return {xs, ys};
}
// The same for equally spaced times on [0, T].
export const loewnerTrace = (driving, T = 1) => loewnerTraceAt(Float64Array.from(driving, (_, k) => k * T / (driving.length - 1)), driving);
// A curve of capacity time moves fast in places, and equal time steps then leave long straight strokes.
// `index` lists which times of a finer grid are in use, and xs, ys are the points of the curve at those
// times. Where two neighbouring points are further apart than `gap`, the times between them are added,
// as many as the distance asks for and the finer grid allows, up to `limit` times in all.
export function refineTimes(index, xs, ys, gap, limit) {
  const n = index.length - 1, wanted = g => { let extra = 0; for (let k = 1; k <= n; k++) extra += pieces(k, g) - 1; return extra; };
  const pieces = (k, g) => { const d = Math.hypot(xs[k] - xs[k - 1], ys[k] - ys[k - 1]); return d > g ? Math.min(index[k] - index[k - 1], 2 ** Math.ceil(Math.log2(d / g))) : 1; };
  while (wanted(gap) > limit - index.length && gap < 1e9) gap *= 1.25;
  const out = [index[0]];
  for (let k = 1; k <= n; k++) {
    const count = pieces(k, gap), span = index[k] - index[k - 1];
    for (let j = 1; j < count; j++) out.push(index[k - 1] + Math.round(j * span / count));
    out.push(index[k]);
  }
  return out;
}
// SLE with parameter κ: the driving function is √κ times a Brownian motion.
export const sleTrace = (kappa, motion, T = 1) => loewnerTrace(motion.map(b => Math.sqrt(kappa) * b), T);
export const sleDimension = kappa => Math.min(2, 1 + kappa / 8);
export const slePhase = kappa => kappa <= 4 ? 'simple' : kappa < 8 ? 'touching' : 'filling';
// When does the curve cut the boundary point x off from infinity? Follow x under the maps that remove the curve
// step by step; it is cut off when the driving point passes it. Infinity if that does not happen before T.
export function swallowTime(x, kappa, motion, T = 1) {
  const n = motion.length - 1, dt = T / n, s = Math.sqrt(kappa); let g = x;
  for (let k = 1; k <= n; k++) {
    const u = g - s * motion[k - 1];
    g = s * motion[k - 1] + Math.sign(u) * Math.sqrt(u * u + 4 * dt);
    if ((g - s * motion[k]) * u <= 0) return k * dt;
  }
  return Infinity;
}

// ---------- The percolation exploration path ----------
// Hexagons have axial coordinates (q, r): the centre of a hexagon is at (q + r/2, r·√3/2), and the six
// neighbours are listed anticlockwise from the east. The region has `height` rows of `width` hexagons.
// Hexagons outside it are dark on the left of the centre line and light on the right.
export const HEX = [[1, 0], [0, 1], [-1, 1], [-1, 0], [0, -1], [1, -1]];
export const hexCentre = (q, r) => [q + r / 2, r * Math.sqrt(3) / 2];
// Each hexagon of the region is dark (1) or light (0) with probability ½.
export function hexField(width, height, seed = 1) {
  const random = seededRandom(seed), field = new Uint8Array(width * height);
  for (let i = 0; i < field.length; i++) field[i] = random() < .5 ? 1 : 0;
  return field;
}
export function hexColour(field, width, height, q, r) {
  const c = q + Math.floor(r / 2);
  if (r >= 0 && r < height && c >= 0 && c < width) return field[r * width + c];
  return q + r / 2 < width / 2 - .25 ? 1 : 0;
}
// The exploration path runs from the bottom of the centre line to the top with dark hexagons on its left
// and light hexagons on its right. At each corner it meets one new hexagon: a dark one turns it right,
// a light one turns it left. Returns the corners it passes and the hexagons on either side at each step.
export function explorationPath(field, width, height) {
  if (width % 2) throw new Error('The width must be even.');
  let L = [width / 2, -1], R = [width / 2 + 1, -1], i = 0;
  const points = [], left = [], right = [], limit = 6 * (width + 4) * (height + 4);
  while (!(L[1] >= height && R[1] >= height) && points.length < limit) {
    const A = [L[0] + HEX[(i + 1) % 6][0], L[1] + HEX[(i + 1) % 6][1]];
    const [lx, ly] = hexCentre(...L), [rx, ry] = hexCentre(...R), [ax, ay] = hexCentre(...A);
    points.push([(lx + rx + ax) / 3, (ly + ry + ay) / 3]); left.push(L); right.push(R);
    if (hexColour(field, width, height, ...A)) { L = A; i = (i + 5) % 6; } else { R = A; i = (i + 1) % 6; }
  }
  return {points, left, right, steps: points.length};
}
// The backbone exponent of percolation at the threshold on the triangular lattice (Nolin, Qian, Sun and Zhuang,
// arXiv:2309.05050, Theorem 1.1): the solution in the open interval (1/4, 2/3) of
// √(36ξ + 3)/4 + sin(2π√(12ξ + 1)/3) = 0. The end point 1/4 solves the equation too, so the search starts above it.
export const backboneEquation = xi => Math.sqrt(36 * xi + 3) / 4 + Math.sin(2 * Math.PI * Math.sqrt(12 * xi + 1) / 3);
export function backboneExponent() {
  let low = .3, high = .5;   // the equation is negative at 0.3 and positive at 0.5
  for (let k = 0; k < 60; k++) { const mid = (low + high) / 2; if (backboneEquation(mid) < 0) low = mid; else high = mid; }
  return (low + high) / 2;
}
export function meanExplorationLength(width, samples, seed = 1) {
  let total = 0;
  for (let s = 0; s < samples; s++) total += explorationPath(hexField(width, width, seed + 7919 * s), width, width).steps;
  return total / samples;
}

// ---------- Mandelbrot percolation ----------
// Divide the square into M × M cells, keep each with probability p, and repeat inside every kept cell.
// Every cell of every level draws one random number. A cell is present when its own number and the numbers
// of all the cells that contain it are below p. levels[k][cell] holds the largest of those numbers,
// so the cell is present exactly when p exceeds it, and raising p only ever adds cells.
export function fractalPercolation(M, depth, seed = 1) {
  const random = seededRandom(seed), levels = [new Float32Array([0])];
  for (let k = 1; k <= depth; k++) {
    const n = M ** k, prev = levels[k - 1], np = n / M, t = new Float32Array(n * n);
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) t[y * n + x] = Math.max(random(), prev[Math.floor(y / M) * np + Math.floor(x / M)]);
    levels.push(t);
  }
  return {M, depth, levels};
}
// How many cells are present at each level.
export function survivorCounts(sample, p) {
  return sample.levels.map(t => { let n = 0; for (let i = 0; i < t.length; i++) if (t[i] < p) n++; return n; });
}
// The dimension of the limit set when it is not empty: each cell has p·M² children on average, each 1/M the size.
export const percolationDimension = (M, p) => p * M * M > 1 ? 2 + Math.log(p) / Math.log(M) : NaN;
// The chance that nothing is left in the limit: the smallest solution of q = (1 − p + p·q)^(M²).
export function extinctionProbability(M, p) {
  if (p * M * M <= 1) return 1;
  let q = 0;
  for (let k = 0; k < 20000; k++) { const next = (1 - p + p * q) ** (M * M); if (Math.abs(next - q) < 1e-13) return next; q = next; }
  return q;
}
// The growth of the counts over the last levels, as a dimension: log(N_k / N_j) / log(M^(k − j)).
export function measuredDimension(counts, M, span = 3) {
  const k = counts.length - 1, j = Math.max(0, k - span);
  return counts[k] > 0 && counts[j] > 0 && k > j ? Math.log(counts[k] / counts[j]) / ((k - j) * Math.log(M)) : NaN;
}
// The present cells that are joined to the left side by a chain of present cells, each sharing a side
// with the next, and whether that chain reaches the right side.
export function leftCluster(sample, k, p) {
  const t = sample.levels[k], n = sample.M ** k, mask = new Uint8Array(n * n), stack = []; let reaches = false;
  for (let y = 0; y < n; y++) if (t[y * n] < p) { mask[y * n] = 1; stack.push(y * n); }
  while (stack.length) {
    const i = stack.pop(), x = i % n;
    if (x === n - 1) reaches = true;
    for (const j of [x < n - 1 ? i + 1 : -1, x > 0 ? i - 1 : -1, i + n, i - n]) if (j >= 0 && j < n * n && !mask[j] && t[j] < p) { mask[j] = 1; stack.push(j); }
  }
  return {mask, crosses: reaches};
}
export const crosses = (sample, k, p) => leftCluster(sample, k, p).crosses;
