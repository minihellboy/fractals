// Fractals at work: the numerical methods behind each exhibit, free of any drawing code.
import {seededRandom} from '../engine.mjs';
import {chaosGame} from '../ifs/engine.mjs';

// ---------- Measuring dimension ----------
// Least-squares slope of y against x.
export function slope(xs, ys) {
  const n = xs.length, mx = xs.reduce((a, b) => a + b, 0) / n, my = ys.reduce((a, b) => a + b, 0) / n;
  let num = 0, den = 0;
  for (let i = 0; i < n; i++) { num += (xs[i] - mx) * (ys[i] - my); den += (xs[i] - mx) ** 2; }
  return den ? num / den : NaN;
}
// Box counts of a binary image of side 2^k: how many boxes of each dyadic size meet the set.
export function boxCounts(grid, side) {
  const out = []; let cells = grid, n = side;
  for (let size = 1; ; size *= 2) {
    let count = 0; for (let i = 0; i < cells.length; i++) if (cells[i]) count++;
    out.push({size, count});
    if (n === 1) break;
    const half = n / 2, next = new Uint8Array(half * half);
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) if (cells[y * n + x]) next[(y >> 1) * half + (x >> 1)] = 1;
    cells = next; n = half;
  }
  return out;
}
// The box-counting dimension is the slope of log N(ε) against log(1/ε), fitted over a range of box sizes.
export function boxDimension(counts, {from = 2, to = 64} = {}) {
  const used = counts.filter(c => c.size >= from && c.size <= to && c.count > 0);
  return slope(used.map(c => -Math.log(c.size)), used.map(c => Math.log(c.count)));
}
export function rasterSegment(grid, side, x0, y0, x1, y1) {
  const steps = Math.max(1, Math.ceil(Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0)) * side * 2));
  for (let k = 0; k <= steps; k++) {
    const x = Math.floor((x0 + (x1 - x0) * k / steps) * side), y = Math.floor((y0 + (y1 - y0) * k / steps) * side);
    if (x >= 0 && x < side && y >= 0 && y < side) grid[(side - 1 - y) * side + x] = 1;
  }
}
export function rasterPolyline(points, side) {
  const grid = new Uint8Array(side * side);
  for (let k = 1; k < points.length; k++) rasterSegment(grid, side, points[k - 1][0], points[k - 1][1], points[k][0], points[k][1]);
  return grid;
}
export function rasterPoints(points, side) {
  const grid = new Uint8Array(side * side);
  for (let k = 0; k < points.length; k += 2) {
    const x = Math.floor(points[k] * side), y = Math.floor(points[k + 1] * side);
    if (x >= 0 && x < side && y >= 0 && y < side) grid[(side - 1 - y) * side + x] = 1;
  }
  return grid;
}
// The Koch curve as a polyline of 4^depth segments from (0, base) to (1, base).
export function kochCurve(depth, base = .3) {
  let points = [[0, base], [1, base]];
  for (let k = 0; k < depth; k++) {
    const next = [points[0]];
    for (let i = 1; i < points.length; i++) {
      const [ax, ay] = points[i - 1], [bx, by] = points[i], dx = (bx - ax) / 3, dy = (by - ay) / 3;
      next.push([ax + dx, ay + dy], [ax + 1.5 * dx - Math.sqrt(3) / 2 * dy, ay + 1.5 * dy + Math.sqrt(3) / 2 * dx], [ax + 2 * dx, ay + 2 * dy], [bx, by]);
    }
    points = next;
  }
  return points;
}
const gaussian = random => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
// A random coast by midpoint displacement: the graph of an approximate fractional Brownian motion
// with Hurst exponent H, whose dimension is 2 − H.
export function coastline(depth, H, seed = 3, amplitude = .22) {
  const random = seededRandom(seed), n = 2 ** depth, y = new Float64Array(n + 1);
  for (let step = n, scale = amplitude; step > 1; step /= 2, scale *= 2 ** -H)
    for (let i = step / 2; i < n; i += step) y[i] = (y[i - step / 2] + y[i + step / 2]) / 2 + scale * gaussian(random);
  return Array.from(y, (v, i) => [i / n, .5 + v]);
}
export const sampleAttractor = (maps, n = 400000, side = 512) => rasterPoints(chaosGame(maps, n, {burn: 40}).points, side);

// ---------- Diffusion-limited aggregation (Witten and Sander) ----------
// A Brownian path that starts at distance x·R from the centre of a circle of radius R, with x > 1, returns
// to the circle with probability 1. The angle φ between the start and the point of return has the density
// (1/2π)(x² − 1)/(x² − 2x cos φ + 1), the Poisson kernel. For u uniform in (−1, 1) this function draws φ
// from that density (Klimenkova, Menshutin and Shchur, arXiv:1811.03788).
export const returnAngle = (x, u) => 2 * Math.atan((x - 1) / (x + 1) * Math.tan(u * Math.PI / 2));
// Particles walk at random from far away and stick where they first touch the cluster. The rules follow
// standard practice as Loh describes it (arXiv:1407.2586):
//   · a walker starts at a uniformly random point of a launch circle just outside the cluster
//     (here the radius of the cluster plus 3; Loh quotes plus 5 as typical);
//   · far from the cluster it jumps in one step to the rim of the largest empty disc around it, which is
//     exact for a Brownian path; the jump ends between grid points and is rounded to the nearest one,
//     a small error that Loh also describes;
//   · a walker that strays far is not thrown away. Early programs killed it at 2 to 100 cluster radii and
//     launched a new one, which biases the cluster. It is put back on the launch circle at a point drawn
//     from the exact law of return. Klimenkova, Menshutin and Shchur call this the "killing-free" rule and
//     credit it to Menshutin and Shchur, Phys. Rev. E 73, 011407 (2006).
export function createDLA(side = 301, seed = 1) {
  const grid = new Uint32Array(side * side), c = (side - 1) / 2, random = seededRandom(seed), limit = c - 6;
  let count = 1, rmax = 1;
  grid[c * side + c] = 1;
  const taken = (x, y) => grid[y * side + x] !== 0;
  // Adds one particle. If an array is passed as `path`, it receives the positions [x, y] of the walker
  // that sticks, from its start on the launch circle to the site where it stays. Recording a path does
  // not change the cluster: the same random numbers are drawn either way.
  function add(path) {
    if (rmax >= limit) return false;
    for (;;) {
      let a = random() * 2 * Math.PI, x = c + (rmax + 3) * Math.cos(a), y = c + (rmax + 3) * Math.sin(a);
      if (path) { path.length = 0; path.push([x, y]); }
      for (;;) {
        const d = Math.hypot(x - c, y - c), launch = rmax + 3;
        if (d > Math.max(2 * launch, launch + 20)) {
          // wandered off: come back to the launch circle where a Brownian path from here would first meet it
          const b = Math.atan2(y - c, x - c) + returnAngle(d / launch, 2 * random() - 1);
          x = c + launch * Math.cos(b); y = c + launch * Math.sin(b);
          if (path) path.push([x, y]);
          continue;
        }
        if (d > rmax + 2.5) {
          // Far from the cluster a Brownian path first leaves any empty disc at a uniformly random
          // point of its rim, so the walker may jump there in one step.
          const jump = d - rmax - 1.5; a = random() * 2 * Math.PI; x += jump * Math.cos(a); y += jump * Math.sin(a);
          if (path) path.push([x, y]);
          continue;
        }
        const ix = Math.round(x), iy = Math.round(y);
        if (taken(ix + 1, iy) || taken(ix - 1, iy) || taken(ix, iy + 1) || taken(ix, iy - 1)) {
          if (path) path.push([ix, iy]);
          grid[iy * side + ix] = ++count; rmax = Math.max(rmax, Math.hypot(ix - c, iy - c)); return true;
        }
        const k = Math.floor(random() * 4); x = ix + (k === 0) - (k === 1); y = iy + (k === 2) - (k === 3);
        if (path) path.push([x, y]);
      }
    }
  }
  // N(r): how many particles lie within distance r of the seed. For a fractal cluster N(r) ∝ r^D.
  function massRadius() {
    const out = [], radii = []; for (let r = 2; r <= rmax; r *= 1.25) radii.push(r);
    const counts = radii.map(() => 0);
    for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) if (grid[y * side + x]) {
      const d = Math.hypot(x - c, y - c); for (let k = radii.length - 1; k >= 0 && radii[k] >= d; k--) counts[k]++;
    }
    radii.forEach((r, k) => out.push({r, n: counts[k]}));
    return out;
  }
  function dimension() {
    const used = massRadius().filter(m => m.r >= 4 && m.r <= .7 * rmax);
    return used.length >= 3 ? slope(used.map(m => Math.log(m.r)), used.map(m => Math.log(m.n))) : NaN;
  }
  return {grid, side, centre: c, add, massRadius, dimension, get count() { return count; }, get radius() { return rmax; }, get full() { return rmax >= limit; }};
}

// ---------- Percolation ----------
export const SITE_THRESHOLD = .592746; // site percolation on the square lattice
export function percolationField(side, seed = 11) {
  const random = seededRandom(seed), field = new Float32Array(side * side);
  for (let i = 0; i < field.length; i++) field[i] = random();
  return field;
}
// Occupy every site whose number is below p, then label nearest-neighbour clusters by union–find.
export function clusters(field, side, p) {
  const parent = new Int32Array(side * side).fill(-1);
  const find = i => { let root = i; while (parent[root] !== root) root = parent[root]; while (parent[i] !== root) { const next = parent[i]; parent[i] = root; i = next; } return root; };
  for (let i = 0; i < field.length; i++) if (field[i] < p) parent[i] = i;
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
    const i = y * side + x; if (parent[i] < 0) continue;
    if (x + 1 < side && parent[i + 1] >= 0) parent[find(i)] = find(i + 1);
    if (y + 1 < side && parent[i + side] >= 0) parent[find(i)] = find(i + side);
  }
  const label = new Int32Array(side * side).fill(-1), sizes = new Map();
  let occupied = 0;
  for (let i = 0; i < field.length; i++) if (parent[i] >= 0) { const root = find(i); label[i] = root; sizes.set(root, (sizes.get(root) || 0) + 1); occupied++; }
  let largest = -1, mass = 0;
  for (const [root, size] of sizes) if (size > mass) { mass = size; largest = root; }
  const top = new Set(); let spanning = -1;
  for (let x = 0; x < side; x++) if (label[x] >= 0) top.add(label[x]);
  for (let x = 0; x < side && spanning < 0; x++) { const l = label[(side - 1) * side + x]; if (l >= 0 && top.has(l)) spanning = l; }
  return {label, largest, mass, occupied, count: sizes.size, spanning};
}

// ---------- The Lorenz system ----------
export const lorenz = {sigma: 10, rho: 28, beta: 8 / 3};
const flow = ([x, y, z], {sigma, rho, beta}) => [sigma * (y - x), x * (rho - z) - y, x * y - beta * z];
// One fourth-order Runge–Kutta step.
export function lorenzStep(p, dt = .01, params = lorenz) {
  const add = (a, b, h) => [a[0] + h * b[0], a[1] + h * b[1], a[2] + h * b[2]];
  const k1 = flow(p, params), k2 = flow(add(p, k1, dt / 2), params), k3 = flow(add(p, k2, dt / 2), params), k4 = flow(add(p, k3, dt), params);
  return [p[0] + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]), p[1] + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]), p[2] + dt / 6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])];
}
export function lorenzPath(start, n, dt = .01, params = lorenz) {
  const out = new Float32Array(3 * n); let p = start;
  for (let k = 0; k < n; k++) { p = lorenzStep(p, dt, params); out[3 * k] = p[0]; out[3 * k + 1] = p[1]; out[3 * k + 2] = p[2]; }
  return out;
}

// ---------- Space-filling orders ----------
// Position of the d-th cell along the Hilbert curve of a 2^order × 2^order grid, and its inverse.
export function hilbertPoint(order, d) {
  let x = 0, y = 0;
  for (let s = 1, t = d; s < 2 ** order; s *= 2, t = Math.floor(t / 4)) {
    const rx = 1 & (t >> 1), ry = 1 & (t ^ rx);
    if (!ry) { if (rx) { x = s - 1 - x; y = s - 1 - y; } [x, y] = [y, x]; }
    x += s * rx; y += s * ry;
  }
  return [x, y];
}
export function hilbertIndex(order, x, y) {
  const n = 2 ** order; let d = 0;
  for (let s = n / 2; s >= 1; s /= 2) {
    const rx = (x & s) > 0 ? 1 : 0, ry = (y & s) > 0 ? 1 : 0;
    d += s * s * ((3 * rx) ^ ry);
    if (!ry) { if (rx) { x = n - 1 - x; y = n - 1 - y; } [x, y] = [y, x]; }
  }
  return d;
}
// Z-order (Morton order): interleave the bits of x and y.
export function mortonIndex(order, x, y) {
  let d = 0; for (let k = 0; k < order; k++) d += ((x >> k & 1) << (2 * k)) + ((y >> k & 1) << (2 * k + 1));
  return d;
}
export const rowIndex = (order, x, y) => y * 2 ** order + x;
export const orderings = {hilbert: hilbertIndex, morton: mortonIndex, rows: rowIndex};
// A range query reads the cells of a window. Along a one-dimensional order they form this many
// unbroken runs of consecutive indices: one disk seek, or one index range scan, per run.
export function runs(indexOf, order, x0, y0, w, h) {
  const ids = [];
  for (let y = y0; y < y0 + h; y++) for (let x = x0; x < x0 + w; x++) ids.push(indexOf(order, x, y));
  ids.sort((a, b) => a - b);
  let count = 1; for (let k = 1; k < ids.length; k++) if (ids[k] !== ids[k - 1] + 1) count++;
  return count;
}
// If the cells are stored in pages of `pageSize` consecutive indices, the window touches this many pages.
export function pagesTouched(indexOf, order, x0, y0, w, h, pageSize) {
  const pages = new Set();
  for (let y = y0; y < y0 + h; y++) for (let x = x0; x < x0 + w; x++) pages.add(Math.floor(indexOf(order, x, y) / pageSize));
  return pages.size;
}
// A measure (runs or pagesTouched) averaged over every position of a w × h window.
export function averageOver(measure, indexOf, order, w, h, ...rest) {
  const n = 2 ** order; let total = 0, positions = 0;
  for (let y = 0; y + h <= n; y++) for (let x = 0; x + w <= n; x++) { total += measure(indexOf, order, x, y, w, h, ...rest); positions++; }
  return total / positions;
}

// ---------- Fractal terrain ----------
// The diamond–square algorithm on a (2^n + 1)² grid. The size of a random offset follows the law of
// fractional Brownian motion: it is proportional to (distance to the points that are averaged)^H.
// A centre lies step/√2 from its four corners and an edge midpoint lies step/2 from its neighbours,
// so the offsets shrink by 2^(−H/2) from the first half of a level to the second, and by 2^(−H) per level.
// The result approximates a fractional Brownian surface of Hurst exponent H and dimension 3 − H.
export function diamondSquare(n, H, seed = 5) {
  const size = 2 ** n + 1, h = new Float32Array(size * size), random = seededRandom(seed), at = (x, y) => h[y * size + x];
  for (const [x, y] of [[0, 0], [size - 1, 0], [0, size - 1], [size - 1, size - 1]]) h[y * size + x] = .3 * gaussian(random);
  for (let step = size - 1, scale = 1; step > 1; step /= 2, scale *= 2 ** -H) {
    const half = step / 2;
    for (let y = half; y < size; y += step) for (let x = half; x < size; x += step)
      h[y * size + x] = (at(x - half, y - half) + at(x + half, y - half) + at(x - half, y + half) + at(x + half, y + half)) / 4 + scale * gaussian(random);
    for (let y = 0; y < size; y += half) for (let x = (y / half) % 2 ? 0 : half; x < size; x += step) {
      let sum = 0, k = 0;
      if (x >= half) { sum += at(x - half, y); k++; } if (x + half < size) { sum += at(x + half, y); k++; }
      if (y >= half) { sum += at(x, y - half); k++; } if (y + half < size) { sum += at(x, y + half); k++; }
      h[y * size + x] = sum / k + scale * 2 ** (-H / 2) * gaussian(random);
    }
  }
  let lo = Infinity, hi = -Infinity; for (const v of h) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
  for (let i = 0; i < h.length; i++) h[i] = (h[i] - lo) / (hi - lo);
  return {heights: h, size};
}

// The fast Fourier transform of a complex sequence whose length is a power of 2, in place.
// With inverse = true the sign of the exponent is reversed; no factor 1/n is applied.
export function fft(re, im, inverse = false) {
  const n = re.length;
  for (let i = 1, j = 0; i < n; i++) {
    let bit = n >> 1; for (; j & bit; bit >>= 1) j ^= bit; j ^= bit;
    if (i < j) { let t = re[i]; re[i] = re[j]; re[j] = t; t = im[i]; im[i] = im[j]; im[j] = t; }
  }
  for (let len = 2; len <= n; len *= 2) {
    const a = (inverse ? 2 : -2) * Math.PI / len, wr = Math.cos(a), wi = Math.sin(a);
    for (let i = 0; i < n; i += len) {
      let cr = 1, ci = 0;
      for (let k = 0; k < len / 2; k++) {
        const p = i + k, q = p + len / 2, tr = re[q] * cr - im[q] * ci, ti = re[q] * ci + im[q] * cr;
        re[q] = re[p] - tr; im[q] = im[p] - ti; re[p] += tr; im[p] += ti;
        const next = cr * wr - ci * wi; ci = cr * wi + ci * wr; cr = next;
      }
    }
  }
}
// Spectral synthesis: a random surface on an N × N grid with a prescribed power spectrum. A fractional
// Brownian surface has power proportional to 1/f^(2H + 2) at the frequency f (in d dimensions the exponent
// is 2H + d). So each Fourier coefficient is a complex Gaussian number of size f^−(H + 1), and one inverse
// transform gives the surface. The result is periodic: it repeats with period N in both directions.
// The same random numbers are drawn for every H.
// Source: the method is the spectral synthesis of Peitgen and Saupe (The Science of Fractal Images, 1988).
// The exponent β = E + 2H in E dimensions is quoted from Bates, Whitworth and Lomax (arXiv:2002.05506).
export function spectralField(N, H, seed = 5) {
  const random = seededRandom(seed), re = new Float64Array(N * N), im = new Float64Array(N * N), row = new Float64Array(N), rowIm = new Float64Array(N);
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
    const kx = x < N / 2 ? x : x - N, ky = y < N / 2 ? y : y - N, f = Math.hypot(kx, ky), a = gaussian(random), b = gaussian(random);
    if (f) { const size = f ** -(H + 1); re[y * N + x] = size * a; im[y * N + x] = size * b; }
  }
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) { row[x] = re[y * N + x]; rowIm[x] = im[y * N + x]; }
    fft(row, rowIm, true); for (let x = 0; x < N; x++) { re[y * N + x] = row[x]; im[y * N + x] = rowIm[x]; }
  }
  for (let x = 0; x < N; x++) {
    for (let y = 0; y < N; y++) { row[y] = re[y * N + x]; rowIm[y] = im[y * N + x]; }
    fft(row, rowIm, true); for (let y = 0; y < N; y++) re[y * N + x] = row[y];
  }
  return re;   // the real part of a field with independent coefficients has the same spectrum
}
// A landscape of (2^n + 1)² heights cut out of a periodic field that is `periods` times as wide, with every
// `stride`-th point taken. Bates, Whitworth and Lomax remove the period in the same way: they make the
// field four times as wide as the part they keep. The window is small against the period, so the repeat does not show, and the
// grid of the field is finer than the grid of the landscape, so the smallest steps are not cut short.
export function spectralSurface(n, H, seed = 5, {periods = 4, stride = 2} = {}) {
  const size = 2 ** n + 1, N = 2 ** n * stride * periods, field = spectralField(N, H, seed), h = new Float32Array(size * size);
  let lo = Infinity, hi = -Infinity;
  for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) { const v = field[(y * stride % N) * N + x * stride % N]; h[y * size + x] = v; if (v < lo) lo = v; if (v > hi) hi = v; }
  for (let i = 0; i < h.length; i++) h[i] = (h[i] - lo) / (hi - lo);
  return {heights: h, size};
}
// The Hurst exponent that a landscape really has: the mean square difference of two heights at distance
// d grows like d^(2H). The slope is fitted over distances of 1, 2, 4 and 8 grid steps, along rows and columns.
export function measuredHurst({heights, size}, lags = [1, 2, 4, 8]) {
  const mean = lags.map(l => {
    let sum = 0, count = 0;
    for (let y = 0; y < size; y++) for (let x = 0; x + l < size; x++) { sum += (heights[y * size + x + l] - heights[y * size + x]) ** 2 + (heights[(x + l) * size + y] - heights[x * size + y]) ** 2; count += 2; }
    return sum / count;
  });
  return slope(lags.map(Math.log), mean.map(Math.log)) / 2;
}

// ---------- Fractal image compression (partitioned IFS, after Jacquin) ----------
// The eight symmetries of a square block: source coordinates of the pixel that lands on (x, y).
const symmetry = (k, x, y, n) => { const m = n - 1; return [[x, y], [m - y, x], [m - x, m - y], [y, m - x], [m - x, y], [y, x], [x, m - y], [m - y, m - x]][k]; };
export const S_LEVELS = 32, S_MAX = .9, O_LEVELS = 128, O_MIN = -256, O_STEP = 6;
const quantS = s => { const k = Math.round((Math.max(-S_MAX, Math.min(S_MAX, s)) + S_MAX) / (2 * S_MAX) * (S_LEVELS - 1)); return -S_MAX + k * 2 * S_MAX / (S_LEVELS - 1); };
const quantO = o => O_MIN + Math.max(0, Math.min(O_LEVELS - 1, Math.round((o - O_MIN) / O_STEP))) * O_STEP;
// A domain block is twice the size of a range block; it is averaged down 2 × 2 and turned by a symmetry.
function domainBlock(image, side, R, dx, dy, k, scale, out, offset) {
  const B = R * scale;
  for (let y = 0; y < B; y++) for (let x = 0; x < B; x++) {
    const [sx, sy] = symmetry(k, x, y, B), px = dx * scale + 2 * sx, py = dy * scale + 2 * sy, i = py * side + px;
    out[offset + y * B + x] = (image[i] + image[i + 1] + image[i + side] + image[i + side + 1]) / 4;
  }
}
// Every candidate (domain position × symmetry), shrunk to range size, with the sums the search needs.
export function prepareDomains(image, side, R) {
  const m = side / R - 1, n = R * R, count = m * m * 8, pixels = new Float32Array(count * n), sum = new Float32Array(count), sum2 = new Float32Array(count);
  for (let j = 0; j < m; j++) for (let i = 0; i < m; i++) for (let k = 0; k < 8; k++) {
    const c = (j * m + i) * 8 + k; domainBlock(image, side, R, i * R, j * R, k, 1, pixels, c * n);
    let a = 0, b = 0; for (let q = 0; q < n; q++) { const v = pixels[c * n + q]; a += v; b += v * v; }
    sum[c] = a; sum2[c] = b;
  }
  return {pixels, sum, sum2, count, m, n};
}
// The best affine match r ≈ s·d + o for the range block of side R with its corner at (rx, ry), with
// |s| ≤ 0.9 so that decoding contracts. `error` is the squared error summed over the block.
function bestMatch(pre, image, side, R, rx, ry) {
  const {pixels, sum, sum2, count, n} = pre, r = new Float32Array(n);
  let sr = 0, sr2 = 0;
  for (let y = 0; y < R; y++) for (let x = 0; x < R; x++) { const v = image[(ry + y) * side + rx + x]; r[y * R + x] = v; sr += v; sr2 += v * v; }
  let best = null, bestError = Infinity;
  for (let c = 0; c < count; c++) {
    let dr = 0; const base = c * n; for (let q = 0; q < n; q++) dr += pixels[base + q] * r[q];
    const den = n * sum2[c] - sum[c] * sum[c], s = quantS(den > 1e-6 ? (n * dr - sum[c] * sr) / den : 0), o = quantO((sr - s * sum[c]) / n);
    const error = sr2 + s * (s * sum2[c] - 2 * dr + 2 * o * sum[c]) + o * (n * o - 2 * sr);
    if (error < bestError) { bestError = error; best = {domain: c >> 3, symmetry: c & 7, s, o}; }
  }
  return {...best, error: bestError};
}
export function encodeRange(pre, image, side, R, index) {
  const per = side / R, {error, ...code} = bestMatch(pre, image, side, R, (index % per) * R, Math.floor(index / per) * R);
  return code;
}
export function encodePIFS(image, side, R) {
  const pre = prepareDomains(image, side, R), codes = [];
  for (let index = 0; index < (side / R) ** 2; index++) codes.push(encodeRange(pre, image, side, R, index));
  return {side, R, codes};
}
// Decoding applies the stored transformation over and over. It is a contraction of the space of images,
// so every starting image converges to the same picture. `scale` decodes at a multiple of the original size.
export function decodeStep({side, R, codes}, current, scale = 1) {
  const S = side * scale, B = R * scale, per = side / R, m = per - 1, next = new Float32Array(S * S), block = new Float32Array(B * B);
  codes.forEach((code, index) => {
    domainBlock(current, S, R, (code.domain % m) * R, Math.floor(code.domain / m) * R, code.symmetry, scale, block, 0);
    const rx = (index % per) * B, ry = Math.floor(index / per) * B;
    for (let y = 0; y < B; y++) for (let x = 0; x < B; x++) next[(ry + y) * S + rx + x] = code.s * block[y * B + x] + code.o;
  });
  return next;
}
// Quadtree partition, built from the top down as the review of Wohlberg and de Jager describes it (IEEE
// Trans. Image Processing 8, 1999, section II-B, which refers to chapter 3 of Fisher's book): start with
// range blocks of side `max`. Where no match of a block is better than a threshold, cut the block into four
// and try again, down to the side `min`. Here the threshold is a root-mean-square error of `tolerance`
// grey levels. Smooth parts of the image keep large blocks and busy parts get small ones. The domain
// blocks of each size lie on a grid whose step is the range size, which is half the width of a domain
// block; the review names this step and the full width as the usual choices.
// quadtreeStart prepares the work, quadtreeAdvance does some of it, so that a page can stay responsive.
export function quadtreeStart(image, side, {max = 16, min = 4, tolerance = 8} = {}) {
  const queue = [];
  for (let y = side - max; y >= 0; y -= max) for (let x = side - max; x >= 0; x -= max) queue.push({x, y, size: max});
  return {image, side, max, min, tolerance, queue, leaves: [], domains: new Map(), treeBits: 0, covered: 0};
}
// Works on `blocks` blocks and returns true when the whole image is covered.
export function quadtreeAdvance(state, blocks = 1) {
  const {image, side, min, tolerance, queue, leaves, domains} = state;
  for (; blocks > 0 && queue.length; blocks--) {
    const {x, y, size} = queue.pop();
    if (!domains.has(size)) domains.set(size, prepareDomains(image, side, size));
    const match = bestMatch(domains.get(size), image, side, size, x, y), rms = Math.sqrt(Math.max(0, match.error) / (size * size));
    if (size > min) state.treeBits++;   // one bit for each block that could be cut: was it cut or not?
    if (size > min && rms > tolerance) { const h = size / 2; queue.push({x: x + h, y: y + h, size: h}, {x, y: y + h, size: h}, {x: x + h, y, size: h}, {x, y, size: h}); }
    else { leaves.push({x, y, size, domain: match.domain, symmetry: match.symmetry, s: match.s, o: match.o}); state.covered += size * size; }
  }
  return queue.length === 0;
}
export const quadtreeCode = ({side, max, min, tolerance, leaves, treeBits}) => ({side, max, min, tolerance, leaves, treeBits});
export function encodeQuadtree(image, side, options) {
  const state = quadtreeStart(image, side, options);
  while (!quadtreeAdvance(state, 64));
  return quadtreeCode(state);
}
// One decoding pass of a quadtree code. Each block is s times its shrunken domain block plus o, as before.
export function decodeQuadtreeStep({side, leaves}, current, scale = 1) {
  const S = side * scale, next = new Float32Array(S * S), blocks = new Map();
  for (const leaf of leaves) {
    const R = leaf.size, B = R * scale, m = side / R - 1;
    if (!blocks.has(B)) blocks.set(B, new Float32Array(B * B));
    const block = blocks.get(B);
    domainBlock(current, S, R, (leaf.domain % m) * R, Math.floor(leaf.domain / m) * R, leaf.symmetry, scale, block, 0);
    const rx = leaf.x * scale, ry = leaf.y * scale;
    for (let y = 0; y < B; y++) for (let x = 0; x < B; x++) next[(ry + y) * S + rx + x] = leaf.s * block[y * B + x] + leaf.o;
  }
  return next;
}
// Bits of a quadtree code: for each block its map (the number of domain positions depends on the size
// of the block), and one bit for each block that could have been cut.
export const quadtreeBits = code => code.leaves.reduce((bits, leaf) => bits + bitsPerBlock(code.side, leaf.size), 0) + code.treeBits;
export function psnr(a, b) {
  let e = 0; for (let i = 0; i < a.length; i++) { const d = Math.max(0, Math.min(255, a[i])) - b[i]; e += d * d; }
  return e ? 10 * Math.log10(255 * 255 * a.length / e) : Infinity;
}
// Bits stored per range block: which domain, which symmetry, contrast, brightness.
export const bitsPerBlock = (side, R) => Math.ceil(Math.log2((side / R - 1) ** 2)) + 3 + Math.log2(S_LEVELS) + Math.log2(O_LEVELS);
// A synthetic landscape to compress: sky, sun, three fractal ridges, rippled water.
export function testImage(side = 128, seed = 9) {
  const image = new Float32Array(side * side), random = seededRandom(seed), horizon = Math.round(side * .7);
  const ridges = [[.38, 150, 4], [.5, 105, 6], [.6, 62, 8]].map(([level, shade, s]) => ({shade, line: coastline(Math.round(Math.log2(side)), .72, s, .1).map(p => (level + (p[1] - .5)) * side)}));
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
    let v = 236 - 70 * y / horizon;
    if (Math.hypot(x - side * .74, y - side * .2) < side * .085) v = 252;
    for (const {shade, line} of ridges) if (y > line[x]) v = shade + 26 * (y - line[x]) / side;
    if (y >= horizon) { const depth = (y - horizon) / (side - horizon); v = 96 - 46 * depth + 26 * Math.sin(y * 1.9 + 3 * Math.sin(x * .09)) * (1 - depth * .5); }
    image[y * side + x] = Math.max(0, Math.min(255, v + 5 * (random() - .5)));
  }
  return image;
}

// ---------- Signed distance fields, sphere tracing, and Walk on Spheres (Muller 1956; Sawhney & Crane 2020) ----------
export const sdCircle2D = ([x, y], [cx, cy], r) => Math.hypot(x - cx, y - cy) - r;
export function sdBox2D([x, y], [cx, cy], [hx, hy]) {
  const dx = Math.abs(x - cx) - hx, dy = Math.abs(y - cy) - hy;
  return Math.hypot(Math.max(dx, 0), Math.max(dy, 0)) + Math.min(Math.max(dx, dy), 0);
}
export function sminPoly(a, b, k = .12) {
  const h = Math.max(k - Math.abs(a - b), 0) / k;
  return Math.min(a, b) - h * h * k * .25;
}
// Exact symmetric centers for stages 1..3 of a 2D Sierpiński carpet's removed squares inside [−0.9, 0.9]²,
// collapsed into the fundamental octant x ≥ y ≥ 0 so 73 squares evaluate as 13 exact box distances.
const CARPET_PILLARS = (() => {
  const out = [{c: [0, 0], h: .3}];
  const step2 = .6, h2 = .1;
  out.push({c: [step2, 0], h: h2}, {c: [step2, step2], h: h2});
  const base3 = [-.6, 0, .6], sub3 = [-.2, 0, .2], h3 = 1 / 30;
  const seen = new Set();
  for (const bx of base3) for (const by of base3) {
    if (bx === 0 && by === 0) continue;
    for (const sx of sub3) for (const sy of sub3) {
      if (sx === 0 && sy === 0) continue;
      let cx = Math.abs(bx + sx), cy = Math.abs(by + sy);
      if (cx < cy) [cx, cy] = [cy, cx];
      const key = `${Math.round(cx * 1000)},${Math.round(cy * 1000)}`;
      if (!seen.has(key)) { seen.add(key); out.push({c: [cx, cy], h: h3}); }
    }
  }
  return out;
})();

// Strict Koebe lower bound to Douady's rabbit (c = −0.123 + 0.745i), scaled to fit inside the unit disc.
function rabbitKoebeDE([x, y], scale = 1.65, maxIter = 80) {
  let zx = x * scale, zy = y * scale, dx = 1, dy = 0, r2 = zx * zx + zy * zy;
  const cx = -0.123, cy = 0.745;
  for (let n = 0; n < maxIter; n++) {
    const ndx = 2 * (zx * dx - zy * dy); dy = 2 * (zx * dy + zy * dx); dx = ndx;
    const nzx = zx * zx - zy * zy + cx; zy = 2 * zx * zy + cy; zx = nzx;
    r2 = zx * zx + zy * zy;
    if (r2 > 1e6) {
      const steps = n + 1, logR = .5 * Math.log(r2), dd = dx * dx + dy * dy;
      const de = dd > 0 ? Math.sqrt(r2 / dd) * logR : 0;
      const G = Math.exp(Math.log(logR) - steps * Math.LN2);
      const ratio = G > 1e-8 ? -Math.expm1(-2 * G) / (4 * G) : .5 * (1 - G);
      return de * ratio / scale;
    }
  }
  return 0;
}

// Three 2D bounded domains Ω ⊂ [−1, 1]². Each oracle returns:
//   d: safe positive distance to ∂Ω inside Ω (≤ 0 outside Ω or inside an obstacle),
//   part: 'outer' or 'inner' indicating which boundary component is closest.
export const fieldDomains = {
  csg: {
    name: 'CSG chamber',
    note: 'A disc-shaped room with a square, a bar and a disc inside it, joined by a smooth minimum. The smooth minimum still never changes faster than the distance.',
    sdf(p) {
      const outer = .94 - Math.hypot(p[0], p[1]);
      const dBox = sdBox2D(p, [-.28, .18], [.21, .21]);
      const dCirc = sdCircle2D(p, [.32, -.18], .22);
      const dBar = sdBox2D(p, [.12, .38], [.26, .07]);
      const inner = sminPoly(dBox, Math.min(dCirc, dBar), .12);
      return outer < inner ? {d: outer, part: 'outer'} : {d: inner, part: 'inner'};
    }
  },
  carpet: {
    name: 'Sierpiński carpet',
    note: 'The first three stages of the Sierpiński carpet: 73 square holes. The symmetry of the square reduces them to 13 exact distances to boxes.',
    sdf(p) {
      const outer = .95 - Math.max(Math.abs(p[0]), Math.abs(p[1]));
      let ax = Math.abs(p[0]), ay = Math.abs(p[1]);
      if (ax < ay) [ax, ay] = [ay, ax];
      let inner = Infinity;
      for (const {c, h} of CARPET_PILLARS) {
        const d = sdBox2D([ax, ay], c, [h, h]);
        if (d < inner) inner = d;
      }
      return outer < inner ? {d: outer, part: 'outer'} : {d: inner, part: 'inner'};
    }
  },
  julia: {
    name: 'Douady’s rabbit',
    note: 'The filled Julia set of Douady’s rabbit inside a disc. The step is the proved lower bound from Koebe’s quarter theorem.',
    sdf(p) {
      const outer = .95 - Math.hypot(p[0], p[1]);
      const inner = rabbitKoebeDE(p);
      return outer < inner ? {d: outer, part: 'outer'} : {d: inner, part: 'inner'};
    }
  }
};

// Deterministic 2D sphere tracing along a ray inside a bounded domain Ω.
export function sphereTraceField(domainKey, origin, dir, {maxSteps = 48, eps = 2e-3, maxDist = 2.4} = {}) {
  const oracle = fieldDomains[domainKey].sdf;
  const len = Math.hypot(dir[0], dir[1]) || 1, u = [dir[0] / len, dir[1] / len];
  const steps = [];
  let t = 0, hit = false, part = 'outer';
  for (let i = 0; i < maxSteps && t < maxDist; i++) {
    const p = [origin[0] + u[0] * t, origin[1] + u[1] * t];
    const q = oracle(p);
    steps.push({p, t, r: Math.max(0, q.d), part: q.part});
    if (q.d <= eps) { hit = true; part = q.part; break; }
    t += q.d;
  }
  return {steps, hit, part, distance: t};
}
// Cone-traced soft shadow visibility (returns min_t clamp(k·d/t, 0, 1)) along a light ray.
export function softShadowField(domainKey, origin, lightDir, {k = 8, maxSteps = 48, eps = 2e-3, maxDist = 2.0} = {}) {
  const oracle = fieldDomains[domainKey].sdf;
  const len = Math.hypot(lightDir[0], lightDir[1]) || 1, u = [lightDir[0] / len, lightDir[1] / len];
  let t = .012, res = 1, ph = 1e9;
  for (let i = 0; i < maxSteps && t < maxDist; i++) {
    const q = oracle([origin[0] + u[0] * t, origin[1] + u[1] * t]);
    if (q.part === 'outer') break; // escaped to sky
    if (q.d < eps) return 0;
    const y = q.d * q.d / (2 * ph), d = Math.sqrt(Math.max(0, q.d * q.d - y * y));
    res = Math.min(res, k * d / Math.max(1e-5, t - y));
    ph = q.d;
    t += Math.max(.004, q.d);
  }
  return Math.max(0, Math.min(1, res));
}
// 5-tap normal-stepped porosity / ambient occlusion probe along unit direction n.
export function porosityAOField(domainKey, p, n) {
  const oracle = fieldDomains[domainKey].sdf;
  let occ = 0, weight = 1;
  for (let i = 0; i < 5; i++) {
    const h = .02 + .04 * i;
    const d = Math.max(0, oracle([p[0] + n[0] * h, p[1] + n[1] * h]).d);
    occ += (h - d) * weight;
    weight *= .7;
  }
  return Math.max(0, Math.min(1, 1 - 2.6 * occ));
}
// Walk on Spheres (Muller 1956; Sawhney & Crane 2020): solve Δu = 0 on Ω with zero mesh!
// Each step queries the safe distance bound R = d(x, ∂Ω) and jumps straight to a uniform random point on ∂B(x, R).
// boundaryMode: 'conductor' (u = 1 on inner fractal, u = 0 on outer wall) or 'linear' (exact harmonic u(x,y) = (x+1)/2).
export function boundaryValue(p, part, boundaryMode = 'conductor') {
  if (boundaryMode === 'linear') return .5 * (p[0] + 1);
  return part === 'inner' ? 1 : 0;
}
export function walkOnSpheres(domainKey, start, random, {eps = 4e-3, maxSteps = 96, boundaryMode = 'conductor'} = {}) {
  const oracle = fieldDomains[domainKey].sdf;
  let p = [start[0], start[1]];
  const path = [];
  for (let i = 0; i < maxSteps; i++) {
    const q = oracle(p);
    const r = Math.max(0, q.d);
    path.push({p: [p[0], p[1]], r, part: q.part});
    if (r <= eps) return {path, value: boundaryValue(p, q.part, boundaryMode), part: q.part, steps: i + 1, converged: true};
    const a = random() * 2 * Math.PI;
    p = [p[0] + r * Math.cos(a), p[1] + r * Math.sin(a)];
  }
  const last = oracle(p);
  return {path, value: boundaryValue(p, last.part, boundaryMode), part: last.part, steps: maxSteps, converged: false};
}
export function wosEstimate(domainKey, start, walks = 128, {seed = 2026, eps = 4e-3, maxSteps = 96, boundaryMode = 'conductor'} = {}) {
  const random = seededRandom(seed);
  let sum = 0, sum2 = 0, innerHits = 0, totalSteps = 0, sampleWalk = null;
  for (let k = 0; k < walks; k++) {
    const w = walkOnSpheres(domainKey, start, random, {eps, maxSteps, boundaryMode});
    if (k === 0) sampleWalk = w;
    sum += w.value; sum2 += w.value * w.value; totalSteps += w.steps;
    if (w.part === 'inner') innerHits++;
  }
  const mean = sum / walks, variance = Math.max(0, sum2 / walks - mean * mean);
  return {mean, stderr: Math.sqrt(variance / walks), innerFraction: innerHits / walks, meanSteps: totalSteps / walks, sampleWalk};
}
