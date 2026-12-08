// The overview: one small live picture for each chapter, drawn by that chapter's own engine.
// A picture runs only while it is on the screen, and all of them share one time budget per frame.
import {PAPER, BLUE, OCHRE, RED, hues, reducedMotion} from '../book.mjs';
import {seededRandom, chaosPoints} from '../engine.mjs';
import {chaosGame} from '../ifs/engine.mjs';
import {presets as ifsPresets} from '../ifs/presets.mjs';
import {backwardOrbit} from '../julia/engine.mjs';
import {chaosGame3} from '../space/engine.mjs';
import {presets as spacePresets} from '../space/presets.mjs';
import {kochCurve, rasterPolyline, createDLA, percolationField, clusters, lorenzPath, hilbertPoint, diamondSquare, testImage, prepareDomains, encodeRange, decodeStep} from '../work/engine.mjs';
import {sample as sampleSet, buildNets} from '../data/engine-search.mjs';
import {henonSeries} from '../data/engine-attractor.mjs';
import {logistic} from '../chaos/engine-cobweb.mjs';
import {henon} from '../chaos/engine-fold.mjs';
import {cascade} from '../data/engine-spectrum.mjs';
import {stages, PRESETS as INTERPOLATION} from '../data/engine-interpolate.mjs';
import {subdivide} from '../data/engine-subdivide.mjs';
import {carpet, rasterCarpet, sequenceIndex, rasterOverlap, kochPoint, lift} from '../zoom/engine.mjs';
import {bernoulliHistogram, fatGasketDensity} from '../overlaps/engine.mjs';
import {perronTree, needle} from '../projections/engine.mjs';
import {sampleGraph, closeUp, columnRanges, sliceGrid} from '../open/engine.mjs';
import {brownianPath, walkTrace, outsideOf, frontierOf, wilson, branch, drivingMotion, sleTrace, hexField, hexColour, hexCentre, explorationPath, fractalPercolation} from '../chance/engine.mjs';

const INK = '#20262a', LINE = '#d9d8d0', GREY = '#8d969f', P = [255, 254, 250], B = hues[0], DEEP = [30, 56, 118], WASH = [221, 230, 245];
const c2 = canvas => canvas.getContext('2d');
const wipe = (ctx, W, H) => { ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); };
const smooth = t => t * t * (3 - 2 * t);
const mix = (a, b, k) => [a[0] + (b[0] - a[0]) * k, a[1] + (b[1] - a[1]) * k, a[2] + (b[2] - a[2]) * k];
const rgba = (c, alpha = 1) => `rgba(${Math.round(c[0])},${Math.round(c[1])},${Math.round(c[2])},${alpha})`;
// A cycle runs for `run` seconds and then rests: `at` goes from 0 to 1 and stays there, `turn` counts the cycles.
const cycle = (t, run, rest = 0) => { const u = t % (run + rest); return {turn: Math.floor(t / (run + rest)), at: Math.min(1, u / run)}; };
// A small picture of n × m cells, enlarged onto the canvas.
function cells(canvas, n, m = n) {
  const small = document.createElement('canvas'); small.width = n; small.height = m;
  const sc = small.getContext('2d'), image = sc.createImageData(n, m), ctx = c2(canvas), data = image.data;
  return {data, set(i, c) { data[4 * i] = c[0]; data[4 * i + 1] = c[1]; data[4 * i + 2] = c[2]; data[4 * i + 3] = 255; },
    // crop = [x, y, width, height] shows only that part of the small picture
    show(soft = false, crop = [0, 0, n, m]) { sc.putImageData(image, 0, 0); ctx.imageSmoothingEnabled = soft; ctx.drawImage(small, ...crop, 0, 0, canvas.width, canvas.height); }};
}
// Where to draw a set of points [x, y, x, y, …] so that it fills the canvas with a margin.
function fit(points, W, H, margin = 22) {
  let x0 = Infinity, x1 = -Infinity, y0 = Infinity, y1 = -Infinity;
  for (let i = 0; i < points.length; i += 2) { x0 = Math.min(x0, points[i]); x1 = Math.max(x1, points[i]); y0 = Math.min(y0, points[i + 1]); y1 = Math.max(y1, points[i + 1]); }
  const s = Math.min((W - 2 * margin) / (x1 - x0), (H - 2 * margin) / (y1 - y0)), ox = (W - s * (x1 - x0)) / 2, oy = (H - s * (y1 - y0)) / 2;
  return {s, x: x => ox + (x - x0) * s, y: y => oy + (y1 - y) * s};
}
const ifs = id => ifsPresets.find(p => p.id === id).maps;
const anims = {};

// ---------- IFS ----------
// The chaos game for one or several systems in turn. Points are coloured by the map that made them.
function chaosTile(canvas, ids, {total, run, rest}) {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, styles = hues.map(h => rgba(h, .78));
  const systems = ids.map(id => ({maps: ifs(id), view: fit(chaosGame(ifs(id), 5000, {burn: 60, seed: 3}).points, W, H)}));
  let turn = -1, drawn = 0, at = [.5, .5], seed = 11;
  return {still: run, step(t) {
    const c = cycle(t, run, rest), {maps, view} = systems[c.turn % systems.length], target = Math.floor(total * c.at);
    if (c.turn !== turn || target < drawn) { turn = c.turn; drawn = 0; at = [.5, .5]; wipe(ctx, W, H); }
    while (drawn < target) {
      const n = Math.min(5000, target - drawn), {points, last} = chaosGame(maps, n, {start: at, seed: seed++, burn: drawn ? 0 : 30});
      for (let k = 0; k < n; k++) { ctx.fillStyle = styles[last[k] % styles.length]; ctx.fillRect(view.x(points[2 * k]), view.y(points[2 * k + 1]), 1.4, 1.4); }
      at = [points[2 * n - 2], points[2 * n - 1]]; drawn += n;
    }
  }};
}
anims.fern = canvas => chaosTile(canvas, ['fern'], {total: 80000, run: 20, rest: 5});
anims.classics = canvas => chaosTile(canvas, ['dragon', 'levy', 'tree', 'pentaflake', 'vicsek'], {total: 30000, run: 3.2, rest: 2.2});
// The Hutchinson operator: a square, its three images, their nine images, and so on.
anims.hutch = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, maps = ifs('gasket'), sample = chaosGame(maps, 3000, {burn: 40}).points;
  const view = fit([...sample, 0, 0, 1, 1], W, H, 26), corners = [[0, 0], [1, 0], [1, 1], [0, 1]]; let shown = -1;
  const after = (m, f) => [m[0] * f[0] + m[1] * f[2], m[0] * f[1] + m[1] * f[3], m[2] * f[0] + m[3] * f[2], m[2] * f[1] + m[3] * f[3], m[0] * f[4] + m[1] * f[5] + m[4], m[2] * f[4] + m[3] * f[5] + m[5]];
  return {still: 7, step(t) {
    const depth = Math.min(7, Math.floor(cycle(t, 8, 2.5).at * 8)); if (depth === shown) return; shown = depth;
    wipe(ctx, W, H); ctx.fillStyle = rgba(B, .9); ctx.beginPath();
    (function walk(m, d) {
      if (d) { for (const f of maps) walk(after(m, f), d - 1); return; }
      corners.forEach(([x, y], k) => { const px = view.x(m[0] * x + m[1] * y + m[4]), py = view.y(m[2] * x + m[3] * y + m[5]); if (k) ctx.lineTo(px, py); else ctx.moveTo(px, py); }); ctx.closePath();
    })([1, 0, 0, 1, 0, 0], depth);
    ctx.fill();
  }};
};
anims.koch = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, S = W - 60; let shown = -1;
  return {still: 9, step(t) {
    const depth = Math.min(6, Math.floor(cycle(t, 9, 3).at * 7)); if (depth === shown) return; shown = depth;
    wipe(ctx, W, H); ctx.strokeStyle = BLUE; ctx.lineWidth = 1.6; ctx.lineJoin = 'round'; ctx.beginPath();
    kochCurve(depth).forEach(([x, y], k) => { const px = 30 + x * S, py = H * .8 - (y - .3) * S; if (k) ctx.lineTo(px, py); else ctx.moveTo(px, py); });
    ctx.stroke();
  }};
};

// ---------- IFS with memory ----------
// Four maps; each rule forbids some successions. The points of the chaos game appear in the order they are made.
anims.rules = canvas => {
  const ctx = c2(canvas), W = canvas.width, sets = [['41'], ['11', '22', '33', '44'], ['22', '23', '33'], ['41', '144']], made = new Map(), TOTAL = 26000;
  let turn = -1, drawn = 0;
  return {still: 5, step(t) {
    const c = cycle(t, 5, 2.5), k = c.turn % sets.length, target = Math.floor(TOTAL * c.at);
    if (!made.has(k)) made.set(k, chaosPoints(sets[k], TOTAL, 1, 5 + k));
    if (c.turn !== turn || target < drawn) { turn = c.turn; drawn = 0; wipe(ctx, W, W); ctx.strokeStyle = LINE; ctx.strokeRect(19.5, 19.5, W - 39, W - 39); }
    const points = made.get(k); ctx.fillStyle = rgba(B, .8);
    for (; drawn < Math.min(target, points.length); drawn++) ctx.fillRect(20 + points[drawn][0] * (W - 40), W - 20 - points[drawn][1] * (W - 40), 1.3, 1.3);
  }};
};

// ---------- Julia and Mandelbrot ----------
// Points that never escape are dark. The others run from paper to blue, and reach full blue after `full` steps.
const escapeShade = (n, max, full = max) => n >= max ? DEEP : mix(P, B, Math.min(1, n / full) ** .7);
anims.juliamorph = canvas => {
  const N = 170, MAX = 64, view = cells(canvas, N);
  return {interval: 70, still: 4.2, step(t) {
    const a = .28 * t, cx = .7885 * Math.cos(a), cy = .7885 * Math.sin(a);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      let x = (i / N - .5) * 3.3, y = (.5 - j / N) * 3.3, n = 0;
      for (; n < MAX; n++) { const xx = x * x, yy = y * y; if (xx + yy > 16) break; y = 2 * x * y + cy; x = xx - yy + cx; }
      view.set(j * N + i, escapeShade(n, MAX, 20));
    }
    view.show(true);
  }};
};
anims.mandelzoom = canvas => {
  const N = 150, view = cells(canvas, N), CX = -.743643887037151, CY = .13182590420533;
  return {interval: 100, still: 9, step(t) {
    const {at} = cycle(t, 22, 3), w = 1.7 * Math.exp(-8.3 * at), MAX = Math.round(70 + 200 * at);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      const cx = CX + (i / N - .5) * 2 * w, cy = CY + (.5 - j / N) * 2 * w; let x = 0, y = 0, n = 0;
      for (; n < MAX; n++) { const xx = x * x, yy = y * y; if (xx + yy > 16) break; y = 2 * x * y + cy; x = xx - yy + cx; }
      view.set(j * N + i, escapeShade(n, MAX));
    }
    view.show(true);
  }};
};
// The two inverse branches of z² + c, chosen by a coin toss.
anims.inverse = canvas => {
  const ctx = c2(canvas), W = canvas.width, cs = [[-.1226, .7449], [0, 1], [-1, 0], [-.8, .156]], made = new Map(), TOTAL = 24000, S = W / 3.6;
  let turn = -1, drawn = 0;
  return {still: 4.5, step(t) {
    const c = cycle(t, 4.5, 2.2), k = c.turn % cs.length, target = Math.floor(TOTAL * c.at);
    if (!made.has(k)) made.set(k, backwardOrbit(cs[k], TOTAL, {burn: 30, seed: 9 + k}));
    if (c.turn !== turn || target < drawn) { turn = c.turn; drawn = 0; wipe(ctx, W, W); }
    const points = made.get(k); ctx.fillStyle = rgba(B, .7);
    for (; drawn < target; drawn++) ctx.fillRect(W / 2 + points[2 * drawn] * S, W / 2 - points[2 * drawn + 1] * S, 1.3, 1.3);
  }};
};

// ---------- In space ----------
// The Sierpiński tetrahedron as a cloud of points. It starts seen along an axis, where its shadow is a full square.
// ---------- Chaos ----------
// The bifurcation diagram of the logistic map fills in from left to right: one column for each r from 2.8 to 4.
anims.bifurcation = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, M = 22, R0 = 2.8, R1 = 4; let turn = -1, done = 0;
  return {still: 7, step(t) {
    const c = cycle(t, 7, 3), target = Math.floor(W * c.at);
    if (c.turn !== turn || target < done) { turn = c.turn; done = 0; wipe(ctx, W, H); }
    ctx.fillStyle = rgba(B, .3);
    for (; done < target; done++) {
      const r = R0 + (R1 - R0) * (done + .5) / W; let x = .3;
      for (let k = 0; k < 300; k++) x = logistic(r, x);
      for (let k = 0; k < 220; k++) { x = logistic(r, x); ctx.fillRect(done, M + (1 - x) * (H - 2 * M), 1, 1.2); }
    }
  }};
};
// One orbit of the Hénon map draws its attractor.
anims.henon = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, TOTAL = 30000, sx = x => W / 2 + x * W / 3.1, sy = y => H / 2 - y * W / 1.05;
  let turn = -1, drawn = 0, p = [.1, .1];
  return {still: 8, step(t) {
    const c = cycle(t, 8, 3), target = Math.floor(TOTAL * c.at);
    if (c.turn !== turn || target < drawn) { turn = c.turn; drawn = 0; p = [.1, .1]; for (let k = 0; k < 100; k++) p = henon(...p); wipe(ctx, W, H); }
    ctx.fillStyle = rgba(B, .75);
    for (; drawn < target; drawn++) { p = henon(...p); ctx.fillRect(sx(p[0]), sy(p[1]), 1.3, 1.3); }
  }};
};
anims.tetra = canvas => {
  const N = 320, view = cells(canvas, N), {points} = chaosGame3(spacePresets.find(p => p.id === 'tetra').maps, 26000), S = N * .6, FAR = mix(P, B, .55);
  return {interval: 45, still: .5, step(t) {
    const u = cycle(t, 14).at, a = u < .16 ? 0 : 2 * Math.PI * smooth((u - .16) / .84), ca = Math.cos(a), sa = Math.sin(a), tilt = .32 * Math.sin(a / 2) ** 2, ct = Math.cos(tilt), st = Math.sin(tilt);
    view.data.fill(0);
    for (let k = 0; k < points.length; k += 3) {
      const x = points[k] - .5, y = points[k + 1] - .5, z = points[k + 2] - .5, xr = x * ca + z * sa, zr = -x * sa + z * ca;
      const i = Math.round(N / 2 + S * xr), j = Math.round(N / 2 - S * (y * ct + zr * st));
      // points in front are darker than points behind
      if (i >= 0 && i < N && j >= 0 && j < N) view.set(j * N + i, zr * ct - y * st < 0 ? B : FAR);
    }
    for (let i = 3; i < view.data.length; i += 4) if (!view.data[i]) { view.data[i - 3] = P[0]; view.data[i - 2] = P[1]; view.data[i - 1] = P[2]; view.data[i] = 255; }
    view.show(true);
  }};
};
// A plane at right angles to the long diagonal of the cube moves through the Menger sponge.
anims.slice = canvas => {
  const N = 190, view = cells(canvas, N), r3 = Math.sqrt(3), r2 = Math.SQRT2, r6 = Math.sqrt(6), AIR = [243, 242, 236];
  const inSponge = (x, y, z) => {
    for (let k = 0; k < 5; k++) {
      x *= 3; y *= 3; z *= 3; const a = Math.min(2, Math.floor(x)), b = Math.min(2, Math.floor(y)), c = Math.min(2, Math.floor(z));
      if ((a === 1) + (b === 1) + (c === 1) >= 2) return false;
      x -= a; y -= b; z -= c;
    }
    return true;
  };
  return {interval: 50, still: 0, step(t) {
    const s = .5 * Math.sin(.45 * t);
    for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
      const u = (i / N - .5) * 1.62, v = (.5 - j / N) * 1.62;
      const x = .5 + s / r3 + u / r2 + v / r6, y = .5 + s / r3 - u / r2 + v / r6, z = .5 + s / r3 - 2 * v / r6;
      const inside = x >= 0 && x < 1 && y >= 0 && y < 1 && z >= 0 && z < 1;
      view.set(j * N + i, !inside ? P : inSponge(x, y, z) ? B : AIR);
    }
    view.show(true);
  }};
};

// ---------- At work ----------
anims.dla = canvas => {
  const SIDE = 201, view = cells(canvas, SIDE), TOTAL = 3400; let dla = null, turn = -1;
  return {interval: 45, still: 26, step(t) {
    const c = cycle(t, 26, 5); if (c.turn !== turn) { turn = c.turn; dla = createDLA(SIDE, 3 + turn); }
    const target = 40 + TOTAL * c.at; let budget = t === this.still ? Infinity : 70;
    while (dla.count < target && budget-- > 0 && dla.add());
    const {grid, count} = dla;
    for (let i = 0; i < grid.length; i++) { const age = grid[i] / count; view.set(i, grid[i] ? [24 + 80 * age, 52 + 100 * age, 120 + 95 * age] : P); }
    const half = Math.min((SIDE - 1) / 2, Math.max(34, Math.ceil(dla.radius * 1.12) + 3)), corner = (SIDE - 1) / 2 - half;
    view.show(false, [corner, corner, 2 * half + 1, 2 * half + 1]);
  }};
};
anims.lorenz = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, path = lorenzPath([1, 1, 1], 9000), TRAIL = 2400, S = W / 60;
  return {still: 14, step(t) {
    const yaw = -.35 + .12 * t, cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(1.25), sp = Math.sin(1.25), head = 600 + Math.floor(t * 130) % 8300;
    wipe(ctx, W, H); ctx.lineJoin = 'round'; ctx.lineWidth = 1.2;
    const at = k => { const x = path[3 * k], y = path[3 * k + 1], z = path[3 * k + 2], xr = x * cy - y * sy, yr = x * sy + y * cy; return [W / 2 + S * xr, H / 2 - S * ((z - 25) * sp - yr * cp) * .82]; };
    // the older half of the trail is fainter
    for (const [from, to, alpha] of [[head - TRAIL, head - TRAIL / 2, .28], [head - TRAIL / 2, head, .62]]) {
      ctx.strokeStyle = rgba(B, alpha); ctx.beginPath();
      for (let k = Math.max(0, from); k <= to; k++) { const [x, y] = at(k); if (k === Math.max(0, from)) ctx.moveTo(x, y); else ctx.lineTo(x, y); }
      ctx.stroke();
    }
    const [x, y] = at(head); ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 4.5, 0, 2 * Math.PI); ctx.fill();
  }};
};
anims.perc = canvas => {
  const N = 96, view = cells(canvas, N), field = percolationField(N, 11), EMPTY = [201, 208, 218];
  return {interval: 110, still: 0, step(t) {
    const p = .5927 + .085 * Math.sin(.45 * t), c = clusters(field, N, p);
    for (let i = 0; i < c.label.length; i++) view.set(i, c.label[i] < 0 ? P : c.label[i] === c.largest ? B : EMPTY);
    view.show();
  }};
};
anims.hilbert = canvas => {
  const ctx = c2(canvas), W = canvas.width, orders = [3, 4, 5, 6], BATCH = 24;
  return {still: 5, step(t) {
    const c = cycle(t, 5, 1.6), order = orders[c.turn % orders.length], n = 2 ** order, cell = (W - 40) / n, last = Math.floor(c.at * (n * n - 1));
    wipe(ctx, W, W); ctx.lineCap = ctx.lineJoin = 'round'; ctx.lineWidth = Math.max(1.6, cell * .22);
    const centre = d => { const [x, y] = hilbertPoint(order, d); return [20 + (x + .5) * cell, W - 20 - (y + .5) * cell]; };
    // the colour runs from blue to ochre along the curve, so near colours are near positions in the order
    for (let b = 0; b < BATCH; b++) {
      const from = Math.floor(b * n * n / BATCH), to = Math.min(last, Math.floor((b + 1) * n * n / BATCH)); if (from > last) break;
      ctx.strokeStyle = rgba(mix(B, [161, 76, 35], b / (BATCH - 1))); ctx.beginPath(); ctx.moveTo(...centre(from));
      for (let d = from + 1; d <= to; d++) ctx.lineTo(...centre(d));
      ctx.stroke();
    }
  }};
};
anims.terrain = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, {heights, size} = diamondSquare(5, .72, 4), n = size - 1, SEA = .34, INKC = [32, 38, 42];
  return {interval: 50, still: 2, step(t) {
    const yaw = .7 + .16 * t, cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(.62), sp = Math.sin(.62), S = W * .4;
    const level = (i, j) => Math.max(SEA, heights[j * size + i]);
    const at = (i, j) => { const x = 2 * i / n - 1, y = 2 * j / n - 1, xr = x * cy - y * sy, yr = x * sy + y * cy; return [W / 2 + S * xr, H * .52 + S * yr * sp - S * .62 * (level(i, j) - SEA) * cp, yr]; };
    const quads = [];
    for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
      const p = [at(i, j), at(i + 1, j), at(i + 1, j + 1), at(i, j + 1)], water = Math.max(heights[j * size + i], heights[j * size + i + 1], heights[(j + 1) * size + i + 1], heights[(j + 1) * size + i]) <= SEA;
      const light = Math.max(0, Math.min(1, .62 + .21 * ((level(i + 1, j) - level(i, j)) * n * .7 - (level(i, j + 1) - level(i, j)) * n * .5) * .62));
      quads.push({p, depth: p[0][2] + p[2][2], water, light});
    }
    quads.sort((a, b) => a.depth - b.depth); wipe(ctx, W, H);
    for (const q of quads) {
      ctx.fillStyle = q.water ? 'rgb(198,212,238)' : rgba(mix(INKC, [236, 233, 222], q.light)); ctx.beginPath();
      ctx.moveTo(q.p[0][0], q.p[0][1]); for (let k = 1; k < 4; k++) ctx.lineTo(q.p[k][0], q.p[k][1]); ctx.closePath(); ctx.fill();
    }
  }};
};
anims.boxes = canvas => {
  const SIDE = 256, TOP = 60, ROWS = 160, view = cells(canvas, SIDE, ROWS), grid = rasterPolyline(kochCurve(6), SIDE), sizes = [32, 16, 8, 4, 2]; let shown = -1;
  return {still: 3, step(t) {
    const size = sizes[Math.floor(t / 1.3) % sizes.length]; if (size === shown) return; shown = size;
    const n = SIDE / size, hit = new Uint8Array(n * n);
    for (let y = 0; y < SIDE; y++) for (let x = 0; x < SIDE; x++) if (grid[y * SIDE + x]) hit[Math.floor(y / size) * n + Math.floor(x / size)] = 1;
    for (let y = 0; y < ROWS; y++) for (let x = 0; x < SIDE; x++) { const yy = y + TOP; view.set(y * SIDE + x, grid[yy * SIDE + x] ? B : hit[Math.floor(yy / size) * n + Math.floor(x / size)] ? WASH : P); }
    view.show();
  }};
};
// A picture is stored as maps of itself. Decoding applies the maps again and again, here from noise.
anims.decode = canvas => {
  const SIDE = 128, R = 8, view = cells(canvas, SIDE), image = testImage(SIDE), codes = [], total = (SIDE / R) ** 2;
  let pre = null, picture = null, passes = 0, turn = -1, since = 0;
  const paint = values => { for (let i = 0; i < values.length; i++) { const v = Math.max(0, Math.min(255, values[i])); view.set(i, [v, v, v]); } view.show(); };
  return {interval: 60, still: 30, step(t) {
    if (codes.length < total) {   // the search for the maps is spread over many frames
      pre ??= prepareDomains(image, SIDE, R);
      for (let k = t === this.still ? total : 8; k > 0 && codes.length < total; k--) codes.push(encodeRange(pre, image, SIDE, R, codes.length));
      paint(image); since = t; if (codes.length < total) return;
    }
    const c = cycle(t - since, 5.5, 2.5), wanted = t === this.still ? 10 : Math.min(10, Math.floor(c.at * 11));
    if (c.turn !== turn || !picture) { turn = c.turn; passes = 0; const random = seededRandom(31 + turn); picture = Float32Array.from({length: SIDE * SIDE}, () => 255 * random()); paint(picture); }
    while (passes < wanted) { picture = decodeStep({side: SIDE, R, codes}, picture); passes++; paint(picture); }
  }};
};

// ---------- With data ----------
// Nets of a gasket from coarse to fine. Each level keeps the points of the level before it and adds more.
anims.nets = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, N = 2500, points = sampleSet('gasket', N, 5), nets = buildNets(points, 2), view = fit(points, W, H, 28);
  const levels = nets.sizes.findIndex(size => size > .6 * N); let shown = -1;
  return {still: 2.8, step(t) {
    const k = 1 + Math.floor(t / .9) % (levels + 2); if (k === shown) return; shown = k;
    wipe(ctx, W, H); ctx.fillStyle = 'rgba(141,150,159,.6)';
    for (let i = 0; i < N; i++) ctx.fillRect(view.x(points[2 * i]), view.y(points[2 * i + 1]), 1.3, 1.3);
    const level = Math.min(k, levels), radius = Math.max(1.7, 10 * .74 ** level); ctx.fillStyle = rgba(B, .92);
    for (let j = 0; j < nets.sizes[level]; j++) { const i = nets.order[j]; ctx.beginPath(); ctx.arc(view.x(points[2 * i]), view.y(points[2 * i + 1]), radius, 0, 7); ctx.fill(); }
  }};
};
// One record of the Hénon map: each value against the next one. The points draw the attractor behind the record.
anims.delay = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, TOTAL = 9000, x = henonSeries(TOTAL + 1), points = new Float64Array(2 * TOTAL);
  for (let i = 0; i < TOTAL; i++) { points[2 * i] = x[i]; points[2 * i + 1] = x[i + 1]; }
  const view = fit(points, W, H, 26); let turn = -1, drawn = 0;
  return {still: 8, step(t) {
    const c = cycle(t, 8, 3), target = Math.floor(TOTAL * c.at);
    if (c.turn !== turn || target < drawn) { turn = c.turn; drawn = 0; wipe(ctx, W, H); }
    ctx.fillStyle = rgba(B, .82);
    for (; drawn < target; drawn++) ctx.fillRect(view.x(points[2 * drawn]), view.y(points[2 * drawn + 1]), 1.5, 1.5);
  }};
};
// The binomial cascade: each step splits every interval and gives one half 0.7 of its mass. The height of a
// bar is the square root of the density, so that the thin places stay visible.
anims.cascade = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, STEPS = 9; let shown = -1;
  return {still: 7.5, step(t) {
    const steps = Math.min(STEPS, 1 + Math.floor(t % (STEPS + 2))); if (steps === shown) return; shown = steps;
    const masses = cascade('fixed', .7, steps), count = masses.length, width = (W - 40) / count, top = Math.max(...masses) * count;
    wipe(ctx, W, H);
    for (let i = 0; i < count; i++) {
      const density = masses[i] * count, h = (H - 46) * Math.sqrt(density / top);
      ctx.fillStyle = density >= 1 ? OCHRE : BLUE; ctx.fillRect(20 + i * width, H - 22 - h, Math.max(1, width - (count <= 64 ? 1 : 0)), h);
    }
  }};
};
// Fractal interpolation: the polygon through five data points, and each stage lays small copies of the stage before over it.
anims.interpolation = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, LAST = 6, {points, d} = INTERPOLATION.five, all = stages(points, d, LAST), end = all[LAST];
  const flat = new Float64Array(2 * end.x.length); for (let i = 0; i < end.x.length; i++) { flat[2 * i] = end.x[i]; flat[2 * i + 1] = end.y[i]; }
  const view = fit(flat, W, H, 24); let shown = -1;
  return {still: 6.5, step(t) {
    const k = Math.min(LAST, Math.floor(t % (LAST + 3))); if (k === shown) return; shown = k;
    const {x, y} = all[k]; wipe(ctx, W, H); ctx.strokeStyle = BLUE; ctx.lineWidth = 1.5; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let i = 0; i < x.length; i++) ctx[i ? 'lineTo' : 'moveTo'](view.x(x[i]), view.y(y[i]));
    ctx.stroke(); ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = 1.4;
    for (const [px, py] of points) { ctx.beginPath(); ctx.arc(view.x(px), view.y(py), 4, 0, 7); ctx.fill(); ctx.stroke(); }
  }};
};
// Corner cutting: each step cuts every corner of the polygon. The limit is a smooth curve.
anims.corners = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, LAST = 5, START = [[.2, .51], [.3, .22], [.52, .33], [.74, .21], [.81, .5], [.64, .72], [.35, .73]];
  const view = fit(START.flatMap(([x, y]) => [x, -y]), W, H, 30); let shown = -1;
  const draw = (polygon, colour, width, dash) => {
    ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.lineJoin = 'round'; ctx.beginPath();
    polygon.forEach(([x, y], i) => ctx[i ? 'lineTo' : 'moveTo'](view.x(x), view.y(-y))); ctx.closePath(); ctx.stroke(); ctx.setLineDash([]);
  };
  return {still: 5.5, step(t) {
    const k = Math.min(LAST, Math.floor(t % (LAST + 3))); if (k === shown) return; shown = k;
    wipe(ctx, W, H); draw(START, GREY, 1.2, [5, 4]); draw(subdivide(START, {kind: 'corner'}, k), BLUE, 2, []);
  }};
};

// ---------- Zooming in ----------
const CARPET = carpet(2, 3, [[0, 0], [0, 2], [1, 1]]);
anims.tangent = canvas => {
  const N = 220, view = cells(canvas, N);
  return {interval: 70, still: 12, step(t) {
    const grid = rasterCarpet(CARPET, 0, 0, 3 ** (-8.5 * cycle(t, 12, 3).at), N);
    for (let i = 0; i < grid.length; i++) view.set(i, grid[i] ? B : P);
    view.show();
  }};
};
anims.ladder = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, ROWS = 5, left = 16, width = W - 32, bar = 34, pitch = (H - 28 - bar) / (ROWS - 1);
  return {interval: 60, still: 1.5, step(t) {
    const p = 1.25 + .75 * Math.sin(.35 * t); wipe(ctx, W, H);
    for (let j = 0; j < ROWS; j++) {
      const R = 4 ** -j, y = 14 + j * pitch;
      if (j < ROWS - 1) { ctx.fillStyle = 'rgba(49,94,180,.07)'; ctx.beginPath(); ctx.moveTo(left, y + bar); ctx.lineTo(left + width / 4, y + bar); ctx.lineTo(left + width, y + pitch); ctx.lineTo(left, y + pitch); ctx.closePath(); ctx.fill(); }
      ctx.fillStyle = BLUE;
      for (let n = sequenceIndex(p, R), drawn = 0; ; n++, drawn++) {
        const x = n ** -p / R * width, next = (n + 1) ** -p / R * width;
        if (x - next < 1.1 || drawn > 4000) { ctx.fillRect(left, y, x, bar); break; }
        ctx.fillRect(left + x - .75, y, 1.5, bar);
      }
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(left - .5, y - .5, width + 1, bar + 1);
    }
  }};
};
// A horizontal path in the Heisenberg group: three turns of a circle, lifted by the area they sweep.
anims.helix = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, path = Array.from({length: 541}, (_, k) => { const a = 2 * Math.PI * k / 180; return [.6 * (Math.cos(a) - 1) + .6, .6 * Math.sin(a)]; });
  const heights = lift(path), top = heights.at(-1), S = W / 3.3;
  return {still: 2, step(t) {
    const yaw = .55 + .3 * t, cy = Math.cos(yaw), sy = Math.sin(yaw), cp = Math.cos(1.08), sp = Math.sin(1.08);
    const at = (x, y, z) => { const xr = x * cy - y * sy, yr = x * sy + y * cy; return [W / 2 + S * xr, H * .5 - S * ((z - top / 2) * sp * .92 - yr * cp)]; };
    const stroke = (points, colour, thick) => { ctx.strokeStyle = colour; ctx.lineWidth = thick; ctx.beginPath(); points.forEach(([x, y], k) => k ? ctx.lineTo(x, y) : ctx.moveTo(x, y)); ctx.stroke(); };
    wipe(ctx, W, H); ctx.lineJoin = ctx.lineCap = 'round';
    for (let k = -3; k <= 3; k++) { stroke([at(k / 2.5, -1.2, 0), at(k / 2.5, 1.2, 0)], '#e6e5dd', 1); stroke([at(-1.2, k / 2.5, 0), at(1.2, k / 2.5, 0)], '#e6e5dd', 1); }
    stroke(path.slice(0, 181).map(([x, y]) => at(x, y, 0)), GREY, 1.5);
    for (let k = 0; k < path.length; k += 12) stroke([at(path[k][0], path[k][1], 0), at(path[k][0], path[k][1], heights[k])], 'rgba(49,94,180,.14)', 1);
    stroke(path.map(([x, y], k) => at(x, y, heights[k])), BLUE, 2.6);
    for (const [p, colour] of [[at(path[0][0], path[0][1], 0), INK], [at(path.at(-1)[0], path.at(-1)[1], top), OCHRE]]) { ctx.fillStyle = colour; ctx.beginPath(); ctx.arc(p[0], p[1], 5, 0, 2 * Math.PI); ctx.fill(); }
  }};
};
anims.fill = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, left = 16, width = W - 32, whole = rasterOverlap(1 / 3, 1 / 4, 1 / 4, 0, 560);
  const marks = (row, y, height) => { const step = width / row.length; ctx.fillStyle = BLUE; for (let k = 0; k < row.length; k++) if (row[k]) ctx.fillRect(left + k * step, y, Math.max(1, step + .3), height); };
  return {interval: 70, still: 14, step(t) {
    const j = 42 * cycle(t, 14, 3).at; wipe(ctx, W, H);
    ctx.fillStyle = 'rgba(49,94,180,.07)'; ctx.beginPath(); ctx.moveTo(left, 62); ctx.lineTo(left + Math.max(2, width * 10 ** -j), 62); ctx.lineTo(left + width, 118); ctx.lineTo(left, 118); ctx.closePath(); ctx.fill();
    marks(whole, 18, 44); marks(rasterOverlap(1 / 3, 1 / 4, 1 / 4, j * Math.LN10, 512), 118, H - 136);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(left - .5, 17.5, width + 1, 45); ctx.strokeRect(left - .5, 117.5, width + 1, H - 135);
  }};
};
anims.snowflake = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, STEPS = 1024, curve = Array.from({length: STEPS + 1}, (_, k) => kochPoint(k / STEPS)), S = W - 40;
  const at = ([x, y]) => [20 + x * S, H * .76 - y * S];
  return {interval: 40, still: 3, step(t) {
    const s = Math.round(.1 * STEPS), e = Math.round((.24 + .72 * (.5 - .5 * Math.cos(.45 * t))) * STEPS);
    const trace = (from, to, colour, thick) => { ctx.strokeStyle = colour; ctx.lineWidth = thick; ctx.beginPath(); for (let k = from; k <= to; k++) { const [x, y] = at(curve[k]); if (k === from) ctx.moveTo(x, y); else ctx.lineTo(x, y); } ctx.stroke(); };
    wipe(ctx, W, H); ctx.lineJoin = 'round'; trace(0, STEPS, '#9aa9bd', 1); trace(s, e, BLUE, 2.2);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(...at(curve[s])); ctx.lineTo(...at(curve[e])); ctx.stroke();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(20, H - 26); ctx.lineTo(20 + S, H - 26); ctx.stroke();
    ctx.strokeStyle = BLUE; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(20 + s / STEPS * S, H - 26); ctx.lineTo(20 + e / STEPS * S, H - 26); ctx.stroke();
    for (const k of [s, e]) { const [x, y] = at(curve[k]); ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 4.5, 0, 2 * Math.PI); ctx.fill(); ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(20 + k / STEPS * S, H - 26, 4, 0, 2 * Math.PI); ctx.fill(); }
  }};
};

// ---------- Overlaps ----------
anims.bernoulli = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, BINS = 220;
  return {interval: 60, still: 4, step(t) {
    const lambda = .5 + .34 * (.5 - .5 * Math.cos(2 * Math.PI * t / 20)), {mass} = bernoulliHistogram(lambda, {bins: BINS, fine: 8});
    let peak = 0; for (const m of mass) if (m > peak) peak = m;
    wipe(ctx, W, H); ctx.fillStyle = BLUE; const step = (W - 40) / BINS;
    for (let k = 0; k < BINS; k++) { const h = mass[k] / peak * (H - 70); ctx.fillRect(20 + k * step, H - 34 - h, step + .4, h); }
    // where λ stands between ½ and 0.84
    ctx.fillStyle = LINE; ctx.fillRect(20, H - 18, W - 40, 2); ctx.fillStyle = OCHRE; ctx.fillRect(20 + (lambda - .5) / .34 * (W - 40) - 2, H - 23, 4, 12);
  }};
};
// The points b₀ + b₁λ + b₂λ² + … at the inverse golden ratio, level by level. A red point is reached by several words.
anims.golden = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, lambda = (Math.sqrt(5) - 1) / 2, LEVELS = 8, levels = [new Map([[0, {x: 0, words: 1}]])];
  for (let n = 0; n < LEVELS; n++) {
    const next = new Map();
    for (const {x, words} of levels[n].values()) for (const y of [x, x + lambda ** n]) { const key = Math.round(y * 1e9), hit = next.get(key); if (hit) hit.words += words; else next.set(key, {x: y, words}); }
    levels.push(next);
  }
  const px = x => 22 + x / 2.62 * (W - 44), py = n => 26 + n * (H - 52) / LEVELS; let shown = -1;
  return {still: 7, step(t) {
    const upto = Math.min(LEVELS, Math.floor(cycle(t, 7, 3).at * (LEVELS + 1))); if (upto === shown) return; shown = upto;
    wipe(ctx, W, H); ctx.strokeStyle = 'rgba(49,94,180,.22)'; ctx.lineWidth = 1; ctx.beginPath();
    for (let n = 0; n < upto; n++) for (const {x} of levels[n].values()) for (const y of [x, x + lambda ** n]) { ctx.moveTo(px(x), py(n)); ctx.lineTo(px(y), py(n + 1)); }
    ctx.stroke();
    for (let n = 0; n <= upto; n++) for (const {x, words} of levels[n].values()) { ctx.fillStyle = words > 1 ? RED : BLUE; ctx.beginPath(); ctx.arc(px(x), py(n), words > 1 ? 3.6 : 2.8, 0, 2 * Math.PI); ctx.fill(); }
  }};
};
anims.fat = canvas => {
  const SIZE = 160, HEIGHT = Math.round(SIZE * Math.sqrt(3) / 2), view = cells(canvas, SIZE, HEIGHT);
  return {interval: 110, still: 5.4, step(t) {
    const lambda = .5 + .166 * (.5 - .5 * Math.cos(2 * Math.PI * t / 18)), {counts, max} = fatGasketDensity(lambda, {size: SIZE, samples: 90000, seed: 7});
    for (let i = 0; i < counts.length; i++) view.set(i, counts[i] ? mix(WASH, DEEP, Math.min(1, Math.sqrt(counts[i] / max) * 1.3)) : P);
    view.show(true);
  }};
};

// ---------- Projections ----------
// A Cantor dust of four corners turns under light that falls straight down. Its shadow is the row of marks below.
anims.shadowturn = canvas => {
  const ctx = c2(canvas), W = canvas.width, r = .3, LEVEL = 4; let centres = [[.5, .5]];
  for (let k = 0, size = 1; k < LEVEL; k++, size *= r) centres = centres.flatMap(([x, y]) => [[-1, -1], [1, -1], [-1, 1], [1, 1]].map(([a, b]) => [x + a * size * (1 - r) / 2, y + b * size * (1 - r) / 2]));
  const S = W * .56, cx = W / 2, cy = W * .4, bar = W - 44;
  return {interval: 40, still: 2.2, step(t) {
    const a = .22 * t, ca = Math.cos(a), sa = Math.sin(a); wipe(ctx, W, W);
    ctx.fillStyle = 'rgba(49,94,180,.045)'; const placed = centres.map(([x, y]) => [cx + S * ((x - .5) * ca - (y - .5) * sa), cy - S * ((x - .5) * sa + (y - .5) * ca)]);
    for (const [x, y] of placed) ctx.fillRect(x - 1, y, 2, bar - y);
    ctx.fillStyle = BLUE; for (const [x, y] of placed) ctx.fillRect(x - 1.3, y - 1.3, 2.6, 2.6);
    ctx.fillStyle = rgba(DEEP); for (const [x] of placed) ctx.fillRect(x - 1.3, bar, 2.6, 20);
    ctx.fillStyle = LINE; ctx.fillRect(20, bar + 24, W - 40, 1);
  }};
};
anims.needles = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height;
  return {interval: 40, still: 9, step(t) {
    const k = Math.min(8, Math.floor(cycle(t, 9, 3.5).at * 9)), tree = perronTree(k, .8), {N, left, apex} = tree, base = tree.W / N;
    let x0 = Infinity, x1 = -Infinity; for (let i = 0; i < N; i++) { x0 = Math.min(x0, left[i], apex[i]); x1 = Math.max(x1, left[i] + base, apex[i]); }
    const s = Math.min((W - 40) / 2.05, (H - 40) / tree.h), ox = W / 2 - s * (x0 + x1) / 2, px = x => ox + s * x, py = y => H - 22 - s * y;
    wipe(ctx, W, H); ctx.fillStyle = `rgba(49,94,180,${Math.max(.1, .5 / (1 + k * .45))})`;
    for (let i = 0; i < N; i++) { ctx.beginPath(); ctx.moveTo(px(left[i]), py(0)); ctx.lineTo(px(left[i] + base), py(0)); ctx.lineTo(px(apex[i]), py(tree.h)); ctx.closePath(); ctx.fill(); }
    const nd = needle(tree, Math.PI / 4 + Math.PI / 2 * (.5 + .46 * Math.sin(1.3 * t)));
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(px(nd.from[0]), py(nd.from[1])); ctx.lineTo(px(nd.to[0]), py(nd.to[1])); ctx.stroke();
  }};
};
// Lines thrown at random across the stages of the four-corner Cantor set of ratio ¼.
anims.buffon = canvas => {
  const ctx = c2(canvas), W = canvas.width, S = W - 60, stages = [1, 2, 3, 4].map(n => { let c = [[.5, .5]]; for (let k = 0, size = 1; k < n; k++, size /= 4) c = c.flatMap(([x, y]) => [[-1, -1], [1, -1], [-1, 1], [1, 1]].map(([a, b]) => [x + a * size * 3 / 8, y + b * size * 3 / 8])); return {c, h: 4 ** -n / 2}; });
  let turn = -1, lines = [], random = seededRandom(5);
  return {interval: 90, still: 5, step(t) {
    const c = cycle(t, 6, 1.5), stage = stages[c.turn % stages.length], wanted = Math.floor(c.at * 60);
    if (c.turn !== turn) { turn = c.turn; lines = []; random = seededRandom(5 + turn); }
    while (lines.length < wanted) {
      const a = Math.PI * random(), nx = Math.cos(a), ny = Math.sin(a), d = .5 * (nx + ny) + (random() - .5) * 1.4, reach = stage.h * (Math.abs(nx) + Math.abs(ny));
      lines.push({nx, ny, d, hit: stage.c.some(([x, y]) => Math.abs(nx * x + ny * y - d) <= reach)});
    }
    wipe(ctx, W, W); ctx.lineWidth = 1.2;
    for (const {nx, ny, d, hit} of lines) { ctx.strokeStyle = hit ? 'rgba(161,76,35,.75)' : 'rgba(141,150,159,.4)'; ctx.beginPath(); ctx.moveTo(30 + S * (nx * d + ny * 2), W - 30 - S * (ny * d - nx * 2)); ctx.lineTo(30 + S * (nx * d - ny * 2), W - 30 - S * (ny * d + nx * 2)); ctx.stroke(); }
    ctx.fillStyle = rgba(DEEP); const side = Math.max(2, 2 * stage.h * S);
    for (const [x, y] of stage.c) ctx.fillRect(30 + S * x - side / 2, W - 30 - S * y - side / 2, side, side);
  }};
};

// ---------- Open problems ----------
// A horizontal line moves through the Weierstrass graph. The columns that it meets are shaded.
anims.fatslice = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, values = closeUp(sampleGraph({wave: 'cos', a: .7, b: 2, depth: 12})), {lo, hi} = columnRanges(values, 2, 6);
  const min = Math.min(...lo), max = Math.max(...hi), n = values.length - 1, cw = W / lo.length, py = v => H - 18 - (v - min) / (max - min) * (H - 36);
  return {interval: 40, still: 2.6, step(t) {
    const y = min + (max - min) * (.5 + .4 * Math.sin(.45 * t)); wipe(ctx, W, H);
    ctx.fillStyle = 'rgba(49,94,180,.2)';
    for (let j = 0; j < lo.length; j++) if (lo[j] <= y && y <= hi[j]) ctx.fillRect(j * cw, py(hi[j]), cw, Math.max(2, py(lo[j]) - py(hi[j])));
    ctx.strokeStyle = BLUE; ctx.lineWidth = 1.2; ctx.beginPath();
    for (let k = 0; k <= n; k += 2) { const x = k / n * W, v = py(values[k]); if (k) ctx.lineTo(x, v); else ctx.moveTo(x, v); }
    ctx.stroke(); ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.6; ctx.beginPath(); ctx.moveTo(0, py(y)); ctx.lineTo(W, py(y)); ctx.stroke();
  }};
};

// The table of the count on a grid for the Takagi function: tilts across, heights upward. Every
// step is one more level of columns, and the fattest slices stand out as dark ridges.
anims.gridcount = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, kt = 90, kz = 150, LEVELS = 48;
  const picture = Object.assign(document.createElement('canvas'), {width: kt, height: kz}), pctx = picture.getContext('2d');
  let grid = sliceGrid({a: .7, tiltCells: kt, heightCells: kz});
  return {interval: 160, still: LEVELS / 4, step(t) {
    // four levels a second, then a pause on the settled table, then again from the first level
    const level = Math.min(LEVELS, Math.floor((t * 4) % (LEVELS + 12)));
    if (level < grid.steps) grid = sliceGrid({a: .7, tiltCells: kt, heightCells: kz});
    while (grid.steps < level) grid.step();
    const {jlo, jhi, offset, table} = grid, image = pctx.createImageData(kt, kz), px = image.data;
    for (let k = 0; k < px.length; k += 4) { px[k] = 255; px[k + 1] = 254; px[k + 2] = 250; px[k + 3] = 255; }
    for (let i = 0; i < kt; i++) for (let j = jlo[i]; j <= jhi[i]; j++) {
      const shade = Math.max(.07, Math.sqrt(table[offset[i] + j - jlo[i]])), deep = Math.max(0, shade - .75) * 4, at = 4 * ((kz - 1 - j) * kt + i);
      px[at] = 255 - shade * 206 - deep * 22; px[at + 1] = 254 - shade * 160 - deep * 50; px[at + 2] = 250 - shade * 70 - deep * 90;
    }
    pctx.putImageData(image, 0, 0); wipe(ctx, W, H); ctx.imageSmoothingEnabled = false; ctx.drawImage(picture, 0, 0, W, H);
  }};
};

// ---------- By chance ----------
anims.frontier = canvas => {
  const RADIUS = 60, SEED = 4, total = walkTrace(RADIUS, SEED).steps, CROP = 150, view = cells(canvas, CROP), TRACE = [150, 166, 196], HELD = [234, 237, 242];
  return {interval: 80, still: 14, step(t) {
    const {grid, side} = walkTrace(RADIUS, SEED, Math.max(40, Math.floor(total * cycle(t, 14, 4).at))), out = outsideOf(grid, side), edge = frontierOf(grid, out, side), from = (side - CROP) / 2;
    for (let y = 0; y < CROP; y++) for (let x = 0; x < CROP; x++) { const i = (y + from) * side + x + from; view.set(y * CROP + x, edge[i] ? B : grid[i] ? TRACE : out[i] ? P : HELD); }
    view.show();
  }};
};
// A uniform spanning tree grows outward from its root; then the branch between two opposite corners is marked.
anims.wilson = canvas => {
  const ctx = c2(canvas), W = canvas.width, n = 34, parent = wilson(n, 3), depth = new Int32Array(n * n).fill(-1), cell = (W - 44) / (n - 1);
  const depthOf = v => { const stack = []; while (depth[v] < 0 && parent[v] >= 0) { stack.push(v); v = parent[v]; } if (depth[v] < 0) depth[v] = 0; let d = depth[v]; while (stack.length) depth[stack.pop()] = ++d; };
  let deepest = 0; for (let v = 0; v < n * n; v++) { depthOf(v); deepest = Math.max(deepest, depth[v]); }
  const at = v => [22 + (v % n) * cell, W - 22 - Math.floor(v / n) * cell], corner = branch(parent, 0);
  return {interval: 45, still: 9, step(t) {
    const c = cycle(t, 9, 4), reach = c.at * deepest; wipe(ctx, W, W); ctx.lineCap = 'round';
    ctx.strokeStyle = rgba(B, .8); ctx.lineWidth = Math.max(1.5, cell * .28); ctx.beginPath();
    for (let v = 0; v < n * n; v++) if (parent[v] >= 0 && depth[v] <= reach) { ctx.moveTo(...at(v)); ctx.lineTo(...at(parent[v])); }
    ctx.stroke();
    if (c.at >= 1) { ctx.strokeStyle = OCHRE; ctx.lineWidth = Math.max(2.5, cell * .42); ctx.beginPath(); corner.forEach((v, k) => k ? ctx.lineTo(...at(v)) : ctx.moveTo(...at(v))); ctx.stroke(); }
  }};
};
anims.sle = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, kappas = [2, 8 / 3, 4], STEPS = 900, made = new Map(), BATCH = 20;
  const curve = k => {
    if (!made.has(k)) { const {xs, ys} = sleTrace(kappas[k], drivingMotion(STEPS, 12 + k)), flat = []; for (let i = 0; i <= STEPS; i++) flat.push(xs[i], ys[i]); made.set(k, {xs, ys, view: fit([...flat, 0, 0], W, H, 26)}); }
    return made.get(k);
  };
  return {interval: 40, still: 7, step(t) {
    const c = cycle(t, 7, 2.5), {xs, ys, view} = curve(c.turn % kappas.length), last = Math.floor(c.at * STEPS);
    wipe(ctx, W, H); ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(10, view.y(0) + .5); ctx.lineTo(W - 10, view.y(0) + .5); ctx.stroke();
    ctx.lineWidth = 1.7; ctx.lineJoin = 'round';
    for (let b = 0; b < BATCH; b++) {
      const from = Math.floor(b * STEPS / BATCH), to = Math.min(last, Math.floor((b + 1) * STEPS / BATCH)); if (from > last) break;
      ctx.strokeStyle = rgba(mix(B, [161, 76, 35], b / (BATCH - 1))); ctx.beginPath(); ctx.moveTo(view.x(xs[from]), view.y(ys[from]));
      for (let i = from + 1; i <= to; i++) ctx.lineTo(view.x(xs[i]), view.y(ys[i]));
      ctx.stroke();
    }
  }};
};
// Hexagons coloured by coin tosses, and the one path that keeps dark on its left and light on its right.
anims.explore = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, COLS = 34, ROWS = 22, ROW = Math.sqrt(3) / 2, RAD = 1 / Math.sqrt(3);
  const s = Math.min((W - 12) / (COLS + 2.5), (H - 12) / ((ROWS + 1) * ROW + 2 * RAD)), px = x => 6 + (x + 1.5) * s, py = y => H - 6 - (y + ROW + RAD) * s;
  const corners = [0, 1, 2, 3, 4, 5].map(k => [RAD * Math.cos(Math.PI / 6 + k * Math.PI / 3), RAD * Math.sin(Math.PI / 6 + k * Math.PI / 3)]);
  const board = document.createElement('canvas'); board.width = W; board.height = H; let turn = -1, path = null;
  const lay = seed => {
    const field = hexField(COLS, ROWS, seed), b = board.getContext('2d'); b.fillStyle = PAPER; b.fillRect(0, 0, W, H);
    for (let r = -1; r <= ROWS; r++) for (let col = -1; col <= COLS; col++) {
      const q = col - Math.floor(r / 2), [x, y] = hexCentre(q, r), dark = hexColour(field, COLS, ROWS, q, r), wall = r < 0 || r >= ROWS || col < 0 || col >= COLS;
      b.fillStyle = dark ? (wall ? 'rgb(112,138,196)' : 'rgb(160,180,222)') : wall ? 'rgb(232,230,222)' : PAPER; b.strokeStyle = 'rgba(32,38,42,.1)'; b.beginPath();
      corners.forEach(([dx, dy], k) => k ? b.lineTo(px(x + dx), py(y + dy)) : b.moveTo(px(x + dx), py(y + dy))); b.closePath(); b.fill(); b.stroke();
    }
    path = explorationPath(field, COLS, ROWS).points;
  };
  return {interval: 45, still: 9, step(t) {
    const c = cycle(t, 9, 3); if (c.turn !== turn) { turn = c.turn; lay(3 + turn); }
    ctx.drawImage(board, 0, 0); ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.6; ctx.lineJoin = ctx.lineCap = 'round'; ctx.beginPath();
    const last = Math.floor(c.at * (path.length - 1)); for (let k = 0; k <= last; k++) { const [x, y] = path[k]; if (k) ctx.lineTo(px(x), py(y)); else ctx.moveTo(px(x), py(y)); }
    ctx.stroke();
  }};
};
anims.cantor = canvas => {
  const sample = fractalPercolation(3, 5, 4), level = sample.levels[5], N = 243, view = cells(canvas, N);
  return {interval: 90, still: 0, step(t) {
    const p = .8 + .17 * Math.sin(.33 * t);
    for (let i = 0; i < level.length; i++) view.set(i, level[i] < p ? B : P);
    view.show();
  }};
};
// Brownian scaling: the window [0, T] shrinks while the height is enlarged by 1/√T. The curve stays of the same kind.
anims.brown = canvas => {
  const ctx = c2(canvas), W = canvas.width, H = canvas.height, N = 65536, path = brownianPath(N, 5), POINTS = 560;
  return {interval: 40, still: 1, step(t) {
    const tau = (.3 * t) % 4, T = 4 ** -tau, edge = Math.min(1, tau / .3, (4 - tau) / .3);
    wipe(ctx, W, H); ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(14, H / 2); ctx.lineTo(W - 14, H / 2); ctx.stroke();
    ctx.strokeStyle = rgba(B, .25 + .75 * edge); ctx.lineWidth = 1.5; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let k = 0; k <= POINTS; k++) {
      const at = k / POINTS * T * N, i = Math.min(N - 1, Math.floor(at)), v = (path[i] + (path[i + 1] - path[i]) * (at - i)) / Math.sqrt(T);
      const x = 14 + k / POINTS * (W - 28), y = H / 2 - Math.max(-2.4, Math.min(2.4, v)) * H / 5.4; if (k) ctx.lineTo(x, y); else ctx.moveTo(x, y);
    }
    ctx.stroke();
  }};
};

// ---------- Running the tiles ----------
const motionKey = 'overview-motion';
let running = !reducedMotion && localStorage.getItem(motionKey) !== 'off';
const entries = [], byElement = new Map(), videos = [...document.querySelectorAll('.tile video')];
const enrol = canvas => { const entry = {el: canvas, name: canvas.dataset.anim, anim: null, visible: false, due: 0, clock: 0, last: 0}; entries.push(entry); byElement.set(canvas, entry); return entry; };
// A tile is built when it first comes near the screen. When the pictures are paused it shows one finished frame.
function wake(entry) {
  if (!entry.anim) {
    try { entry.anim = anims[entry.name](entry.el); } catch (error) { console.error(`overview tile ${entry.name}`, error); entry.anim = {step() {}}; }
    if (!running) entry.clock = entry.anim.still ?? 4;
    entry.anim.step(entry.clock); entry.el.dataset.drawn = 'true';
  }
  entry.last = performance.now();
}
const playVideos = () => { for (const video of videos) { if (running && video.dataset.visible === 'true') video.play().catch(() => {}); else video.pause(); } };
const watcher = new IntersectionObserver(list => {
  for (const item of list) {
    const entry = byElement.get(item.target);
    if (entry) { entry.visible = item.isIntersecting; if (entry.visible) wake(entry); } else { item.target.dataset.visible = item.isIntersecting; playVideos(); }
  }
}, {rootMargin: '150px'});
for (const canvas of document.querySelectorAll('canvas[data-anim]')) watcher.observe(enrol(canvas).el);
for (const video of videos) {
  watcher.observe(video);
  // If a film file is missing (the films are rendered locally), a live picture takes its place.
  const replace = () => { if (!video.isConnected) return; const canvas = Object.assign(document.createElement('canvas'), {width: 480, height: 480}); canvas.dataset.anim = video.dataset.fallback; canvas.setAttribute('aria-hidden', 'true'); video.replaceWith(canvas); videos.splice(videos.indexOf(video), 1); watcher.observe(enrol(canvas).el); };
  video.addEventListener('error', replace); video.querySelector('source').addEventListener('error', replace);
  if (reducedMotion) video.preload = 'none';
}
let cursor = 0, pace = 1, before = 0;
function frame(now) {
  // On a slow machine frames arrive late; the pictures then take their turns less often.
  if (before) pace = Math.max(1, Math.min(3, .9 * pace + .1 * (now - before) / 17)); before = now;
  if (running) {
    const stop = now + 7;
    for (let k = 0; k < entries.length; k++) {
      const entry = entries[(cursor + k) % entries.length];
      if (!entry.visible || !entry.anim || now < entry.due) continue;
      entry.clock += Math.max(0, Math.min(.12, (now - entry.last) / 1000)); entry.last = now; entry.due = now + (entry.anim.interval || 40) * pace;
      try { entry.anim.step(entry.clock); } catch (error) { console.error(`overview tile ${entry.name}`, error); entry.anim = {step() {}}; }
      if (performance.now() > stop) { cursor = (cursor + k + 1) % entries.length; break; }
    }
  }
  requestAnimationFrame(frame);
}
requestAnimationFrame(frame);

// ---------- Layout ----------
// Tiles are dealt out in reading order, each to the column that is shortest at that moment.
const feed = document.querySelector('#feed'), tiles = [...feed.children];
let columns = 0;
function layout(force = false) {
  const gap = 14, wanted = window.matchMedia('(max-width: 900px)').matches ? 150 : 240, count = Math.max(2, Math.floor((feed.clientWidth + gap) / (wanted + gap)));
  if (count === columns && !force) return; columns = count;
  const stacks = Array.from({length: count}, () => Object.assign(document.createElement('div'), {className: 'feed-column'}));
  feed.classList.add('is-laid'); feed.replaceChildren(...stacks);
  for (const tile of tiles) {
    if (tile.hidden) { stacks[0].append(tile); continue; }
    let shortest = stacks[0]; for (const stack of stacks) if (stack.offsetHeight < shortest.offsetHeight) shortest = stack;
    shortest.append(tile);
  }
}
layout(); window.addEventListener('resize', () => layout()); document.fonts?.ready.then(() => layout(true));

// ---------- Controls ----------
const motion = document.querySelector('#motion');
const showMotion = () => { motion.setAttribute('aria-pressed', running); motion.textContent = running ? 'Ⅱ Pause the pictures' : '▷ Run the pictures'; };
motion.addEventListener('click', () => {
  running = !running; localStorage.setItem(motionKey, running ? 'on' : 'off');
  const now = performance.now(); for (const entry of entries) entry.last = now;
  showMotion(); playVideos();
});
showMotion();
const buttons = [...document.querySelectorAll('[data-show]')];
for (const button of buttons) button.addEventListener('click', () => {
  const part = button.dataset.show;
  for (const tile of tiles) tile.hidden = part !== 'all' && !tile.dataset.part.split(' ').includes(part);
  layout(true);
  for (const other of buttons) other.setAttribute('aria-pressed', other === button);
});
// For the tests and for measuring: the list of tiles with their pictures.
window.overviewTiles = entries;
document.documentElement.dataset.ready = 'true';
