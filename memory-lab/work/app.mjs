import {$, $$, fmt, trackReading, reducedMotion, PAPER, BLUE, OCHRE, hues, rgb} from '../book.mjs';
import {boxCounts, boxDimension, slope, rasterPolyline, kochCurve, coastline, sampleAttractor, createDLA, SITE_THRESHOLD, percolationField, clusters, lorenzStep, hilbertPoint, orderings, runs, pagesTouched, averageOver, diamondSquare, spectralSurface, measuredHurst, prepareDomains, encodeRange, decodeStep, quadtreeStart, quadtreeAdvance, quadtreeCode, decodeQuadtreeStep, quadtreeBits, psnr, bitsPerBlock, testImage, fieldDomains, sphereTraceField, softShadowField, porosityAOField, walkOnSpheres, wosEstimate} from './engine.mjs';
import {presets, cornerDust} from '../ifs/presets.mjs';
import {seededRandom} from '../engine.mjs';

import {exhibit, visible, plot, fitLine, turnable, pressed, playable, INK} from '../exhibit.mjs';

// A figure in three dimensions turns slowly until the reader takes hold of it: a drag or a key on the
// figure stops the turn, and the button starts and stops it. It does not start by itself where the
// reader has asked for reduced motion.
function slowTurn(el, canvas, button, view, paint) {
  let on = false, looping = false, last = 0;
  const frame = now => {
    const step = Math.min(.05, (now - last) / 1000); last = now;
    if (!on) { looping = false; return; }
    if (visible.has(el)) { view.yaw += .16 * step; paint(); }
    requestAnimationFrame(frame);
  };
  const set = value => {
    on = value; button.setAttribute('aria-pressed', on); button.textContent = on ? 'Ⅱ Stop turning' : '↻ Turn slowly';
    if (on && !looping) { looping = true; last = performance.now(); requestAnimationFrame(frame); }
  };
  button.addEventListener('click', () => set(!on));
  for (const type of ['pointerdown', 'keydown']) canvas.addEventListener(type, () => set(false));
  set(!reducedMotion);
}

// ---------- 1. Box counting ----------
exhibit('#fig-measure', () => {
  const side = 512, canvas = $('#measure-canvas'), ctx = canvas.getContext('2d');
  const shapes = {
    koch: {name: 'dimension log 4 / log 3', exact: Math.log(4) / Math.log(3), make: () => rasterPolyline(kochCurve(6), side)},
    coast: {name: 'made by midpoint displacement with H = 0.75', exact: 1.25, expected: true, make: () => rasterPolyline(coastline(11, .75, 4), side)},
    gasket: {name: 'dimension log 3 / log 2', exact: Math.log(3) / Math.log(2), make: () => sampleAttractor(presets.find(p => p.id === 'gasket').maps, 400000, side)},
    dust: {name: 'dimension log 4 / log 3', exact: Math.log(4) / Math.log(3), make: () => sampleAttractor(cornerDust(1 / 3), 300000, side)}
  };
  const state = {shape: 'koch', k: 4}; let grid, counts;
  function draw() {
    const size = 2 ** state.k, n = side / size, hit = new Uint8Array(n * n), im = ctx.createImageData(side, side);
    for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) if (grid[y * side + x]) hit[Math.floor(y / size) * n + Math.floor(x / size)] = 1;
    for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
      const i = 4 * (y * side + x), on = grid[y * side + x], box = hit[Math.floor(y / size) * n + Math.floor(x / size)];
      const c = on ? hues[0] : box ? [221, 230, 245] : [255, 254, 250];
      im.data[i] = c[0]; im.data[i + 1] = c[1]; im.data[i + 2] = c[2]; im.data[i + 3] = 255;
    }
    ctx.putImageData(im, 0, 0);
    if (size >= 4) { ctx.strokeStyle = 'rgba(49,94,180,.28)'; ctx.lineWidth = 1; ctx.beginPath(); for (let k = 0; k <= n; k++) { ctx.moveTo(k * size + .5, 0); ctx.lineTo(k * size + .5, side); ctx.moveTo(0, k * size + .5); ctx.lineTo(side, k * size + .5); } ctx.stroke(); }
    const shape = shapes[state.shape], here = counts.find(c => c.size === size), D = boxDimension(counts);
    const pts = counts.filter(c => c.size <= 128).map(c => ({x: Math.log10(side / c.size), y: Math.log10(c.count), used: c.size >= 2 && c.size <= 64, colour: c.size === size ? OCHRE : BLUE}));
    plot($('#measure-plot'), pts, {fit: fitLine(pts.filter(p => p.used)), xlabel: 'log 1/ε', ylabel: 'log N'});
    $('#measure-eps').textContent = `${size} px · 1/${n} of the width`;
    $('#measure-n').textContent = fmt(here.count); $('#measure-length').textContent = `${(here.count * size / side).toFixed(2)} widths`;
    $('#measure-d').textContent = D.toFixed(3); $('#measure-exact').textContent = `${shape.expected ? 'about ' : ''}${shape.exact.toFixed(3)}`;
    $('#measure-name').textContent = shape.name;
    pressed($$('[data-shape]'), b => b.dataset.shape === state.shape);
  }
  const load = () => { grid = shapes[state.shape].make(); counts = boxCounts(grid, side); draw(); };
  $$('[data-shape]').forEach(b => b.addEventListener('click', () => { state.shape = b.dataset.shape; load(); }));
  // the slider value 0 is the largest box (128 pixels) and 7 the smallest (1 pixel)
  $('#measure-size').addEventListener('input', e => { state.k = 7 - Math.round(Number(e.target.value)); draw(); });
  load();
});

// ---------- 2. Diffusion-limited aggregation ----------
exhibit('#fig-growth', el => {
  const canvas = $('#growth-canvas'), ctx = canvas.getContext('2d'), small = document.createElement('canvas'), LIMIT = 12000, W = canvas.width;
  // walk: the walker that is being followed. Its particle is already in the cluster, and stays hidden until the walker arrives.
  let dla, seed = 1, running = false, walk = null, stepping = 0;
  ctx.imageSmoothingEnabled = false;
  function draw() {
    const {grid, side, count} = dla; small.width = small.height = side;
    const c = small.getContext('2d'), im = c.createImageData(side, side), hide = walk && !walk.done ? count : 0;
    for (let i = 0; i < grid.length; i++) {
      const t = grid[i] && grid[i] !== hide ? grid[i] / count : -1, k = 4 * i;
      // older particles are darker
      im.data[k] = t < 0 ? 255 : 24 + 80 * t; im.data[k + 1] = t < 0 ? 254 : 52 + 100 * t; im.data[k + 2] = t < 0 ? 250 : 120 + 95 * t; im.data[k + 3] = 255;
    }
    const half = Math.min((side - 1) / 2, Math.max(48, Math.ceil(dla.radius * 1.12) + 4)), corner = (side - 1) / 2 - half;
    c.putImageData(im, 0, 0); ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.drawImage(small, corner, corner, 2 * half + 1, 2 * half + 1, 0, 0, W, W);
    if (walk) {
      const scale = W / (2 * half + 1), at = ([x, y]) => [(x + .5 - corner) * scale, (y + .5 - corner) * scale], [cx, cy] = at([dla.centre, dla.centre]);
      ctx.strokeStyle = 'rgba(85,96,106,.7)'; ctx.lineWidth = 1.2; ctx.setLineDash([6, 5]); ctx.beginPath(); ctx.arc(cx, cy, walk.launch * scale, 0, 2 * Math.PI); ctx.stroke();
      // long jumps are dashed and pale, single steps are solid
      for (const jumps of [true, false]) {
        ctx.setLineDash(jumps ? [3, 4] : []); ctx.strokeStyle = jumps ? 'rgba(161,76,35,.4)' : 'rgba(161,76,35,.62)'; ctx.lineWidth = jumps ? 1.1 : 1.3; ctx.lineJoin = 'round'; ctx.beginPath();
        for (let k = 1; k < walk.shown; k++) {
          const a = walk.path[k - 1], b = walk.path[k]; if ((Math.hypot(b[0] - a[0], b[1] - a[1]) > 1.5) !== jumps) continue;
          ctx.moveTo(...at(a)); ctx.lineTo(...at(b));
        }
        ctx.stroke();
      }
      ctx.setLineDash([]);
      const [x, y] = at(walk.path[walk.shown - 1]); ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, walk.done ? 6 : 5, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke();
    }
    const pts = dla.massRadius().map(m => ({x: Math.log10(m.r), y: Math.log10(m.n), used: m.r >= 4 && m.r <= .7 * dla.radius})), used = pts.filter(p => p.used), D = dla.dimension();
    plot($('#growth-plot'), pts, {fit: used.length >= 3 ? fitLine(used) : null, xlabel: 'log r', ylabel: 'log N'});
    $('#growth-count').textContent = fmt(count - (hide ? 1 : 0)); $('#growth-radius').textContent = `${dla.radius.toFixed(0)} sites`;
    $('#growth-d').textContent = Number.isFinite(D) ? D.toFixed(2) : '—';
    const done = dla.full || count >= LIMIT;
    $('#growth-run').textContent = done ? 'Fully grown' : running ? 'Ⅱ Pause' : '▷ Grow'; $('#growth-run').disabled = done; $('#growth-one').disabled = done;
  }
  function frame() {
    if (!running) return;
    if (visible.has(el)) { const until = performance.now() + 14; while (performance.now() < until && dla.count < LIMIT && dla.add()); }
    if (dla.full || dla.count >= LIMIT) running = false;
    draw(); if (running) requestAnimationFrame(frame);
  }
  const forget = () => { cancelAnimationFrame(stepping); walk = null; $('#growth-walker').textContent = 'No walker has been followed yet.'; };
  // Release one walker and show its path, a few moves in each frame. With reduced motion the whole path appears at once.
  function follow() {
    if (dla.full || dla.count >= LIMIT) return;
    running = false; cancelAnimationFrame(stepping);
    const path = [], launch = dla.radius + 3; dla.add(path);
    walk = {path, launch, shown: reducedMotion ? path.length : 1, done: reducedMotion};
    const arrive = () => {
      const [x, y] = path.at(-1), far = Math.hypot(x - dla.centre, y - dla.centre);
      $('#growth-walker').textContent = `This walker made ${fmt(path.length - 1)} moves. A long jump counts as one move. It stuck ${far.toFixed(0)} sites from the seed.`;
    };
    const advance = () => {
      walk.shown = Math.min(path.length, walk.shown + Math.max(1, Math.ceil(path.length / 150))); walk.done = walk.shown >= path.length;
      draw(); if (walk.done) arrive(); else stepping = requestAnimationFrame(advance);
    };
    $('#growth-walker').textContent = 'The walker is on its way.';
    if (walk.done) { draw(); arrive(); } else stepping = requestAnimationFrame(advance);
  }
  const reset = () => { running = false; forget(); dla = createDLA(301, seed); while (dla.count < 2500 && dla.add()); draw(); };
  $('#growth-run').addEventListener('click', () => { running = !running; if (running) forget(); draw(); if (running) requestAnimationFrame(frame); });
  $('#growth-one').addEventListener('click', follow);
  $('#growth-new').addEventListener('click', () => { seed++; reset(); });
  reset();
});

// ---------- 3. Percolation ----------
exhibit('#fig-percolation', () => {
  const side = 128, canvas = $('#perc-canvas'), ctx = canvas.getContext('2d'), small = document.createElement('canvas');
  small.width = small.height = side; ctx.imageSmoothingEnabled = false;
  let seed = 11, field = percolationField(side, seed), p = SITE_THRESHOLD;
  function draw() {
    const c = clusters(field, side, p), sc = small.getContext('2d'), im = sc.createImageData(side, side), grid = new Uint8Array(side * side);
    for (let i = 0; i < c.label.length; i++) {
      const colour = c.label[i] < 0 ? [255, 254, 250] : c.label[i] === c.largest ? hues[0] : [201, 208, 218];
      if (c.label[i] === c.largest) grid[i] = 1;
      im.data[4 * i] = colour[0]; im.data[4 * i + 1] = colour[1]; im.data[4 * i + 2] = colour[2]; im.data[4 * i + 3] = 255;
    }
    sc.putImageData(im, 0, 0); ctx.drawImage(small, 0, 0, canvas.width, canvas.height);
    $('#perc-value').textContent = `p = ${p.toFixed(4)}`;
    $('#perc-mass').textContent = `${fmt(c.mass)} sites (${(100 * c.mass / Math.max(1, c.occupied)).toFixed(0)}%)`;
    $('#perc-spans').textContent = c.spanning >= 0 ? 'yes' : 'no';
    $('#perc-d').textContent = c.mass >= 300 ? boxDimension(boxCounts(grid, side), {from: 2, to: 32}).toFixed(2) : 'the cluster is too small';
  }
  $('#perc-p').addEventListener('input', e => { p = Number(e.target.value); draw(); });
  $('#perc-critical').addEventListener('click', () => { p = SITE_THRESHOLD; $('#perc-p').value = p; draw(); });
  $('#perc-new').addEventListener('click', () => { field = percolationField(side, ++seed); draw(); });
  draw();
});

// ---------- 4. The Lorenz attractor ----------
exhibit('#fig-lorenz', el => {
  const canvas = $('#lorenz-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, dt = .01, KEEP = 7000, view = {yaw: -.35, pitch: 1.3};
  let a, b, pathA, pathB, gaps, time, running = false, run = 0;
  function start() {
    // settle onto the attractor first, then split the orbit in two
    a = [1 + run, 1, 1]; for (let k = 0; k < 1500; k++) a = lorenzStep(a, dt);
    b = [a[0] + 1e-6, a[1], a[2]]; pathA = []; pathB = []; gaps = []; time = 0; advance(3000);
  }
  function advance(steps) {
    for (let k = 0; k < steps; k++) {
      a = lorenzStep(a, dt); b = lorenzStep(b, dt); time += dt; pathA.push(a); pathB.push(b);
      if (pathA.length % 10 === 0) gaps.push({t: time, d: Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2])});
    }
    if (pathA.length > KEEP) { pathA.splice(0, pathA.length - KEEP); pathB.splice(0, pathB.length - KEEP); }
    if (gaps.length > 900) gaps.splice(0, gaps.length - 900);
  }
  function paint() {
    const cy = Math.cos(view.yaw), sy = Math.sin(view.yaw), cp = Math.cos(view.pitch), sp = Math.sin(view.pitch), S = W / 62;
    const project = ([x, y, z]) => { const xr = x * cy - y * sy, yr = x * sy + y * cy; return [W / 2 + S * xr, W / 2 - S * ((z - 25) * sp - yr * cp)]; };
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.lineJoin = 'round';
    for (const [path, colour] of [[pathA, 'rgba(49,94,180,.55)'], [pathB, 'rgba(161,76,35,.5)']]) {
      ctx.strokeStyle = colour; ctx.lineWidth = 1.3; ctx.beginPath();
      path.forEach((p, k) => { const [x, y] = project(p); if (k) ctx.lineTo(x, y); else ctx.moveTo(x, y); }); ctx.stroke();
    }
    for (const [p, colour] of [[a, BLUE], [b, OCHRE]]) { const [x, y] = project(p); ctx.fillStyle = colour; ctx.beginPath(); ctx.arc(x, y, 7, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke(); }
  }
  function report() {
    const pts = gaps.map(g => ({x: g.t, y: Math.log10(g.d), small: true})), early = gaps.filter(g => g.d < .5 && g.d > 3e-6);
    const rate = early.length > 8 ? slope(early.map(g => g.t), early.map(g => Math.log(g.d))) : NaN;
    plot($('#lorenz-plot'), pts, {guide: pts.length ? {slope: .906 / Math.LN10, intercept: pts[0].y - .906 / Math.LN10 * pts[0].x} : null, xlabel: 'time', ylabel: 'log₁₀ of the distance'});
    const gap = Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]);
    $('#lorenz-time').textContent = time.toFixed(1); $('#lorenz-gap').textContent = gap < .01 ? gap.toExponential(1) : gap.toFixed(2);
    $('#lorenz-rate').textContent = Number.isFinite(rate) ? rate.toFixed(2) : 'the orbits have moved apart';
    $('#lorenz-run').textContent = running ? 'Ⅱ Pause' : '▷ Run';
  }
  const draw = () => { paint(); report(); };
  function frame() { if (!running) return; if (visible.has(el)) { advance(6); draw(); } requestAnimationFrame(frame); }
  turnable(canvas, view, paint);
  slowTurn(el, canvas, $('#lorenz-turn'), view, paint);
  $('#lorenz-run').addEventListener('click', () => { running = !running; draw(); if (running) requestAnimationFrame(frame); });
  $('#lorenz-reset').addEventListener('click', () => { run++; start(); draw(); });
  start(); draw();
});

// ---------- 5. Fractal image compression ----------
exhibit('#fig-compression', () => {
  // state.R is the side of the range blocks, 8 or 4, or 'quad' for blocks of several sizes
  const side = 128, original = testImage(side), state = {R: 8, start: 'black', pass: 0, double: false, tolerance: 13, partition: false}; let code = null, playing = 0;
  function paint(canvas, image, n) {
    const small = document.createElement('canvas'); small.width = small.height = n;
    const c = small.getContext('2d'), im = c.createImageData(n, n);
    for (let i = 0; i < n * n; i++) { const v = Math.max(0, Math.min(255, image[i])); im.data[4 * i] = im.data[4 * i + 1] = im.data[4 * i + 2] = v; im.data[4 * i + 3] = 255; }
    c.putImageData(im, 0, 0); const ctx = canvas.getContext('2d'); ctx.imageSmoothingEnabled = false; ctx.drawImage(small, 0, 0, canvas.width, canvas.height);
  }
  function startImage(n) {
    if (state.start === 'noise') { const random = seededRandom(5); return Float32Array.from({length: n * n}, () => 255 * random()); }
    if (state.start === 'letter') {
      const c = document.createElement('canvas'); c.width = c.height = n; const x = c.getContext('2d');
      x.fillStyle = '#fff'; x.fillRect(0, 0, n, n); x.fillStyle = '#000'; x.font = `600 ${n * .9}px Georgia, serif`; x.textAlign = 'center'; x.textBaseline = 'middle'; x.fillText('F', n / 2, n * .54);
      const d = x.getImageData(0, 0, n, n).data; return Float32Array.from({length: n * n}, (_, i) => d[4 * i]);
    }
    return new Float32Array(n * n);
  }
  function show() {
    const scale = state.double ? 2 : 1, n = side * scale;
    paint($('#pifs-start'), startImage(side), side);
    const quad = state.R === 'quad';
    pressed($$('[data-block]'), b => b.dataset.block === String(state.R)); pressed($$('[data-start]'), b => b.dataset.start === state.start);
    $('#pifs-tolerance-row').hidden = $('#pifs-partition-row').hidden = !quad; $('#pifs-tolerance-value').textContent = `${state.tolerance} grey levels`;
    $('#pifs-pass').disabled = !code; $('#pifs-pass').value = state.pass; $('#pifs-pass-value').textContent = state.pass;
    if (!code) { paint($('#pifs-decoded'), startImage(n), n); $('#pifs-caption').textContent = 'Not encoded yet'; for (const id of ['#pifs-stored', '#pifs-ratio', '#pifs-psnr']) $(id).textContent = '—'; return; }
    let image = startImage(n); for (let k = 0; k < state.pass; k++) image = (quad ? decodeQuadtreeStep : decodeStep)(code, image, scale);
    paint($('#pifs-decoded'), image, n);
    if (quad && state.partition) {   // the blocks of the partition, drawn over the decoded picture
      const canvas = $('#pifs-decoded'), ctx = canvas.getContext('2d'), k = canvas.width / side; ctx.strokeStyle = 'rgba(161,76,35,.85)'; ctx.lineWidth = 1;
      for (const leaf of code.leaves) ctx.strokeRect(leaf.x * k + .5, leaf.y * k + .5, leaf.size * k, leaf.size * k);
    }
    const bits = quad ? 0 : bitsPerBlock(side, state.R), total = quad ? quadtreeBits(code) : code.codes.length * bits;
    $('#pifs-caption').textContent = `After ${state.pass} pass${state.pass === 1 ? '' : 'es'}${state.double ? ', at 256 × 256' : ''}`;
    $('#pifs-stored').textContent = quad ? `${fmt(code.leaves.length)} maps and ${code.treeBits} bits for the tree = ${fmt(Math.ceil(total / 8))} bytes` : `${fmt(code.codes.length)} maps × ${bits} bits = ${fmt(Math.ceil(total / 8))} bytes`;
    $('#pifs-ratio').textContent = `${(8 * side * side / total).toFixed(1)} : 1 · ${(total / (side * side)).toFixed(2)} bits per pixel`;
    $('#pifs-psnr').textContent = state.double ? 'there is no original of this size' : `${psnr(image, original).toFixed(1)} dB`;
  }
  function encode() {
    const button = $('#pifs-encode'), R = state.R, quad = R === 'quad', codes = [];
    const pre = quad ? null : prepareDomains(original, side, R), total = quad ? side * side : (side / R) ** 2, tree = quad ? quadtreeStart(original, side, {tolerance: state.tolerance}) : null;
    clearInterval(playing); code = null; button.disabled = true; show();
    (function chunk() {
      // the search runs in slices of 30 ms so that the page stays responsive
      const until = performance.now() + 30; let done = false;
      if (quad) while (!done && performance.now() < until) done = quadtreeAdvance(tree, 2);
      else { while (codes.length < total && performance.now() < until) codes.push(encodeRange(pre, original, side, R, codes.length)); done = codes.length === total; }
      if (!done) { button.textContent = `Searching ${Math.round(100 * (quad ? tree.covered : codes.length) / total)}%`; setTimeout(chunk, 0); return; }
      code = quad ? quadtreeCode(tree) : {side, R, codes}; button.disabled = false; button.textContent = 'Encode again'; document.documentElement.dataset.encoded = R;
      // Play the decoding once: each pass is one application of the stored maps.
      state.pass = reducedMotion ? 10 : 0; show();
      if (!reducedMotion) playing = setInterval(() => { if (state.pass >= 10) return clearInterval(playing); state.pass++; show(); }, 260);
    })();
  }
  $('#pifs-encode').addEventListener('click', encode);
  const forget = () => { clearInterval(playing); code = null; state.pass = 0; $('#pifs-encode').textContent = 'Encode'; show(); };
  $$('[data-block]').forEach(b => b.addEventListener('click', () => { state.R = b.dataset.block === 'quad' ? 'quad' : Number(b.dataset.block); forget(); }));
  $('#pifs-tolerance').addEventListener('input', e => { state.tolerance = Number(e.target.value); forget(); });
  $('#pifs-partition').addEventListener('change', e => { state.partition = e.target.checked; show(); });
  $$('[data-start]').forEach(b => b.addEventListener('click', () => { state.start = b.dataset.start; show(); }));
  $('#pifs-pass').addEventListener('input', e => { clearInterval(playing); state.pass = Number(e.target.value); show(); });
  $('#pifs-double').addEventListener('change', e => { state.double = e.target.checked; show(); });
  paint($('#pifs-original'), original, side); show();
});

// ---------- 6. Space-filling orders ----------
exhibit('#fig-hilbert', () => {
  const canvas = $('#hilbert-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, names = {hilbert: 'Hilbert', morton: 'Z-order', rows: 'Rows'}, titles = {hilbert: 'Hilbert order', morton: 'Z-order', rows: 'Row order'}, PAGE = 16;
  const state = {kind: 'hilbert', order: 4, w: 4, h: 4, x: 6, y: 6}, cache = new Map();
  const average = (measure, kind, ...rest) => { const key = [measure.name, kind, state.order, state.w, state.h].join(); if (!cache.has(key)) cache.set(key, averageOver(measure, orderings[kind], state.order, state.w, state.h, ...rest)); return cache.get(key); };
  function draw() {
    const n = 2 ** state.order, cell = W / n, indexOf = orderings[state.kind];
    state.w = Math.min(state.w, n); state.h = Math.min(state.h, n); state.x = Math.max(0, Math.min(n - state.w, state.x)); state.y = Math.max(0, Math.min(n - state.h, state.y));
    const centre = (x, y) => [(x + .5) * cell, W - (y + .5) * cell], path = new Array(n * n);
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) path[indexOf(state.order, x, y)] = [x, y];
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W);
    ctx.fillStyle = 'rgba(161,76,35,.13)'; ctx.fillRect(state.x * cell, W - (state.y + state.h) * cell, state.w * cell, state.h * cell);
    const inside = ([x, y]) => x >= state.x && x < state.x + state.w && y >= state.y && y < state.y + state.h;
    ctx.lineCap = 'round';
    for (let k = 1; k < path.length; k++) {
      // the colour runs from blue to ochre along the order, so nearby colours are nearby indices
      const t = k / path.length, both = inside(path[k - 1]) && inside(path[k]);
      ctx.strokeStyle = `rgb(${Math.round(49 + 112 * t)},${Math.round(94 - 18 * t)},${Math.round(180 - 145 * t)})`; ctx.globalAlpha = both ? 1 : .5; ctx.lineWidth = both ? Math.max(3, cell * .28) : Math.max(1.2, cell * .1);
      ctx.beginPath(); ctx.moveTo(...centre(...path[k - 1])); ctx.lineTo(...centre(...path[k])); ctx.stroke();
    }
    ctx.globalAlpha = 1; ctx.strokeStyle = OCHRE; ctx.lineWidth = 3; ctx.strokeRect(state.x * cell + 1.5, W - (state.y + state.h) * cell + 1.5, state.w * cell - 3, state.h * cell - 3);
    $('#hilbert-title').textContent = titles[state.kind]; $('#hilbert-level-value').textContent = `${n} × ${n} cells`;
    $('#hilbert-w').max = $('#hilbert-h').max = Math.min(16, n); $('#hilbert-w').value = state.w; $('#hilbert-h').value = state.h;
    $('#hilbert-w-value').textContent = `${state.w} cells`; $('#hilbert-h-value').textContent = `${state.h} cells`;
    $('#hilbert-table tbody').innerHTML = Object.keys(names).map(kind => `<tr class="${kind === state.kind ? 'active' : ''}"><th scope="row">${names[kind]}</th><td data-runs="${kind}">${runs(orderings[kind], state.order, state.x, state.y, state.w, state.h)}</td><td>${average(runs, kind).toFixed(1)}</td><td>${average(pagesTouched, kind, PAGE).toFixed(1)}</td></tr>`).join('');
    pressed($$('[data-order]'), b => b.dataset.order === state.kind);
  }
  $$('[data-order]').forEach(b => b.addEventListener('click', () => { state.kind = b.dataset.order; draw(); }));
  $('#hilbert-level').addEventListener('input', e => { state.order = Number(e.target.value); draw(); });
  $('#hilbert-w').addEventListener('input', e => { state.w = Number(e.target.value); draw(); });
  $('#hilbert-h').addEventListener('input', e => { state.h = Number(e.target.value); draw(); });
  const place = e => {
    const r = canvas.getBoundingClientRect(), n = 2 ** state.order;
    state.x = Math.round((e.clientX - r.left) / r.width * n - state.w / 2); state.y = Math.round((1 - (e.clientY - r.top) / r.height) * n - state.h / 2); draw();
  };
  canvas.addEventListener('pointermove', place); canvas.addEventListener('pointerdown', place);
  draw();
});

// ---------- 7. Fractal terrain ----------
exhibit('#fig-terrain', () => {
  const canvas = $('#terrain-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, Hpx = canvas.height, view = {yaw: .7, pitch: .62}, state = {H: .7, sea: .34, seed: 5, method: 'midpoint'};
  let land, measured = 0;
  function draw() {
    const {heights, size} = land, n = size - 1, cy = Math.cos(view.yaw), sy = Math.sin(view.yaw), cp = Math.cos(view.pitch), sp = Math.sin(view.pitch), S = W * .41, relief = .62;
    const height = (i, j) => Math.max(state.sea, heights[j * size + i]);
    const project = (i, j) => {
      const x = 2 * i / n - 1, y = 2 * j / n - 1, xr = x * cy - y * sy, yr = x * sy + y * cy;
      return [W / 2 + S * xr, Hpx * .5 + S * yr * sp - S * relief * (height(i, j) - state.sea) * cp, yr];
    };
    const quads = [];
    for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
      const p = [project(i, j), project(i + 1, j), project(i + 1, j + 1), project(i, j + 1)], raw = [heights[j * size + i], heights[j * size + i + 1], heights[(j + 1) * size + i + 1], heights[(j + 1) * size + i]];
      const water = raw.every(v => v <= state.sea), dx = (height(i + 1, j) - height(i, j)) * n / 2, dy = (height(i, j + 1) - height(i, j)) * n / 2;
      // light from the upper left; slopes facing it are pale, slopes facing away are dark
      const light = Math.max(0, Math.min(1, .62 + .34 * (dx * .7 - dy * .5) * relief)), level = Math.max(...raw);
      quads.push({p, depth: p[0][2] + p[2][2], water, light, level});
    }
    quads.sort((a, b) => a.depth - b.depth);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, Hpx); ctx.lineWidth = .6; ctx.lineJoin = 'round';
    for (const q of quads) {
      const t = q.light, snow = Math.max(0, (q.level - .78) / .22);
      const c = q.water ? [198, 212, 238] : [INK[0] + (236 - INK[0]) * t + 14 * snow, INK[1] + (233 - INK[1]) * t + 14 * snow, INK[2] + (222 - INK[2]) * t + 20 * snow].map(v => Math.min(255, Math.round(v)));
      ctx.fillStyle = rgb(c); ctx.strokeStyle = q.water ? 'rgba(49,94,180,.16)' : 'rgba(32,38,42,.16)';
      ctx.beginPath(); ctx.moveTo(q.p[0][0], q.p[0][1]); for (let k = 1; k < 4; k++) ctx.lineTo(q.p[k][0], q.p[k][1]); ctx.closePath(); ctx.fill(); ctx.stroke();
    }
    $('#terrain-h-value').textContent = state.H.toFixed(2); $('#terrain-sea-value').textContent = `${Math.round(state.sea * 100)}% of the height range`;
    $('#terrain-surface').textContent = (3 - state.H).toFixed(2); $('#terrain-coast').textContent = (2 - state.H).toFixed(2);
    $('#terrain-measured').textContent = `${measured.toFixed(2)} · chosen ${state.H.toFixed(2)}`;
    pressed($$('[data-method]'), b => b.dataset.method === state.method);
  }
  const build = () => { land = state.method === 'spectral' ? spectralSurface(6, state.H, state.seed) : diamondSquare(6, state.H, state.seed); measured = measuredHurst(land); draw(); };
  $$('[data-method]').forEach(b => b.addEventListener('click', () => { state.method = b.dataset.method; build(); }));
  turnable(canvas, view, draw);
  slowTurn($('#fig-terrain'), canvas, $('#terrain-turn'), view, draw);
  $('#terrain-h').addEventListener('input', e => { state.H = Number(e.target.value); build(); });
  $('#terrain-sea').addEventListener('input', e => { state.sea = Number(e.target.value); draw(); });
  $('#terrain-new').addEventListener('click', () => { state.seed++; build(); });
  build();
});

// ---------- 8. Geometry by distance: sphere tracing & Walk on Spheres ----------
exhibit('#fig-fields', () => {
  const canvas = $('#fields-canvas'), ctx = canvas.getContext('2d'), W = canvas.width;
  const state = {domain: 'csg', mode: 'wos', bc: 'conductor', walks: 256, angle: 25, seed: 1, probe: [-0.02, -0.52]};
  const defaults = {csg: [-0.02, -0.52], carpet: [0.46, 0.44], julia: [0.64, -0.18]};
  const cache = new Map();
  const toPx = ([x, y]) => [(x + 1) * .5 * W, (1 - y) * .5 * W];
  const fromPx = (px, py) => [px / W * 2 - 1, 1 - py / W * 2];

  // Pre-render topographic iso-distance field per domain for instant 60fps interaction.
  function backdrop(key) {
    if (cache.has(key)) return cache.get(key);
    const off = document.createElement('canvas'); off.width = off.height = W;
    const g = off.getContext('2d'), im = g.createImageData(W, W), oracle = fieldDomains[key].sdf;
    const step = 2; // evaluate on 256x256 and fill 2x2 blocks for snappy startup even on Douady's rabbit
    for (let j = 0; j < W; j += step) for (let i = 0; i < W; i += step) {
      const p = fromPx(i + .5 * step, j + .5 * step), q = oracle(p);
      let r, gr, b;
      if (q.d <= 0) {
        if (q.part === 'outer') { r = 243; gr = 242; b = 236; }
        else { r = 45; gr = 87; b = 166; }
      } else {
        const ring = Math.abs(Math.sin(q.d * 38)) < .09 ? .12 : 0;
        const tint = Math.min(.22, q.d * .28) + ring;
        r = 255 - 110 * tint; gr = 254 - 88 * tint; b = 250 - 38 * tint;
      }
      for (let dj = 0; dj < step && j + dj < W; dj++) for (let di = 0; di < step && i + di < W; di++) {
        const idx = 4 * ((j + dj) * W + (i + di));
        im.data[idx] = r; im.data[idx + 1] = gr; im.data[idx + 2] = b; im.data[idx + 3] = 255;
      }
    }
    g.putImageData(im, 0, 0);
    cache.set(key, off);
    return off;
  }

  function draw() {
    ctx.drawImage(backdrop(state.domain), 0, 0);
    const oracle = fieldDomains[state.domain].sdf;
    const q0 = oracle(state.probe);
    const [sx, sy] = toPx(state.probe);
    const pxScale = W * .5;
    $('#fields-wos-controls').hidden = state.mode !== 'wos';
    $('#fields-ray-controls').hidden = state.mode !== 'ray';
    $('#fields-walks-val').textContent = fmt(state.walks);
    $('#fields-angle-val').textContent = `${state.angle}°`;
    $('#fields-note').textContent = fieldDomains[state.domain].note;
    pressed($$('[data-domain]'), b => b.dataset.domain === state.domain);
    pressed($$('[data-field-mode]'), b => b.dataset.fieldMode === state.mode);
    pressed($$('[data-bc]'), b => b.dataset.bc === state.bc);

    if (state.mode === 'wos') {
      const est = wosEstimate(state.domain, state.probe, state.walks, {seed: 2026 + state.seed * 97, boundaryMode: state.bc});
      // Draw a representative cloud of 28 walks' hit endpoints + faint chords
      const random = seededRandom(2026 + state.seed * 97);
      const preview = Math.min(36, state.walks);
      for (let k = 0; k < preview; k++) {
        const w = walkOnSpheres(state.domain, state.probe, random, {boundaryMode: state.bc});
        ctx.strokeStyle = w.part === 'inner' ? 'rgba(45,87,166,0.22)' : 'rgba(85,96,106,0.16)';
        ctx.lineWidth = 1; ctx.beginPath();
        w.path.forEach((pt, idx) => { const [x, y] = toPx(pt.p); if (idx) ctx.lineTo(x, y); else ctx.moveTo(x, y); });
        ctx.stroke();
        const end = w.path.at(-1), [ex, ey] = toPx(end.p);
        ctx.fillStyle = w.part === 'inner' ? BLUE : '#6e7681';
        ctx.beginPath(); ctx.arc(ex, ey, 3.2, 0, 2 * Math.PI); ctx.fill();
      }
      // Highlight the first walk with its maximal empty jumping spheres ∂B(x_k, d(x_k))
      const hero = est.sampleWalk;
      for (const s of hero.path) {
        if (s.r <= 4e-3) continue;
        const [cx, cy] = toPx(s.p);
        ctx.fillStyle = 'rgba(161,76,35,0.08)'; ctx.strokeStyle = 'rgba(161,76,35,0.58)'; ctx.lineWidth = 1.4;
        ctx.beginPath(); ctx.arc(cx, cy, s.r * pxScale, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
      }
      ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath();
      hero.path.forEach((s, i) => { const [x, y] = toPx(s.p); if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y); });
      ctx.stroke();
      const [hx, hy] = toPx(hero.path.at(-1).p);
      ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(hx, hy, 4.8, 0, 2 * Math.PI); ctx.fill();

      $('#fields-m1-k').innerHTML = 'Estimate of <i>u</i>(<i>x</i><sub>0</sub>)';
      $('#fields-m1').textContent = `${est.mean.toFixed(3)} ± ${est.stderr.toFixed(3)}`;
      $('#fields-m2-k').textContent = state.bc === 'linear' ? 'Exact value (x₀ + 1)/2' : 'Share of walks ending on the inner part';
      $('#fields-m2').textContent = state.bc === 'linear' ? `${(.5 * (state.probe[0] + 1)).toFixed(3)}` : `${(est.innerFraction * 100).toFixed(1)}%`;
      $('#fields-m3-k').textContent = 'Mean number of jumps per walk';
      $('#fields-m3').textContent = est.meanSteps.toFixed(1);
      $('#fields-m4-k').innerHTML = 'Lower bound on distance <i>d</i>(<i>x</i><sub>0</sub>)';
      $('#fields-m4').textContent = Math.max(0, q0.d).toFixed(4);
    } else {
      const rad = state.angle * Math.PI / 180, dir = [Math.cos(rad), Math.sin(rad)];
      const trace = sphereTraceField(state.domain, state.probe, dir);
      // Draw empty sphere-tracing circles along the ray
      for (const s of trace.steps) {
        if (s.r <= 2e-3) continue;
        const [cx, cy] = toPx(s.p);
        ctx.fillStyle = 'rgba(45,87,166,0.08)'; ctx.strokeStyle = 'rgba(45,87,166,0.52)'; ctx.lineWidth = 1.3;
        ctx.beginPath(); ctx.arc(cx, cy, s.r * pxScale, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
      }
      const end = trace.steps.at(-1), [ex, ey] = toPx(end.p);
      ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.2; ctx.beginPath(); ctx.moveTo(sx, sy); ctx.lineTo(ex, ey); ctx.stroke();
      for (const s of trace.steps) {
        const [x, y] = toPx(s.p);
        ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 2.8, 0, 2 * Math.PI); ctx.fill();
      }
      // Compute surface normal at hit, cone soft shadow toward light (0.6, 0.8), and 5-tap porosity AO
      const h = .004, p = end.p;
      const nx = oracle([p[0] + h, p[1]]).d - oracle([p[0] - h, p[1]]).d;
      const ny = oracle([p[0], p[1] + h]).d - oracle([p[0], p[1] - h]).d;
      const nl = Math.hypot(nx, ny) || 1, n = [nx / nl, ny / nl];
      const sh = softShadowField(state.domain, [p[0] + n[0] * .01, p[1] + n[1] * .01], [.65, .76]);
      const ao = porosityAOField(state.domain, p, n);
      ctx.strokeStyle = BLUE; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(ex, ey); ctx.lineTo(ex + n[0] * 26, ey - n[1] * 26); ctx.stroke();
      ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(ex, ey, 5.2, 0, 2 * Math.PI); ctx.fill();

      $('#fields-m1-k').textContent = 'Steps of the ray';
      $('#fields-m1').textContent = `${trace.steps.length} (${trace.part === 'inner' ? 'reached the inner part' : 'reached the outer wall'})`;
      $('#fields-m2-k').textContent = 'Distance along the ray, t';
      $('#fields-m2').textContent = trace.distance.toFixed(4);
      $('#fields-m3-k').textContent = 'Soft shadow';
      $('#fields-m3').textContent = `${(sh * 100).toFixed(0)}% lit`;
      $('#fields-m4-k').textContent = 'Open space nearby (5 samples)';
      $('#fields-m4').textContent = `${(ao * 100).toFixed(0)}% open`;
    }
    // Draw probe origin dot
    ctx.fillStyle = OCHRE; ctx.strokeStyle = PAPER; ctx.lineWidth = 2.4;
    ctx.beginPath(); ctx.arc(sx, sy, 6, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
  }

  function moveProbe(e) {
    const b = canvas.getBoundingClientRect();
    const p = fromPx((e.clientX - b.left) / b.width * W, (e.clientY - b.top) / b.height * W);
    if (fieldDomains[state.domain].sdf(p).d > .012) { state.probe = p; draw(); }
  }
  let dragging = false;
  canvas.addEventListener('pointerdown', e => { dragging = true; canvas.setPointerCapture(e.pointerId); moveProbe(e); });
  canvas.addEventListener('pointermove', e => { if (dragging) moveProbe(e); });
  canvas.addEventListener('pointerup', () => { dragging = false; });
  $$('[data-domain]').forEach(b => b.addEventListener('click', () => { state.domain = b.dataset.domain; state.probe = [...defaults[state.domain]]; draw(); }));
  $$('[data-field-mode]').forEach(b => b.addEventListener('click', () => { state.mode = b.dataset.fieldMode; draw(); }));
  $$('[data-bc]').forEach(b => b.addEventListener('click', () => { state.bc = b.dataset.bc; draw(); }));
  $('#fields-walks').addEventListener('input', e => { state.walks = Number(e.target.value); draw(); });
  $('#fields-angle').addEventListener('input', e => { state.angle = Number(e.target.value); draw(); });
  $('#fields-resample').addEventListener('click', () => { state.seed++; draw(); });
  draw();
});

// Sliders marked data-play get a button that runs them through their range.
playable();
trackReading($$('.atlas .opening, .atlas .chapter'));
document.documentElement.dataset.ready = 'true';
