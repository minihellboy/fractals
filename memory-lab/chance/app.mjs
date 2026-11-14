import {$, $$, fmt, trackReading, reducedMotion, PAPER, BLUE, OCHRE, hues} from '../book.mjs';
import {exhibit, visible, plot, fitLine, pressed, MUTED, LINE, playable} from '../exhibit.mjs';
import {brownianPath, enlarge, rangeOf, graphBoxCounts, levelBoxCounts, scalingDimension, walkTrace, outsideOf, frontierOf, boxCounts, boxDimension, wilson, branch, drivingMotion, loewnerTraceAt, refineTimes, sleDimension, slePhase, hexField, hexColour, hexCentre, explorationPath, fractalPercolation, survivorCounts, percolationDimension, extinctionProbability, measuredDimension, leftCluster} from './engine.mjs';

const range = (from, to) => Array.from({length: to - from + 1}, (_, k) => from + k);
// A long measurement runs in short slices, and only while its exhibit is on screen.
// work() does a little and returns true when nothing is left; after() reports the state so far:
// once per slice, or a few times a second for a reader who asked for reduced motion.
function inSlices(el, work, after) {
  let finished = false, reported = 0;
  const tick = () => {
    if (visible.has(el)) {
      const until = performance.now() + 10; do finished = work(); while (!finished && performance.now() < until);
      if (finished || !reducedMotion || until - reported > 300) { reported = until; after(); }
    }
    if (!finished) requestAnimationFrame(tick);
  };
  requestAnimationFrame(tick);
}
// The average of a random length at several sizes, and the exponent with which it grows.
function growth(sizes, sample, target) {
  const sums = sizes.map(() => 0); let samples = 0;
  return {
    sizes, target,
    get samples() { return samples; },
    step() { sizes.forEach((size, i) => { sums[i] += sample(size, samples, i); }); samples++; return samples >= target; },
    points() { return sizes.map((size, i) => ({x: Math.log10(size), y: Math.log10(sums[i] / samples)})); },
    local() { const k = sizes.length - 1; return Math.log(sums[k] / sums[k - 1]) / Math.log(sizes[k] / sizes[k - 1]); }
  };
}

// ---------- 1. Brownian motion ----------
exhibit('#fig-brownian', () => {
  const N = 2 ** 17, whole = $('#bm-whole'), zoom = $('#bm-zoom'), W = whole.width, H = whole.height, SPAN = 3.4, MARKS = 16, PLOT = H - MARKS - 4;
  const state = {seed: 1, c: 16, start: .38, equal: false}; let path;
  // One path against time on the fixed vertical scale, with marks where it is back at its starting height.
  function panel(canvas, values, centre) {
    const ctx = canvas.getContext('2d'), n = values.length - 1, scale = PLOT / SPAN, y = v => PLOT / 2 - (v - centre) * scale, home = values[0];
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.setLineDash([5, 4]); ctx.beginPath(); ctx.moveTo(0, Math.round(y(home)) + .5); ctx.lineTo(W, Math.round(y(home)) + .5); ctx.stroke(); ctx.setLineDash([]);
    ctx.beginPath(); ctx.moveTo(0, PLOT + 3.5); ctx.lineTo(W, PLOT + 3.5); ctx.stroke();
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, W, PLOT); ctx.clip();
    ctx.strokeStyle = BLUE; ctx.lineWidth = 1.25; ctx.beginPath();
    const marks = [];
    for (let px = 0; px < W; px++) {
      const a = Math.floor(px * n / W), b = Math.min(n, Math.max(a + 1, Math.floor((px + 1) * n / W))); let low = Infinity, high = -Infinity, back = false;
      for (let i = a; i <= b; i++) { const v = values[i]; if (v < low) low = v; if (v > high) high = v; if (i < b && (v - home) * (values[i + 1] - home) <= 0) back = true; }
      ctx.moveTo(px + .5, y(high) - .6); ctx.lineTo(px + .5, y(low) + .6);
      if (back) marks.push(px);
    }
    ctx.stroke(); ctx.restore();
    ctx.fillStyle = OCHRE; for (const px of marks) ctx.fillRect(px, PLOT + 6, 1, MARKS - 6);
    return {y, ctx};
  }
  function draw() {
    const w = 1 / state.c, first = Math.round(state.start * N), size = Math.round(w * N), all = rangeOf(path), piece = rangeOf(path, first, first + size);
    const top = panel(whole, path, (all.low + all.high) / 2), x0 = state.start * W, x1 = (state.start + w) * W;
    top.ctx.fillStyle = 'rgba(161,76,35,.10)'; top.ctx.strokeStyle = OCHRE; top.ctx.lineWidth = 2;
    const boxTop = Math.max(1, top.y(piece.high) - 3), boxBottom = Math.min(PLOT - 1, top.y(piece.low) + 3);
    top.ctx.fillRect(x0, boxTop, Math.max(2, x1 - x0), boxBottom - boxTop); top.ctx.strokeRect(x0, boxTop, Math.max(2, x1 - x0), boxBottom - boxTop);
    const enlarged = enlarge(path, state.start, w, state.equal), r = rangeOf(enlarged);
    panel(zoom, enlarged, (r.low + r.high) / 2);
    const factor = state.equal ? state.c : Math.sqrt(state.c);
    $('#bm-factors').textContent = `time × ${state.c} · height × ${factor}`;
    $('#bm-start-value').textContent = `t = ${state.start.toFixed(3)}`;
    $('#bm-range').textContent = all.size.toFixed(2); $('#bm-piece').textContent = `${r.size.toFixed(2)}${r.size > SPAN ? ' · too tall for the frame' : ''}`;
    $('#bm-start').value = Math.round(1000 * state.start / (1 - w));
    pressed($$('[data-window]'), b => Number(b.dataset.window) === state.c); pressed($$('[data-height]'), b => (b.dataset.height === 'equal') === state.equal);
  }
  function load() {
    path = brownianPath(N, state.seed);
    const all = rangeOf(path), boxes = range(4, 12), sums = boxes.map(k => ({size: 2 ** -k, count: 0}));
    for (let j = 0; j < 17; j++) levelBoxCounts(path, all.low + all.size * (.15 + .7 * j / 16), boxes).forEach((c, i) => { sums[i].count += c.count; });
    $('#bm-graph-d').textContent = scalingDimension(graphBoxCounts(path, boxes)).toFixed(2);
    $('#bm-level-d').textContent = scalingDimension(sums).toFixed(2);
    draw();
  }
  const move = start => { state.start = Math.max(0, Math.min(1 - 1 / state.c, start)); draw(); };
  $$('[data-window]').forEach(b => b.addEventListener('click', () => { const centre = state.start + .5 / state.c; state.c = Number(b.dataset.window); move(centre - .5 / state.c); }));
  $$('[data-height]').forEach(b => b.addEventListener('click', () => { state.equal = b.dataset.height === 'equal'; draw(); }));
  $('#bm-start').addEventListener('input', e => move(Number(e.target.value) / 1000 * (1 - 1 / state.c)));
  $('#bm-new').addEventListener('click', () => { state.seed++; load(); });
  let dragging = false;
  const place = e => { const r = whole.getBoundingClientRect(); move((e.clientX - r.left) / r.width - .5 / state.c); };
  whole.addEventListener('pointerdown', e => { dragging = true; whole.setPointerCapture(e.pointerId); place(e); });
  whole.addEventListener('pointermove', e => { if (dragging) place(e); });
  for (const type of ['pointerup', 'pointercancel']) whole.addEventListener(type, () => { dragging = false; });
  whole.addEventListener('keydown', e => { const step = {ArrowLeft: -1, ArrowRight: 1}[e.key]; if (!step) return; e.preventDefault(); move(state.start + step / (8 * state.c)); });
  load();
});

// ---------- 2. The outer boundary of a random walk ----------
exhibit('#fig-hull', el => {
  const RADIUS = 250, canvas = $('#hull-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, buffer = document.createElement('canvas');
  let seed = 1, total = 0, view, playing = 0;
  function show(limit) {
    const w = walkTrace(RADIUS, seed, limit), {grid, side} = w, out = outsideOf(grid, side), frontier = frontierOf(grid, out, side);
    if (limit === Infinity) {
      // frame the finished walk; the replay keeps this frame
      let x0 = side, x1 = 0, y0 = side, y1 = 0;
      for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) if (grid[y * side + x]) { if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; }
      const size = Math.min(side, Math.ceil(Math.max(x1 - x0, y1 - y0) * 1.08) + 8);
      view = {size, x: Math.max(0, Math.min(side - size, Math.round((x0 + x1 - size) / 2))), y: Math.max(0, Math.min(side - size, Math.round((y0 + y1 - size) / 2)))};
      total = w.steps;
    }
    const {size} = view; buffer.width = buffer.height = size;
    const bc = buffer.getContext('2d'), im = bc.createImageData(size, size);
    for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
      const i = (y + view.y) * side + x + view.x, k = 4 * (y * size + x), c = frontier[i] ? hues[0] : grid[i] ? [168, 177, 190] : out[i] ? [255, 254, 250] : [233, 231, 222];
      im.data[k] = c[0]; im.data[k + 1] = c[1]; im.data[k + 2] = c[2]; im.data[k + 3] = 255;
    }
    bc.putImageData(im, 0, 0); ctx.imageSmoothingEnabled = size > W; ctx.imageSmoothingQuality = 'high'; ctx.drawImage(buffer, 0, 0, W, W);
    // where the walk started
    const centre = (side / 2 - view.x + .5) * W / size, centreY = (side / 2 - view.y + .5) * W / size;
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(centre, centreY, 5, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke();
    const counts = boxCounts(frontier, side), enough = w.steps >= 400;
    const pts = counts.filter(c => c.size <= 256).map(c => ({x: Math.log10(side / c.size), y: Math.log10(c.count), used: c.size >= 4 && c.size <= 64}));
    plot($('#hull-plot'), pts, {fit: enough ? fitLine(pts.filter(p => p.used)) : null, xlabel: 'log 1/ε', ylabel: 'log N'});
    $('#hull-steps').textContent = limit === Infinity ? fmt(w.steps) : `${fmt(w.steps)} of ${fmt(total)}`;
    $('#hull-d').textContent = enough ? boxDimension(counts, {from: 4, to: 64}).toFixed(2) : '—';
    $('#hull-trace-d').textContent = enough ? boxDimension(boxCounts(grid, side), {from: 4, to: 64}).toFixed(2) : '—';
    $('#hull-run').textContent = playing ? 'Ⅱ Stop' : '▷ Replay';
  }
  function replay() {
    // the same walk again, in stages
    const stages = reducedMotion ? 6 : 150; let stage = 0;
    const next = () => {
      if (!playing) return;
      if (visible.has(el)) { stage++; if (stage >= stages) { playing = 0; show(Infinity); return; } show(Math.ceil(total * (stage / stages) ** 1.6)); }
      playing = reducedMotion ? setTimeout(next, 320) : requestAnimationFrame(next);
    };
    playing = 1; next();
  }
  $('#hull-run').addEventListener('click', () => { if (playing) { playing = 0; show(Infinity); } else replay(); });
  $('#hull-new').addEventListener('click', () => { playing = 0; seed++; show(Infinity); });
  show(Infinity);
});

// ---------- 3. Uniform spanning trees and loop-erased walks ----------
exhibit('#fig-loops', el => {
  const canvas = $('#loops-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, state = {n: 64, seed: 1};
  const meter = growth([8, 16, 32, 64, 128], (n, k, i) => branch(wilson(n, 1000 + 7 * k + i), 0).length - 1, 120);
  function draw() {
    const n = state.n, parent = wilson(n, state.seed), path = branch(parent, 0), cell = W / n, at = v => [(v % n + .5) * cell, W - (Math.floor(v / n) + .5) * cell];
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.lineCap = 'round'; ctx.lineJoin = 'round';
    ctx.strokeStyle = 'rgba(49,94,180,.42)'; ctx.lineWidth = Math.max(1, cell * .24); ctx.beginPath();
    for (let v = 0; v < n * n; v++) if (parent[v] >= 0) { ctx.moveTo(...at(v)); ctx.lineTo(...at(parent[v])); }
    ctx.stroke();
    ctx.strokeStyle = OCHRE; ctx.lineWidth = Math.max(2.4, cell * .5); ctx.beginPath(); path.forEach((v, k) => { if (k) ctx.lineTo(...at(v)); else ctx.moveTo(...at(v)); }); ctx.stroke();
    for (const v of [0, n * n - 1]) { ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(...at(v), Math.max(5, cell * .5), 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke(); }
    $('#loops-length').textContent = fmt(path.length - 1); $('#loops-shortest').textContent = fmt(2 * (n - 1));
    pressed($$('[data-grid]'), b => Number(b.dataset.grid) === n);
  }
  function report() {
    const pts = meter.points();
    plot($('#loops-plot'), pts, {fit: fitLine(pts), guide: {slope: 1.25, intercept: pts[0].y - 1.25 * pts[0].x}, xlabel: 'log n', ylabel: 'log steps'});
    $('#loops-d').textContent = fitLine(pts).slope.toFixed(2); $('#loops-samples').textContent = fmt(meter.samples);
  }
  $$('[data-grid]').forEach(b => b.addEventListener('click', () => { state.n = Number(b.dataset.grid); draw(); }));
  $('#loops-new').addEventListener('click', () => { state.seed++; draw(); });
  draw(); inSlices(el, () => meter.step(), report);
});

// ---------- 4. Schramm–Loewner evolution ----------
exhibit('#fig-sle', el => {
  const canvas = $('#sle-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, FINEST = 76800, FULL = 2400, DRAFT = 600, LIMIT = 5200, PASSES = 3, GAP = 1 / 140;
  const state = {kappa: 2, seed: 5}, names = {simple: 'a simple curve', touching: 'touches itself and the real line', filling: 'fills the half-plane'};
  let motion, job = 0, timer = 0;
  const every = count => Array.from({length: count + 1}, (_, k) => k * FINEST / count);
  const label = kappa => Math.abs(kappa - 8 / 3) < .01 ? '8/3' : String(Number(kappa.toFixed(1)));
  // The driving function √κ·B at the chosen times of the finest grid.
  const driven = index => ({times: Float64Array.from(index, i => i / FINEST), driving: Float64Array.from(index, i => Math.sqrt(state.kappa) * motion[i])});
  function paint({xs, ys}, draft) {
    const n = xs.length - 1; let x0 = 0, x1 = 0, y1 = 0;
    for (let k = 0; k <= n; k++) { if (xs[k] < x0) x0 = xs[k]; if (xs[k] > x1) x1 = xs[k]; if (ys[k] > y1) y1 = ys[k]; }
    const pad = 28, base = H - 30.5, scale = Math.min((W - 2 * pad) / Math.max(x1 - x0, 1), (base - pad) / Math.max(y1, 1)), ox = W / 2 - scale * (x0 + x1) / 2;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(0, base); ctx.lineTo(W, base); ctx.moveTo(Math.round(ox) + .5, base); ctx.lineTo(Math.round(ox) + .5, base + 7); ctx.stroke();
    ctx.fillStyle = MUTED; ctx.font = '15px Geist, sans-serif'; ctx.textAlign = 'center'; ctx.fillText('0', ox, base + 22); ctx.textAlign = 'right'; ctx.fillText('the real line', W - 10, base + 22);
    // A stroke much longer than its neighbours is a place where the curve moves too fast for the time
    // steps. It is drawn pale, because the true curve does not run straight there.
    const far = draft ? Infinity : 3 * GAP * Math.max(x1 - x0, y1), long = k => Math.hypot(xs[k] - xs[k - 1], ys[k] - ys[k - 1]) > far;
    ctx.lineJoin = 'round'; ctx.lineCap = 'round'; ctx.strokeStyle = 'rgba(85,96,106,.3)'; ctx.lineWidth = 1; ctx.beginPath();
    for (let k = 1; k <= n; k++) if (long(k)) { ctx.moveTo(ox + scale * xs[k - 1], base - scale * ys[k - 1]); ctx.lineTo(ox + scale * xs[k], base - scale * ys[k]); }
    ctx.stroke();
    // the colour runs from blue to ochre along the curve
    const bands = 48; ctx.lineWidth = 1.6;
    for (let s = 0; s < bands; s++) {
      const first = Math.floor(s * n / bands), last = Math.floor((s + 1) * n / bands), t = s / (bands - 1);
      ctx.strokeStyle = `rgb(${Math.round(49 + 112 * t)},${Math.round(94 - 18 * t)},${Math.round(180 - 145 * t)})`; ctx.beginPath(); ctx.moveTo(ox + scale * xs[first], base - scale * ys[first]);
      for (let k = first + 1; k <= last; k++) { if (long(k)) ctx.moveTo(ox + scale * xs[k], base - scale * ys[k]); else ctx.lineTo(ox + scale * xs[k], base - scale * ys[k]); }
      ctx.stroke();
    }
    $('#sle-kappa-value').textContent = `κ = ${label(state.kappa)}`; $('#sle-phase').textContent = names[slePhase(state.kappa)];
    $('#sle-d').textContent = sleDimension(state.kappa).toFixed(3); $('#sle-steps').textContent = draft ? `${fmt(n)} for a first sketch` : fmt(n);
    pressed($$('.tile-switch [data-kappa]'), k => Math.abs(Number(k.dataset.kappa) - state.kappa) < .01);
    $$('#sle-table [data-kappa]').forEach(k => k.closest('tr').classList.toggle('active', Math.abs(Number(k.dataset.kappa) - state.kappa) < .01));
    return Math.max(x1 - x0, y1);
  }
  // A quick sketch at once; then the full curve a part at a time; then two passes that add
  // time steps where the curve moves far in one step.
  function sketch() { const {times, driving} = driven(every(DRAFT)); el.dataset.settled = 'false'; job++; paint(loewnerTraceAt(times, driving), true); }
  function settle() {
    const mine = ++job; let index = every(FULL), pass = 0;
    const run = () => {
      const {times, driving} = driven(index), n = index.length - 1, xs = new Float64Array(n + 1), ys = new Float64Array(n + 1); let m = 1;
      const slice = () => {
        if (mine !== job) return;
        if (visible.has(el)) { const until = performance.now() + 12; while (m <= n && performance.now() < until) { const to = Math.min(n, m + 47); loewnerTraceAt(times, driving, m, to, xs, ys); m = to + 1; } }
        if (m <= n) return requestAnimationFrame(slice);
        const size = paint({xs, ys}, false), finer = pass < PASSES ? refineTimes(index, xs, ys, GAP * size, LIMIT) : index;
        if (finer.length === index.length) { el.dataset.settled = 'true'; return; }
        index = finer; pass++; requestAnimationFrame(run);
      };
      slice();
    };
    run();
  }
  const set = (kappa, wait) => { state.kappa = kappa; clearTimeout(timer); sketch(); if (wait) timer = setTimeout(settle, 220); else settle(); };
  $('#sle-kappa').addEventListener('input', e => set(Number(e.target.value), true));
  $('#sle-kappa').addEventListener('change', e => set(Number(e.target.value), false));
  $$('[data-kappa]').forEach(k => k.addEventListener('click', () => { const kappa = Math.abs(Number(k.dataset.kappa) - 8 / 3) < .01 ? 8 / 3 : Number(k.dataset.kappa); $('#sle-kappa').value = kappa; set(kappa, false); }));
  $('#sle-new').addEventListener('click', () => { state.seed++; motion = drivingMotion(FINEST, state.seed); set(state.kappa, false); });
  motion = drivingMotion(FINEST, state.seed); set(state.kappa, false);
});

// ---------- 5. The percolation exploration path ----------
exhibit('#fig-interface', el => {
  const canvas = $('#hex-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, ROW = Math.sqrt(3) / 2, R = 1 / Math.sqrt(3), state = {n: 32, seed: 1};
  const meter = growth([8, 16, 32, 64, 128], (n, k, i) => explorationPath(hexField(n, n, 5000 + 13 * k + i), n, n).steps, 200);
  const corners = range(0, 5).map(k => [R * Math.cos(Math.PI / 6 + k * Math.PI / 3), R * Math.sin(Math.PI / 6 + k * Math.PI / 3)]);
  function draw() {
    const n = state.n, field = hexField(n, n, state.seed), path = explorationPath(field, n, n);
    // the region and one ring of boundary hexagons around it
    const left = -1.5, right = n + 1, bottom = -ROW - R, top = n * ROW + R, scale = Math.min(W / (right - left), H / (top - bottom));
    const px = x => W / 2 + scale * (x - (left + right) / 2), py = y => H / 2 - scale * (y - (bottom + top) / 2);
    const groups = {dark: [], light: [], darkWall: [], lightWall: []};
    for (let r = -1; r <= n; r++) for (let c = -1; c <= n; c++) {
      const q = c - Math.floor(r / 2), inside = r >= 0 && r < n && c >= 0 && c < n, dark = hexColour(field, n, n, q, r);
      groups[inside ? (dark ? 'dark' : 'light') : dark ? 'darkWall' : 'lightWall'].push(hexCentre(q, r));
    }
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    for (const [name, colour] of [['light', '#fbf9f1'], ['dark', '#93aad8'], ['lightWall', '#dedbcf'], ['darkWall', '#3f66b0']]) {
      ctx.fillStyle = colour; ctx.beginPath();
      for (const [x, y] of groups[name]) corners.forEach(([dx, dy], k) => { if (k) ctx.lineTo(px(x + dx), py(y + dy)); else ctx.moveTo(px(x + dx), py(y + dy)); });
      ctx.fill();
      if (scale > 9) { ctx.strokeStyle = 'rgba(32,38,42,.14)'; ctx.lineWidth = 1; ctx.beginPath(); for (const [x, y] of groups[name]) { corners.forEach(([dx, dy], k) => { if (k) ctx.lineTo(px(x + dx), py(y + dy)); else ctx.moveTo(px(x + dx), py(y + dy)); }); ctx.closePath(); } ctx.stroke(); }
    }
    ctx.strokeStyle = OCHRE; ctx.lineWidth = Math.max(1.8, scale * .24); ctx.lineJoin = 'round'; ctx.lineCap = 'round'; ctx.beginPath();
    path.points.forEach(([x, y], k) => { if (k) ctx.lineTo(px(x), py(y)); else ctx.moveTo(px(x), py(y)); }); ctx.stroke();
    $('#hex-steps').textContent = fmt(path.steps); pressed($$('[data-hex]'), b => Number(b.dataset.hex) === n);
  }
  function report() {
    const pts = meter.points();
    plot($('#hex-plot'), pts, {fit: fitLine(pts), guide: {slope: 1.75, intercept: pts.at(-1).y - 1.75 * pts.at(-1).x}, xlabel: 'log n', ylabel: 'log steps'});
    $('#hex-d').textContent = fitLine(pts).slope.toFixed(2); $('#hex-local').textContent = meter.local().toFixed(2); $('#hex-samples').textContent = fmt(meter.samples);
  }
  $$('[data-hex]').forEach(b => b.addEventListener('click', () => { state.n = Number(b.dataset.hex); draw(); }));
  $('#hex-new').addEventListener('click', () => { state.seed++; draw(); });
  draw(); inSlices(el, () => meter.step(), report);
});

// ---------- 6. Mandelbrot percolation ----------
exhibit('#fig-cantor', () => {
  const canvas = $('#cantor-canvas'), ctx = canvas.getContext('2d'), small = document.createElement('canvas'), DEEPEST = {2: 9, 3: 6}, state = {M: 2, p: .7, depth: 7, seed: 1};
  let sample;
  const load = () => { sample = fractalPercolation(state.M, DEEPEST[state.M], state.seed); state.depth = Math.min(state.depth, DEEPEST[state.M]); };
  function draw() {
    const {M, p} = state, k = state.depth, n = M ** k, t = sample.levels[k], joined = leftCluster(sample, k, p), counts = survivorCounts(sample, p).slice(0, k + 1);
    small.width = small.height = n; const sc = small.getContext('2d'), im = sc.createImageData(n, n);
    for (let i = 0; i < n * n; i++) {
      const c = !(t[i] < p) ? [255, 254, 250] : joined.mask[i] ? hues[0] : [147, 170, 216];
      im.data[4 * i] = c[0]; im.data[4 * i + 1] = c[1]; im.data[4 * i + 2] = c[2]; im.data[4 * i + 3] = 255;
    }
    sc.putImageData(im, 0, 0);
    const W = n * Math.max(1, Math.round(760 / n)); canvas.width = canvas.height = W; ctx.imageSmoothingEnabled = false; ctx.drawImage(small, 0, 0, W, W);
    if (n <= 32) { ctx.strokeStyle = 'rgba(32,38,42,.16)'; ctx.lineWidth = 1; ctx.beginPath(); for (let j = 1; j < n; j++) { const at = Math.round(j * W / n) + .5; ctx.moveTo(at, 0); ctx.lineTo(at, W); ctx.moveTo(0, at); ctx.lineTo(W, at); } ctx.stroke(); }
    const expected = percolationDimension(M, p), measured = measuredDimension(counts, M, 3), dead = extinctionProbability(M, p);
    $('#cantor-p-value').textContent = `p = ${p.toFixed(3)} · pM² = ${(p * M * M).toFixed(2)}`; $('#cantor-depth-value').textContent = `${k} · ${fmt(n)} × ${fmt(n)} parts`;
    $('#cantor-count').textContent = `${fmt(counts[k])} of ${fmt(n * n)}`;
    $('#cantor-measured').textContent = counts[k] === 0 ? 'nothing is left' : Number.isFinite(measured) ? measured.toFixed(2) : '—';
    $('#cantor-d').textContent = Number.isFinite(expected) ? expected.toFixed(3) : 'it dies out: pM² ≤ 1';
    $('#cantor-dead').textContent = dead === 1 ? '100%' : dead === 0 ? '0%' : dead < 5e-5 ? 'below 0.01%' : `${(100 * dead).toFixed(dead < .01 ? 2 : 1)}%`;
    $('#cantor-cross').textContent = joined.crosses ? 'yes' : 'no';
    $('#cantor-depth').max = DEEPEST[M]; $('#cantor-depth').value = k; pressed($$('[data-divide]'), b => Number(b.dataset.divide) === M);
  }
  $$('[data-divide]').forEach(b => b.addEventListener('click', () => { state.M = Number(b.dataset.divide); state.depth = state.M === 2 ? 7 : 5; load(); draw(); }));
  $('#cantor-p').addEventListener('input', e => { state.p = Number(e.target.value); draw(); });
  $('#cantor-depth').addEventListener('input', e => { state.depth = Number(e.target.value); draw(); });
  $('#cantor-new').addEventListener('click', () => { state.seed++; load(); draw(); });
  load(); draw();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
document.documentElement.dataset.ready = 'true';
