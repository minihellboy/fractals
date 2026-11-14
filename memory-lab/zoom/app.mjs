import {$, $$, fmt, trackReading, PAPER, BLUE, OCHRE, hues} from '../book.mjs';
import {exhibit, plot, fitLine, turnable, pressed, MUTED, LINE, playable} from '../exhibit.mjs';
import {sequenceIndex, sequenceGap, sequenceCover, sequenceSpectrum, sequenceTransition, measuredSequenceSpectrum, carpet, carpetDimensions, carpetSpectrum, rasterCarpet, rasterCantor, rasterProduct, rasterOverlap, overlapShare, nearCoincidences, similarityDimension, KOCH_EXPONENT, kochPoint, lift, pathLength, verticalDistance, heisenbergBalls} from './engine.mjs';
import {boxCounts, boxDimension} from '../work/engine.mjs';
import {seededRandom} from '../engine.mjs';

const WASH = [221, 230, 245], PAPER_RGB = [255, 254, 250], INK = '#20262a';
const superscript = n => String(n).replace(/[-0-9]/g, d => ({'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'})[d]);
// A square picture of 0/1 cells, row 0 on top. With mesh > 0, mesh squares that meet the set are shaded.
function paint(canvas, grid, res, mesh = 0) {
  const small = document.createElement('canvas'); small.width = small.height = res;
  const c = small.getContext('2d'), im = c.createImageData(res, res), n = mesh ? res / mesh : 0, hit = mesh ? new Uint8Array(n * n) : null;
  if (mesh) for (let y = 0; y < res; y++) for (let x = 0; x < res; x++) if (grid[y * res + x]) hit[Math.floor(y / mesh) * n + Math.floor(x / mesh)] = 1;
  for (let y = 0; y < res; y++) for (let x = 0; x < res; x++) {
    const i = 4 * (y * res + x), colour = grid[y * res + x] ? hues[0] : mesh && hit[Math.floor(y / mesh) * n + Math.floor(x / mesh)] ? WASH : PAPER_RGB;
    im.data[i] = colour[0]; im.data[i + 1] = colour[1]; im.data[i + 2] = colour[2]; im.data[i + 3] = 255;
  }
  c.putImageData(im, 0, 0);
  const ctx = canvas.getContext('2d'); ctx.imageSmoothingEnabled = false; ctx.drawImage(small, 0, 0, canvas.width, canvas.height);
  if (mesh >= 8) { const step = mesh * canvas.width / res; ctx.strokeStyle = 'rgba(49,94,180,.28)'; ctx.lineWidth = 1; ctx.beginPath(); for (let k = 0; k <= n; k++) { ctx.moveTo(k * step + .5, 0); ctx.lineTo(k * step + .5, canvas.height); ctx.moveTo(0, k * step + .5); ctx.lineTo(canvas.width, k * step + .5); } ctx.stroke(); }
  return ctx;
}
// Rows next to a marked row are marked too, so that a single line survives a reduction of the picture.
function thicken(grid, res) {
  const out = grid.slice();
  for (let y = 1; y + 1 < res; y++) for (let x = 0; x < res; x++) if (grid[(y + 1) * res + x] || grid[(y - 1) * res + x]) out[y * res + x] = 1;
  return out;
}
// The exponent of a window: the slope of log N against log(R/r) for meshes from R/4 to R/64.
const windowExponent = counts => boxDimension(counts, {from: 8, to: 128});
const MCMULLEN = carpet(2, 3, [[0, 0], [0, 2], [1, 1]]);
// The carpet built in chapter 4 is also offered in chapter 5.
let ownCarpet = MCMULLEN;

// ---------- 1. Two scales ----------
exhibit('#fig-scales', () => {
  const RES = 512, canvas = $('#scale-canvas'), map = $('#scale-map');
  const sets = {
    gasket: {name: 'log 3 / log 2', c: carpet(2, 2, [[0, 0], [1, 0], [0, 1]])},
    carpet: {name: 'log 8 / log 3', c: carpet(3, 3, [[0, 0], [1, 0], [2, 0], [0, 1], [2, 1], [0, 2], [1, 2], [2, 2]])},
    dust: {name: 'log 4 / log 3', c: carpet(3, 3, [[0, 0], [2, 0], [0, 2], [2, 2]])}
  };
  const state = {set: 'gasket', k: 2, mesh: 4, x: .2, y: .2}; let mapGrid;
  const frame = () => { const R = 2 ** -state.k; return {R, x0: Math.max(0, Math.min(1 - R, state.x - R / 2)), y0: Math.max(0, Math.min(1 - R, state.y - R / 2))}; };
  function draw() {
    const {c, name} = sets[state.set], {R, x0, y0} = frame(), grid = rasterCarpet(c, x0, y0, R, RES), counts = boxCounts(grid, RES), size = RES / 2 ** state.mesh;
    paint(canvas, grid, RES, size);
    const mctx = paint(map, mapGrid, 256), side = Math.max(5, R * 256);
    mctx.strokeStyle = OCHRE; mctx.lineWidth = 2; mctx.strokeRect(x0 * 256 + 1, 256 - (y0 + R) * 256 + 1 - Math.max(0, side - R * 256), side - 2, side - 2);
    const points = counts.filter(n => n.size >= 8 && n.size <= 256 && n.count > 0).map(n => ({x: Math.log10(RES / n.size), y: Math.log10(n.count), used: n.size <= 128, colour: n.size === size ? OCHRE : BLUE}));
    const used = points.filter(p => p.used), here = counts.find(n => n.size === size);
    plot($('#scale-plot'), points, {fit: used.length >= 3 ? fitLine(used) : null, xlabel: 'log R/r', ylabel: 'log N'});
    $('#scale-window-value').textContent = state.k ? `1/${2 ** state.k} of the set` : 'the whole set'; $('#scale-mesh-value').textContent = `R/${2 ** state.mesh}`;
    $('#scale-n').textContent = fmt(here.count); $('#scale-fit').textContent = windowExponent(counts).toFixed(2);
    $('#scale-exact').textContent = carpetDimensions(c).assouad.toFixed(3); $('#scale-name').textContent = name;
    pressed($$('[data-set]'), b => b.dataset.set === state.set);
  }
  // The window is centred on a point of the set: the point of the map nearest to where the reader asks.
  const snap = (x, y) => {
    let best = Infinity, at = [x, y];
    for (let row = 0; row < 256; row++) for (let col = 0; col < 256; col++) if (mapGrid[row * 256 + col]) { const px = (col + .5) / 256, py = 1 - (row + .5) / 256, d = (px - x) ** 2 + (py - y) ** 2; if (d < best) { best = d; at = [px, py]; } }
    [state.x, state.y] = at;
  };
  const load = () => { mapGrid = rasterCarpet(sets[state.set].c, 0, 0, 1, 256); snap(state.x, state.y); draw(); };
  const place = e => { const r = map.getBoundingClientRect(); snap((e.clientX - r.left) / r.width, 1 - (e.clientY - r.top) / r.height); draw(); };
  let held = false;
  map.addEventListener('pointerdown', e => { held = true; map.setPointerCapture(e.pointerId); place(e); });
  map.addEventListener('pointermove', e => { if (held) place(e); });
  for (const type of ['pointerup', 'pointercancel']) map.addEventListener(type, () => { held = false; });
  map.addEventListener('keydown', e => {
    const step = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]}[e.key]; if (!step) return;
    e.preventDefault(); const {R} = frame(); snap(state.x + step[0] * R / 3, state.y + step[1] * R / 3); draw();
  });
  $$('[data-set]').forEach(b => b.addEventListener('click', () => { state.set = b.dataset.set; load(); }));
  $('#scale-window').addEventListener('input', e => { state.k = Number(e.target.value); draw(); });
  $('#scale-mesh').addEventListener('input', e => { state.mesh = Number(e.target.value); draw(); });
  load();
});

// ---------- 2. The sequence 1/n^p ----------
exhibit('#fig-sequence', () => {
  const canvas = $('#seq-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, ROWS = 6, state = {p: 1, row: 3};
  const labels = ['[0, 1]', '[0, ¼]', '[0, 1/16]', '[0, 1/64]', '[0, 1/256]', '[0, 1/1024]'];
  function draw() {
    const {p} = state, left = 122, width = W - left - 14, bar = 30, pitch = (H - 28 - bar) / (ROWS - 1), top = 14;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = '17px GeistMono, monospace'; ctx.textBaseline = 'middle';
    for (let j = 0; j < ROWS; j++) {
      const R = 4 ** -j, y = top + j * pitch;
      if (j < ROWS - 1) {   // the left quarter of this row becomes the whole of the next
        ctx.fillStyle = 'rgba(49,94,180,.06)'; ctx.strokeStyle = LINE; ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(left, y + bar); ctx.lineTo(left + width / 4, y + bar); ctx.lineTo(left + width, y + pitch); ctx.lineTo(left, y + pitch); ctx.closePath(); ctx.fill(); ctx.stroke();
      }
      ctx.fillStyle = BLUE;
      // each point is a tick, until neighbours are closer than a pixel: from there down to 0 the row is solid
      for (let n = sequenceIndex(p, R), drawn = 0; ; n++, drawn++) {
        const x = n ** -p / R * width, next = (n + 1) ** -p / R * width;
        if (x - next < 1.1 || drawn > 6000) { ctx.fillRect(left, y, x, bar); break; }
        ctx.fillRect(left + x - .75, y, 1.5, bar);
      }
      ctx.strokeStyle = j === state.row ? OCHRE : LINE; ctx.lineWidth = j === state.row ? 2 : 1; ctx.strokeRect(left - .5, y - .5, width + 1, bar + 1);
      ctx.fillStyle = j === state.row ? OCHRE : MUTED; ctx.fillText(labels[j], 8, y + bar / 2);
    }
    // the chosen window, covered by intervals as long as its largest gap
    const R = 4 ** -state.row, gap = sequenceGap(p, R), N = sequenceCover(p, 0, R, gap);
    $('#seq-p-value').textContent = `p = ${p}`; $('#seq-row-value').textContent = labels[state.row];
    $('#seq-gap').textContent = `${(100 * gap / R).toFixed(gap / R < .01 ? 2 : 1)}% of the window`;
    $('#seq-n').textContent = fmt(N); $('#seq-full').textContent = fmt(Math.ceil(R / gap));
    // whole set at finer and finer meshes; windows [0, R] that shrink, with r their largest gap
    const whole = [], local = [];
    for (let k = 4; k <= 16; k++) { const r = 2 ** -k; whole.push({x: Math.log10(1 / r), y: Math.log10(sequenceCover(p, 0, 1, r)), small: true}); }
    for (let j = 2; j <= 14; j++) { const Rj = 2 ** (-j * p), r = sequenceGap(p, Rj); local.push({x: Math.log10(Rj / r), y: Math.log10(sequenceCover(p, 0, Rj, r)), colour: OCHRE, small: true}); }
    plot($('#seq-plot'), [...whole, ...local], {curves: [{points: whole.map(q => [q.x, q.y])}, {points: local.map(q => [q.x, q.y]), colour: OCHRE}], xlabel: 'log R/r', ylabel: 'log N'});
    $('#seq-box').textContent = `${fitLine(whole.slice(-8)).slope.toFixed(3)} · exact ${(1 / (1 + p)).toFixed(3)}`;
    $('#seq-local').textContent = `${fitLine(local.slice(-8)).slope.toFixed(3)} · exact 1`;
  }
  $('#seq-p').addEventListener('input', e => { state.p = Number(e.target.value); draw(); });
  $('#seq-row').addEventListener('input', e => { state.row = Number(e.target.value); draw(); });
  draw();
});

// ---------- 3. Tangents of McMullen's carpet ----------
exhibit('#fig-tangent', () => {
  const RES = 512, canvas = $('#tangent-canvas'), limit = $('#tangent-limit'), d = carpetDimensions(MCMULLEN), state = {place: 'thick', z: 0};
  const across = rasterCantor(2, MCMULLEN.used, 243);
  const tangent = {thick: rasterProduct(across, rasterCantor(3, MCMULLEN.rows[0], 243)), thin: rasterProduct(across, rasterCantor(3, MCMULLEN.rows[1], 243))};
  function draw() {
    const s = 3 ** -state.z, thick = state.place === 'thick', grid = thick ? rasterCarpet(MCMULLEN, 0, 0, s, RES) : rasterCarpet(MCMULLEN, 1 - s, .5 - s / 2, s, RES);
    paint(canvas, grid, RES); paint(limit, thicken(tangent[state.place], 243), 243);
    $('#tangent-zoom-value').textContent = `× ${fmt(Math.round(3 ** state.z))} · the window is ${s >= .01 ? s.toFixed(3) : s.toExponential(1)} wide`;
    $('#tangent-where').textContent = thick ? 'the corner (0, 0)' : 'the point (1, ½)';
    $('#tangent-fit').textContent = windowExponent(boxCounts(grid, RES)).toFixed(2);
    $('#tangent-dim').textContent = (thick ? d.assouad : d.lower).toFixed(3); $('#tangent-box').textContent = d.box.toFixed(3);
    pressed($$('[data-place]'), b => b.dataset.place === state.place);
  }
  $$('[data-place]').forEach(b => b.addEventListener('click', () => { state.place = b.dataset.place; draw(); }));
  $('#tangent-zoom').addEventListener('input', e => { state.z = Number(e.target.value); draw(); });
  draw();
});

// ---------- 4. Build a carpet ----------
exhibit('#fig-carpets', () => {
  const defaults = {'2x3': [[0, 0], [0, 2], [1, 1]], '2x4': [[0, 0], [0, 1], [0, 3], [1, 2]], '3x4': [[0, 0], [0, 1], [0, 3], [1, 2], [2, 0], [2, 3]], '3x5': [[0, 0], [0, 2], [0, 4], [1, 1], [1, 3], [2, 2]]};
  const kept = Object.fromEntries(Object.entries(defaults).map(([grid, cells]) => [grid, new Set(cells.map(c => c.join()))]));
  const state = {grid: '2x3'}, editor = $('#carpet-editor'), RES = 256;
  function draw() {
    const [m, n] = state.grid.split('x').map(Number), on = kept[state.grid], c = carpet(m, n, [...on].map(k => k.split(',').map(Number))), d = carpetDimensions(c);
    ownCarpet = c; document.dispatchEvent(new CustomEvent('carpetchange'));
    editor.style.gridTemplateColumns = `repeat(${m}, auto)`;
    editor.innerHTML = Array.from({length: n}, (_, row) => Array.from({length: m}, (_, i) => { const j = n - 1 - row; return `<button data-cell="${i},${j}" aria-pressed="${on.has(`${i},${j}`)}" aria-label="Column ${i + 1}, row ${j + 1}"></button>`; }).join('')).join('');
    $('#carpet-count').textContent = `${c.N} of ${m * n} cells · columns hold ${c.counts.join(', ')}`;
    const rows = [['Assouad', d.assouad], ['Box', d.box], ['Hausdorff', d.hausdorff], ['Lower', d.lower]];
    $('#carpet-table tbody').innerHTML = rows.map(([name, v]) => `<tr><th scope="row">${name}</th><td class="bar-cell"><i class="bar" style="width:${(50 * v).toFixed(1)}%"></i></td><td data-dim="${name.toLowerCase()}">${v.toFixed(4)}</td></tr>`).join('');
    const across = rasterCantor(m, c.used, RES), densest = c.counts.indexOf(c.max), sparsest = c.counts.indexOf(c.min);
    paint($('#carpet-whole'), rasterCarpet(c, 0, 0, 1, RES), RES);
    paint($('#carpet-thick'), thicken(rasterProduct(across, rasterCantor(n, c.rows[densest], RES)), RES), RES);
    paint($('#carpet-thin'), thicken(rasterProduct(across, rasterCantor(n, c.rows[sparsest], RES)), RES), RES);
    $('#carpet-thick-caption').textContent = `Thickest tangent · dimension ${d.assouad.toFixed(3)}`; $('#carpet-thin-caption').textContent = `Thinnest tangent · dimension ${d.lower.toFixed(3)}`;
    pressed($$('[data-grid]'), b => b.dataset.grid === state.grid);
  }
  editor.addEventListener('click', e => {
    const cell = e.target.closest('[data-cell]'); if (!cell) return;
    const on = kept[state.grid], key = cell.dataset.cell;
    if (on.has(key)) { if (on.size > 1) on.delete(key); } else on.add(key);
    draw(); editor.querySelector(`[data-cell="${key}"]`).focus();
  });
  $$('[data-grid]').forEach(b => b.addEventListener('click', () => { state.grid = b.dataset.grid; draw(); }));
  $('#carpet-reset').addEventListener('click', () => { kept[state.grid] = new Set(defaults[state.grid].map(c => c.join())); draw(); });
  draw();
});

// ---------- 5. The Assouad spectrum ----------
exhibit('#fig-spectrum', () => {
  const state = {set: 'sequence', p: 1, theta: .4}, measured = new Map(), narrow = window.matchMedia('(max-width: 900px)');
  function draw() {
    // on a narrow screen the plot is less wide, so that its labels stay readable
    $('#spectrum-plot').setAttribute('viewBox', narrow.matches ? '0 0 360 250' : '0 0 560 280');
    const sequence = state.set === 'sequence', c = state.set === 'own' ? ownCarpet : MCMULLEN, d = sequence ? {box: 1 / (1 + state.p), assouad: 1, transition: sequenceTransition(state.p)} : carpetDimensions(c);
    const f = theta => sequence ? sequenceSpectrum(state.p, theta) : carpetSpectrum(c, theta), flat = d.assouad - d.box < 1e-9, top = Math.max(d.assouad * 1.18, .3);
    const thetas = Array.from({length: 197}, (_, k) => .01 + k * .005), points = [];
    if (sequence) {
      if (!measured.has(state.p)) measured.set(state.p, [.1, .2, .3, .4, .5, .6, .7, .8].map(theta => ({x: theta, y: measuredSequenceSpectrum(state.p, theta), used: false})));
      points.push(...measured.get(state.p));
    }
    points.push({x: state.theta, y: f(state.theta), colour: OCHRE});
    plot($('#spectrum-plot'), points, {
      xrange: [0, 1], yrange: [0, top], xlabel: 'θ', ylabel: 'dimension',
      curves: [{points: [[0, d.box], [1, d.box]], colour: LINE, width: 1}, {points: [[0, d.assouad], [1, d.assouad]], colour: LINE, width: 1},
        {points: thetas.map(t => [t, d.box / (1 - t)]), colour: MUTED, dash: true, width: 1.2}, {points: thetas.map(t => [t, f(t)]), width: 2.4}],
      xticks: [0, .2, .4, .6, .8, 1].map(at => ({at, label: at})), yticks: flat ? [{at: d.box, label: d.box.toFixed(2)}] : [{at: d.box, label: d.box.toFixed(2)}, {at: d.assouad, label: d.assouad.toFixed(2)}]
    });
    $('#spectrum-name').textContent = sequence ? `p = ${state.p}` : `${c.m} × ${c.n} grid, columns hold ${c.counts.join(', ')}`;
    $('#spectrum-theta-value').textContent = state.theta.toFixed(2); $('#spectrum-p-value').textContent = `p = ${state.p}`; $('#spectrum-p-row').hidden = !sequence;
    $('#spectrum-value').textContent = f(state.theta).toFixed(3); $('#spectrum-ends').textContent = `${d.box.toFixed(3)} · ${d.assouad.toFixed(3)}`;
    $('#spectrum-corner').textContent = flat ? 'none: the graph is level' : sequence ? `θ = p / (1 + p) = ${d.transition.toFixed(3)}` : `θ = log ${c.m} / log ${c.n} = ${d.transition.toFixed(3)}`;
    $('#spectrum-scales').textContent = `window = ${fmt(Math.round(10 ** (6 * (1 - state.theta))))} meshes`;
    pressed($$('[data-spectrum]'), b => b.dataset.spectrum === state.set);
  }
  $$('[data-spectrum]').forEach(b => b.addEventListener('click', () => { state.set = b.dataset.spectrum; draw(); }));
  $('#spectrum-theta').addEventListener('input', e => { state.theta = Number(e.target.value); draw(); });
  $('#spectrum-p').addEventListener('input', e => { state.p = Number(e.target.value); draw(); });
  document.addEventListener('carpetchange', () => { if (state.set === 'own') draw(); });
  narrow.addEventListener('change', draw);
  draw();
});

// ---------- 6. Overlaps ----------
exhibit('#fig-overlaps', () => {
  const canvas = $('#overlap-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, GAMMA = 1 / 4, MAX = 60;
  const systems = {free: {ratios: [1 / 3, 1 / 4], names: ['3', '4']}, tied: {ratios: [1 / 4, 1 / 8], names: ['4', '8']}}, state = {kind: 'free', j: 0};
  const shares = Object.fromEntries(Object.entries(systems).map(([kind, s]) => [kind, Array.from({length: MAX + 1}, (_, j) => overlapShare(...s.ratios, GAMMA, j * Math.LN10))]));
  const marks = (row, x, y, width, height) => { const step = width / row.length; ctx.fillStyle = BLUE; for (let k = 0; k < row.length; k++) if (row[k]) ctx.fillRect(x + k * step, y, Math.max(1, step + .3), height); };
  function draw() {
    const [alpha, beta] = systems[state.kind].ratios, left = 20, width = W - 40;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.fillStyle = 'rgba(49,94,180,.06)'; ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    const edge = left + Math.max(2, width * 10 ** -state.j);
    ctx.beginPath(); ctx.moveTo(left, 76); ctx.lineTo(edge, 76); ctx.lineTo(left + width, 150); ctx.lineTo(left, 150); ctx.closePath(); ctx.fill(); ctx.stroke();
    marks(rasterOverlap(alpha, beta, GAMMA, 0, 600), left, 34, width, 42);
    marks(rasterOverlap(alpha, beta, GAMMA, state.j * Math.LN10, 512), left, 150, width, 104);
    ctx.strokeStyle = LINE; ctx.strokeRect(left - .5, 33.5, width + 1, 43); ctx.strokeRect(left - .5, 149.5, width + 1, 105);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(left + width / 2, 262); ctx.lineTo(left + width / 2, 268); ctx.lineTo(left + width, 268); ctx.lineTo(left + width, 262); ctx.stroke();
    ctx.font = '17px Geist, sans-serif'; ctx.textBaseline = 'alphabetic'; ctx.fillStyle = MUTED;
    ctx.fillText('The set in [0, 1]', left, 24); ctx.fillText(`The window [0, t], enlarged · t = 10${superscript(-state.j)}`, left, 140);
    ctx.fillStyle = OCHRE; ctx.textAlign = 'right'; ctx.fillText('outer half: the share is counted here', left + width, 290); ctx.textAlign = 'left';
    $('#overlap-zoom-value').textContent = `× 10${superscript(state.j)}`;
    $('#overlap-share').textContent = `${Math.round(100 * shares[state.kind][state.j])}%`;
    $('#overlap-moran').textContent = similarityDimension([alpha, beta, GAMMA]).toFixed(3);
    const curve = kind => shares[kind].map((s, j) => [j, s]);
    plot($('#overlap-plot'), [{x: state.j, y: shares[state.kind][state.j], colour: OCHRE}], {
      xrange: [0, MAX], yrange: [0, 1.05], xlabel: 'magnification', ylabel: 'share',
      curves: [{points: curve('tied'), colour: '#8d969f'}, {points: curve('free')}],
      xticks: [0, 20, 40, 60].map(at => ({at, label: `10${superscript(at)}`})), yticks: [{at: .5, label: '50%'}, {at: 1, label: '100%'}]
    });
    const [u, v] = systems[state.kind].names, records = nearCoincidences(alpha, beta, 6000);
    const power = (a, b) => `<i>S</i><sub>1</sub><sup>${a}</sup> and <i>S</i><sub>2</sub><sup>${b}</sup>`;
    $('#overlap-table tbody').innerHTML = (records.exact ? [`<tr><th scope="row">${power(records.exact.a, records.exact.b)}</th><td>1 exactly</td></tr>`, '<tr><th scope="row">every other pair</th><td>2 or more</td></tr>']
      : records.slice(2, 8).map(r => `<tr><th scope="row">${power(r.a, r.b)}</th><td title="${v}^${r.b} / ${u}^${r.a}">${r.ratio.toFixed(r.ratio > .99 && r.ratio < 1.01 ? 5 : 4)}</td></tr>`)).join('');
    pressed($$('[data-ratios]'), b => b.dataset.ratios === state.kind);
  }
  $$('[data-ratios]').forEach(b => b.addEventListener('click', () => { state.kind = b.dataset.ratios; draw(); }));
  $('#overlap-zoom').addEventListener('input', e => { state.j = Number(e.target.value); draw(); });
  draw();
});

// ---------- 7. The snowflake ----------
exhibit('#fig-snowflake', () => {
  const canvas = $('#koch-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, STEPS = 4096, left = 20, width = W - 40, base = 208, rail = 262;
  const curve = Array.from({length: STEPS + 1}, (_, k) => kochPoint(k / STEPS)), state = {s: 900, t: 2500};
  const screen = ([x, y]) => [left + x * width, base - y * width];
  // many pairs of points, at separations from 1 down to 10^-5
  const random = seededRandom(3), cloud = [];
  while (cloud.length < 420) { const s = random(), gap = 10 ** (-5 * random()), t = s + (random() < .5 ? gap : -gap); if (t < 0 || t > 1) continue; const a = kochPoint(s), b = kochPoint(t); cloud.push({x: Math.log10(gap), y: Math.log10(Math.hypot(a[0] - b[0], a[1] - b[1])), small: true}); }
  function draw() {
    const lo = Math.min(state.s, state.t), hi = Math.max(state.s, state.t), a = curve[state.s], b = curve[state.t];
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, canvas.height); ctx.lineJoin = 'round';
    const trace = (from, to, colour, thick) => { ctx.strokeStyle = colour; ctx.lineWidth = thick; ctx.beginPath(); for (let k = from; k <= to; k++) { const [x, y] = screen(curve[k]); if (k === from) ctx.moveTo(x, y); else ctx.lineTo(x, y); } ctx.stroke(); };
    trace(0, STEPS, '#9aa9bd', 1); trace(lo, hi, BLUE, 2.2);
    // the interval below the curve, and the two positions on it
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(left, rail); ctx.lineTo(left + width, rail); ctx.stroke();
    ctx.strokeStyle = BLUE; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(left + lo / STEPS * width, rail); ctx.lineTo(left + hi / STEPS * width, rail); ctx.stroke();
    ctx.setLineDash([3, 4]); ctx.strokeStyle = '#b4b6b0'; ctx.lineWidth = 1;
    for (const k of [state.s, state.t]) { const [x, y] = screen(curve[k]); ctx.beginPath(); ctx.moveTo(left + k / STEPS * width, rail); ctx.lineTo(x, y); ctx.stroke(); }
    ctx.setLineDash([]); ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(...screen(a)); ctx.lineTo(...screen(b)); ctx.stroke();
    for (const [k, label] of [[state.s, 's'], [state.t, 't']]) {
      const [x, y] = screen(curve[k]); ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 5, 0, 2 * Math.PI); ctx.fill();
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(left + k / STEPS * width, rail, 5, 0, 2 * Math.PI); ctx.fill();
      ctx.font = 'italic 21px STIX, Georgia, serif'; ctx.textAlign = 'center'; ctx.fillText(label, left + k / STEPS * width, rail + 27);
    }
    ctx.textAlign = 'left'; ctx.font = '17px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.fillText('the interval [0, 1]', left, rail - 12);
    const flat = (hi - lo) / STEPS, snow = flat ** KOCH_EXPONENT, plane = Math.hypot(a[0] - b[0], a[1] - b[1]);
    $('#koch-s-value').textContent = (state.s / STEPS).toFixed(4); $('#koch-t-value').textContent = (state.t / STEPS).toFixed(4);
    $('#koch-flat').textContent = flat.toFixed(4); $('#koch-snow').textContent = snow.toFixed(4); $('#koch-plane').textContent = plane.toFixed(4);
    $('#koch-ratio').textContent = flat ? (plane / snow).toFixed(3) : 'the points coincide';
    const band = c => [[-5, -5 * KOCH_EXPONENT + Math.log10(c)], [0, Math.log10(c)]];
    plot($('#koch-plot'), flat ? [...cloud, {x: Math.log10(flat), y: Math.log10(plane), colour: OCHRE}] : cloud, {
      xrange: [-5, 0], yrange: [-4.4, .3], xlabel: 'log |s − t|', ylabel: 'log distance in the plane',
      curves: [{points: [[-4.4, -4.4], [0, 0]], colour: MUTED, dash: true, width: 1.2}, {points: band(.48), colour: '#9aa9bd', width: 1}, {points: band(1.02), colour: '#9aa9bd', width: 1}],
      xticks: [-4, -2, 0].map(at => ({at, label: at})), yticks: [-4, -2, 0].map(at => ({at, label: at}))
    });
  }
  const set = (key, value) => { state[key] = Math.max(0, Math.min(STEPS, Math.round(value))); $(`#koch-${key}`).value = state[key]; draw(); };
  $('#koch-s').addEventListener('input', e => set('s', e.target.value)); $('#koch-t').addEventListener('input', e => set('t', e.target.value));
  // a drag on the picture moves whichever of the two points is nearer
  let grabbed = null;
  const at = e => { const r = canvas.getBoundingClientRect(); return ((e.clientX - r.left) / r.width * W - left) / width * STEPS; };
  canvas.addEventListener('pointerdown', e => { const k = at(e); grabbed = Math.abs(k - state.s) <= Math.abs(k - state.t) ? 's' : 't'; canvas.setPointerCapture(e.pointerId); set(grabbed, k); });
  canvas.addEventListener('pointermove', e => { if (grabbed) set(grabbed, at(e)); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { grabbed = null; });
  draw();
});

// ---------- 8. The Heisenberg group ----------
exhibit('#fig-heisenberg', () => {
  const canvas = $('#heis-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, pad = $('#heis-pad'), pctx = pad.getContext('2d'), P = pad.width, UNIT = P / 4;
  const view = {yaw: .55, pitch: 1.05}, turn = (n, f) => Array.from({length: n + 1}, (_, k) => f(2 * Math.PI * k / n));
  const side = 1.4, along = (a, b) => Array.from({length: 40}, (_, k) => [a[0] + (b[0] - a[0]) * k / 40, a[1] + (b[1] - a[1]) * k / 40]);
  const presets = {
    circle: {name: 'one loop, radius 0.8', path: turn(240, t => [.8 * (Math.cos(t) - 1), .8 * Math.sin(t)])},
    turns: {name: 'three loops, radius 0.6', path: turn(720, t => [.6 * (Math.cos(3 * t) - 1), .6 * Math.sin(3 * t)])},
    eight: {name: 'two loops in opposite senses', path: turn(360, t => [1.3 * Math.sin(t), .8 * Math.sin(2 * t)])},
    square: {name: 'side 1.4', path: [...along([0, 0], [side, 0]), ...along([side, 0], [side, side]), ...along([side, side], [0, side]), ...along([0, side], [0, 0]), [0, 0]].map(([x, y]) => [x - side / 2, y - side / 2])}
  };
  const state = {preset: 'circle', path: presets.circle.path};
  function draw() {
    const {path} = state, heights = lift(path), span = Math.max(...heights) - Math.min(...heights), middle = (Math.max(...heights) + Math.min(...heights)) / 2;
    const cy = Math.cos(view.yaw), sy = Math.sin(view.yaw), cp = Math.cos(view.pitch), sp = Math.sin(view.pitch), S = W / (4.7 + Math.max(0, span - 2.2) * 1.15);
    const project = (x, y, z) => { const xr = x * cy - y * sy, yr = x * sy + y * cy; return [W / 2 + S * xr, H * .5 - S * ((z - middle) * sp - yr * cp)]; };
    const stroke = (points, colour, thick, dash = []) => { ctx.strokeStyle = colour; ctx.lineWidth = thick; ctx.setLineDash(dash); ctx.beginPath(); points.forEach(([x, y], k) => k ? ctx.lineTo(x, y) : ctx.moveTo(x, y)); ctx.stroke(); ctx.setLineDash([]); };
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.lineJoin = ctx.lineCap = 'round';
    for (let k = -4; k <= 4; k++) { stroke([project(k / 2, -2, 0), project(k / 2, 2, 0)], k ? '#e6e5dd' : LINE, 1); stroke([project(-2, k / 2, 0), project(2, k / 2, 0)], k ? '#e6e5dd' : LINE, 1); }
    stroke(path.map(([x, y]) => project(x, y, 0)), '#8d969f', 1.6);
    const every = Math.max(1, Math.round(path.length / 40));
    for (let k = 0; k < path.length; k += every) stroke([project(path[k][0], path[k][1], 0), project(path[k][0], path[k][1], heights[k])], 'rgba(49,94,180,.16)', 1);
    stroke(path.map(([x, y], k) => project(x, y, heights[k])), BLUE, 2.6);
    const end = path.at(-1), tall = heights.at(-1);
    stroke([project(end[0], end[1], 0), project(end[0], end[1], tall)], OCHRE, 1.6, [5, 4]);
    for (const [p, colour] of [[project(path[0][0], path[0][1], 0), INK], [project(end[0], end[1], tall), OCHRE]]) { ctx.fillStyle = colour; ctx.beginPath(); ctx.arc(p[0], p[1], 5.5, 0, 2 * Math.PI); ctx.fill(); }
    // the pad: the shadow of the path in the plane
    const px = ([x, y]) => [P / 2 + x * UNIT, P / 2 - y * UNIT];
    pctx.fillStyle = PAPER; pctx.fillRect(0, 0, P, P); pctx.lineWidth = 1;
    for (let k = -4; k <= 4; k++) { pctx.strokeStyle = k ? '#eceae3' : LINE; pctx.beginPath(); pctx.moveTo(P / 2 + k * UNIT / 2, 0); pctx.lineTo(P / 2 + k * UNIT / 2, P); pctx.moveTo(0, P / 2 + k * UNIT / 2); pctx.lineTo(P, P / 2 + k * UNIT / 2); pctx.stroke(); }
    pctx.strokeStyle = BLUE; pctx.lineWidth = 2; pctx.lineJoin = 'round'; pctx.beginPath(); path.forEach((p, k) => { const [x, y] = px(p); if (k) pctx.lineTo(x, y); else pctx.moveTo(x, y); }); pctx.stroke();
    for (const [p, colour] of [[path[0], INK], [end, OCHRE]]) { const [x, y] = px(p); pctx.fillStyle = colour; pctx.beginPath(); pctx.arc(x, y, 4.5, 0, 2 * Math.PI); pctx.fill(); }
    const length = pathLength(path), closed = length > .5 && Math.hypot(end[0] - path[0][0], end[1] - path[0][1]) < .15;
    $('#heis-length').textContent = length.toFixed(2); $('#heis-height').textContent = tall.toFixed(2).replace('-', '−');
    $('#heis-short').textContent = !closed ? 'close the loop to compare' : Math.abs(tall) < .01 ? '0: the areas cancel' : `2√(πh) = ${verticalDistance(tall).toFixed(2)}`;
    $('#heis-name').textContent = state.preset ? presets[state.preset].name : 'your path';
    pressed($$('[data-path]'), b => b.dataset.path === state.preset);
  }
  turnable(canvas, view, draw, [.25, 1.45]);
  $$('[data-path]').forEach(b => b.addEventListener('click', () => { state.preset = b.dataset.path; state.path = presets[state.preset].path; draw(); }));
  let drawing = false;
  const point = e => { const r = pad.getBoundingClientRect(); return [((e.clientX - r.left) / r.width - .5) * 4, (.5 - (e.clientY - r.top) / r.height) * 4]; };
  pad.addEventListener('pointerdown', e => { drawing = true; pad.setPointerCapture(e.pointerId); state.preset = null; state.path = [point(e)]; draw(); });
  pad.addEventListener('pointermove', e => { if (!drawing) return; const p = point(e), last = state.path.at(-1); if (Math.hypot(p[0] - last[0], p[1] - last[1]) > .03) { state.path.push(p); draw(); } });
  for (const type of ['pointerup', 'pointercancel']) pad.addEventListener(type, () => { drawing = false; });
  const balls = heisenbergBalls(24);
  $('#heis-table tbody').innerHTML = [6, 12, 24].map(n => `<tr><th scope="row">${n}</th><td>${fmt(balls[n])}</td><td>${(balls[n] / balls[n / 2]).toFixed(1)}</td></tr>`).join('');
  draw();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
document.documentElement.dataset.ready = 'true';
