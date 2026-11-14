import {$, $$, fmt, trackReading, PAPER, BLUE, OCHRE} from '../book.mjs';
import {exhibit, plot, fitLine, turnable, pressed, MUTED, LINE, playable} from '../exhibit.mjs';
import {sampleGraph, closeUp, columnRanges, fattestWindow, squaresInWindow, allTaller, holderExponent, graphBoxDimension, graphSpectrum, holderSpectrumBound, heightDensity, sliceGrid} from './engine.mjs';

const INK = '#20262a', WASH = 'rgba(49,94,180,.2)', BAND = 'rgba(161,76,35,.16)';
const GOLDEN = (1 + Math.sqrt(5)) / 2;
const power = (b, n) => n ? `1/${fmt(b ** n)}` : '1';

// ---------- 1. Rough graphs: windows, meshes and the fattest slice ----------
exhibit('#fig-slices', () => {
  // For each base: how finely the function is sampled, and how many levels stay between the finest
  // mesh and the samples. Every base gets about a quarter of a million samples.
  const DEPTH = {2: 18, 3: 11, 4: 9, 8: 6}, SPARE = {2: 5, 3: 3, 4: 3, 8: 2};
  const canvas = $('#slice-canvas'), ctx = canvas.getContext('2d'), map = $('#slice-map'), mctx = map.getContext('2d');
  const windowInput = $('#slice-window'), meshInput = $('#slice-mesh'), aInput = $('#slice-a');
  const state = {wave: 'cos', b: 2, a: .7, m: 3, k: 5};
  let values, ranges, table, largest;
  const top = () => DEPTH[state.b] - SPARE[state.b];

  // Every pair of levels at once: table[m][k] is the fattest window of level m under the mesh of
  // level m + k, and largest[k] is the largest count for that ratio over all levels of window.
  function compute() {
    values = closeUp(sampleGraph({wave: state.wave, a: state.a, b: state.b, depth: DEPTH[state.b]}));
    ranges = [null]; for (let n = 1; n <= top(); n++) ranges.push(columnRanges(values, state.b, n));
    table = []; largest = [0];
    for (let m = 0; m < top(); m++) {
      table.push([null]);
      for (let k = 1; m + k <= top(); k++) { const w = fattestWindow(ranges[m + k].lo, ranges[m + k].hi, state.b ** k); table[m].push(w); largest[k] = Math.max(largest[k] || 0, w.count); }
    }
    windowInput.max = top() - 1; state.m = Math.min(state.m, top() - 1); windowInput.value = state.m;
  }

  // The graph over the samples [from, to], one stroke for each pixel column, or a line where the
  // samples are fewer than the pixels.
  function trace(c, from, to, width, py) {
    const count = to - from; c.strokeStyle = BLUE; c.lineWidth = 1; c.beginPath();
    if (count <= 2 * width) for (let k = from; k <= to; k++) { const x = (k - from) / count * width, y = py(values[k]); if (k === from) c.moveTo(x, y); else c.lineTo(x, y); }
    else for (let x = 0; x < width; x++) {
      let lo = Infinity, hi = -Infinity;
      for (let k = from + Math.floor(x * count / width), end = from + Math.floor((x + 1) * count / width); k <= end; k++) { const v = values[k]; if (v < lo) lo = v; if (v > hi) hi = v; }
      c.moveTo(x + .5, py(hi) - .5); c.lineTo(x + .5, py(lo) + .5);
    }
    c.stroke();
  }

  function draw() {
    const {b, m} = state; meshInput.max = top() - m; state.k = Math.max(1, Math.min(state.k, top() - m)); meshInput.value = state.k;
    const k = state.k, n = m + k, cell = table[m][k], {lo, hi} = ranges[n], width = b ** k, first = cell.window * width, R = b ** -m, r = b ** -n;
    const W = canvas.width, H = canvas.height, pad = 14, per = (values.length - 1) / b ** m, from = cell.window * per;
    let min = Infinity, max = -Infinity; for (let j = first; j < first + width; j++) { if (lo[j] < min) min = lo[j]; if (hi[j] > max) max = hi[j]; }
    const py = v => H - pad - (v - min) / (max - min || 1) * (H - 2 * pad);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    // The square window: as wide as the picture and as tall as it is wide. Under the zoom it is a band.
    ctx.fillStyle = BAND; ctx.fillRect(0, py(cell.at + R / 2), W, Math.max(2, py(cell.at - R / 2) - py(cell.at + R / 2)));
    // The mesh columns that the line meets, each drawn as the box that holds its piece of the graph.
    ctx.fillStyle = WASH;
    for (let j = 0, cw = W / width; j < width; j++) if (lo[first + j] <= cell.at && cell.at <= hi[first + j]) ctx.fillRect(j * cw, py(hi[first + j]), Math.max(cw, .8), Math.max(1.5, py(lo[first + j]) - py(hi[first + j])));
    trace(ctx, from, from + per, W, py);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(0, py(cell.at)); ctx.lineTo(W, py(cell.at)); ctx.stroke();
    // The whole graph, with the window marked.
    const MW = map.width, MH = map.height, all = ranges[1], lowest = Math.min(...all.lo), highest = Math.max(...all.hi), my = v => MH - 6 - (v - lowest) / (highest - lowest) * (MH - 12);
    mctx.fillStyle = PAPER; mctx.fillRect(0, 0, MW, MH); trace(mctx, 0, values.length - 1, MW, my);
    const side = Math.max(6, R * MW), left = Math.max(1, Math.min(MW - side - 1, cell.window * R * MW)), upper = Math.max(1, Math.min(MH - side - 1, my(cell.at) - side / 2));
    mctx.strokeStyle = OCHRE; mctx.lineWidth = 2; mctx.strokeRect(left, upper, side, Math.min(side, MH - 2));

    const alpha = holderExponent(state.a, b), logb = v => Math.log(v) / Math.log(b), matched = allTaller(lo, hi, first, width, R);
    const squares = squaresInWindow(lo, hi, first, width, cell.at - R / 2, R, r);
    const points = [], used = [];
    for (let kk = 1; kk < largest.length; kk++) {
      if (m + kk <= top()) points.push({x: kk, y: logb(table[m][kk].count), colour: OCHRE, small: kk !== k});
      const p = {x: kk, y: logb(largest[kk]), used: kk >= (largest.length - 1) / 2}; points.push(p); if (p.used) used.push(p);
    }
    const fit = used.length >= 2 ? fitLine(used) : null, far = used.at(-1);
    plot($('#slice-plot'), points, {fit, guide: {slope: 1 - alpha, intercept: far.y - (1 - alpha) * far.x}, xlabel: 'levels between window and mesh', ylabel: `log of the count, base ${b}`, xticks: [1, largest.length - 1].map(at => ({at, label: String(at)}))});
    $('#slice-window-value').textContent = m ? `level ${m}: width R = ${power(b, m)}` : 'the whole graph: R = 1';
    $('#slice-mesh-value').textContent = `${k} level${k > 1 ? 's' : ''} finer: r = ${power(b, n)}`;
    $('#slice-a-value').textContent = `${state.a.toFixed(Math.abs(state.a * 100 - Math.round(state.a * 100)) > 1e-6 ? 4 : 2)} · a·b = ${(state.a * b).toFixed(2)}`;
    $('#slice-count').textContent = `${fmt(cell.count)} of ${fmt(width)}`; $('#slice-squares').textContent = fmt(squares);
    $('#slice-check').textContent = (squares / (width * cell.count)).toFixed(2);
    $('#slice-matched').textContent = matched ? 'yes' : 'no'; $('#slice-largest').textContent = fmt(largest[k]);
    $('#slice-growth').textContent = fit ? fit.slope.toFixed(3) : '–'; $('#slice-typical').textContent = (1 - alpha).toFixed(3);
    $('#slice-box').textContent = graphBoxDimension(state.a, b).toFixed(3); $('#slice-bound').textContent = (1 + logb(largest.at(-1)) / (largest.length - 1)).toFixed(3);
    pressed($$('[data-wave]'), el => el.dataset.wave === state.wave); pressed($$('[data-base]'), el => Number(el.dataset.base) === b);
    pressed([$('#slice-yu')], () => state.wave === 'tent' && b === 8 && Math.abs(state.a - GOLDEN / 8) < 1e-9);
  }
  // The graph is rough only when a·b > 1: the slider starts just above 1/b.
  const bounds = () => { aInput.min = (Math.ceil(100 / state.b) + 2) / 100; aInput.max = .95; state.a = Math.max(Number(aInput.min), Math.min(.95, state.a)); aInput.value = state.a; };
  const refresh = () => { compute(); draw(); };
  $$('[data-wave]').forEach(el => el.addEventListener('click', () => { state.wave = el.dataset.wave; refresh(); }));
  $$('[data-base]').forEach(el => el.addEventListener('click', () => { state.b = Number(el.dataset.base); bounds(); refresh(); }));
  $('#slice-yu').addEventListener('click', () => { Object.assign(state, {wave: 'tent', b: 8, m: 0, k: 4}); bounds(); state.a = GOLDEN / 8; aInput.value = state.a; refresh(); });
  aInput.addEventListener('input', () => { state.a = Number(aInput.value); refresh(); });
  windowInput.addEventListener('input', () => { state.m = Math.round(Number(windowInput.value)); draw(); });
  meshInput.addEventListener('input', () => { state.k = Math.round(Number(meshInput.value)); draw(); });
  bounds(); refresh();
});

// ---------- 2. The set of tilts ----------
// A zoomed column of the Takagi function with an even base is the graph of T(u) + t·u. The tilts t
// that occur are the sums ±γ ± γ² ± … with γ = 1/(a·b): the set of a Bernoulli convolution.
exhibit('#fig-tilts', () => {
  const canvas = $('#tilt-canvas'), ctx = canvas.getContext('2d'), input = $('#tilt-product'), LEVELS = 12;
  function draw() {
    const ab = Number(input.value), gamma = 1 / ab, reach = gamma / (1 - gamma), W = canvas.width, H = canvas.height, left = 34, right = 14, rowH = (H - 30) / LEVELS;
    const px = t => left + (t + reach) / (2 * reach) * (W - left - right);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = '11px Geist, sans-serif'; ctx.textBaseline = 'middle';
    // Row m holds the tilts after m steps, each with the interval of the tilts that can still follow it.
    let sums = [0];
    for (let m = 1; m <= LEVELS; m++) {
      const next = []; for (const s of sums) next.push(s + gamma ** m, s - gamma ** m);
      sums = next; const tail = gamma ** (m + 1) / (1 - gamma), y = 10 + (m - 1) * rowH;
      ctx.fillStyle = MUTED; ctx.textAlign = 'right'; ctx.fillText(String(m), left - 12, y + rowH / 2 - 1);
      // What the later terms can still reach, as one wash; then the sums themselves as ticks.
      sums.sort((p, q) => p - q); ctx.fillStyle = 'rgba(49,94,180,.24)';
      for (let i = 0; i < sums.length;) {
        let j = i; while (j + 1 < sums.length && sums[j + 1] - tail <= sums[j] + tail) j++;
        const x0 = px(sums[i] - tail), x1 = px(sums[j] + tail); ctx.fillRect(x0, y + 2, Math.max(.6, x1 - x0), rowH - 5); i = j + 1;
      }
      ctx.fillStyle = BLUE;
      for (const s of sums) ctx.fillRect(px(s) - .5, y + 2, 1, rowH - 5);
    }
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(px(0), 4); ctx.lineTo(px(0), H - 22); ctx.stroke();
    ctx.fillStyle = MUTED; ctx.textAlign = 'center'; ctx.fillText('tilt 0', px(0), H - 10);
    ctx.textAlign = 'left'; ctx.fillText(`−${reach.toFixed(2)}`, left, H - 10); ctx.textAlign = 'right'; ctx.fillText(reach.toFixed(2), W - right, H - 10);
    $('#tilt-product-value').textContent = ab.toFixed(2); $('#tilt-ratio').textContent = gamma.toFixed(3); $('#tilt-reach').textContent = `±${reach.toFixed(3)}`;
    $('#tilt-kind').textContent = ab <= 2 ? 'a whole interval' : 'a Cantor set'; $('#tilt-dim').textContent = ab <= 2 ? '1' : (Math.log(2) / Math.log(ab)).toFixed(3);
    pressed($$('[data-product]'), el => Math.abs(Number(el.dataset.product) - ab) < 5e-4);
  }
  input.addEventListener('input', draw);
  $$('[data-product]').forEach(el => el.addEventListener('click', () => { input.value = el.dataset.product; input.dispatchEvent(new Event('playstop')); draw(); }));
  draw();
});

// ---------- 3. The spectrum: one corner, at θ = α ----------
exhibit('#fig-spectrum', () => {
  const canvas = $('#spec-canvas'), ctx = canvas.getContext('2d'), aInput = $('#spec-a'), levelInput = $('#spec-level'), thetaInput = $('#spec-theta');
  const state = {b: 2, a: .7, level: .5, theta: .3};
  const KNOWN = {takagi: {b: 2, a: .7, A: 1.503}, yu: {b: 8, a: GOLDEN / 8, A: 4 / 3}};
  function draw() {
    const alpha = holderExponent(state.a, state.b), D = 2 - alpha, A = D + state.level * (2 - D), W = canvas.width, H = canvas.height, L = 46, R = 22, T = 20, B = 58;
    const floor = Math.max(1, D - .12), px = t => L + t * (W - L - R), py = v => H - B - (v - floor) / (2 - floor) * (H - T - B), thetas = Array.from({length: 199}, (_, i) => (i + 1) / 200);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = '17px Geist, sans-serif'; ctx.textBaseline = 'middle';
    // Every spectrum that the theorem allows for this α: between the level line at D and the curve for A = 2.
    ctx.fillStyle = 'rgba(49,94,180,.1)'; ctx.beginPath(); ctx.moveTo(px(0), py(D));
    for (const t of thetas) ctx.lineTo(px(t), py(holderSpectrumBound(t, alpha)));
    ctx.lineTo(px(1), py(2)); ctx.lineTo(px(1), py(D)); ctx.closePath(); ctx.fill();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(L, T); ctx.lineTo(L, H - B); ctx.lineTo(W - R, H - B); ctx.stroke();
    ctx.fillStyle = MUTED; ctx.textAlign = 'right';
    for (const [v, label] of A - D > .04 && 2 - A > .04 ? [[D, 'D'], [A, 'A'], [2, '2']] : [[D, 'D'], [2, '2']]) { ctx.fillText(label, L - 10, py(v)); ctx.beginPath(); ctx.moveTo(L - 4, py(v)); ctx.lineTo(L, py(v)); ctx.stroke(); }
    ctx.textAlign = 'center';
    for (const [t, label] of [[0, '0'], [alpha, 'θ = α'], [1, '1']]) ctx.fillText(label, px(t), H - B + 18);
    ctx.fillText('window = mesh to the power θ', px(.5), H - 14);
    const curve = (value, colour, width, dash = []) => { ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath(); ctx.moveTo(px(0), py(value(0))); for (const t of thetas) ctx.lineTo(px(t), py(value(t))); ctx.lineTo(px(1), py(value(.999))); ctx.stroke(); ctx.setLineDash([]); };
    ctx.strokeStyle = LINE; ctx.setLineDash([2, 4]); ctx.beginPath(); ctx.moveTo(px(alpha), T); ctx.lineTo(px(alpha), H - B); ctx.stroke(); ctx.setLineDash([]);
    curve(() => D, MUTED, 1); curve(t => holderSpectrumBound(t, alpha), MUTED, 1.2, [5, 4]); curve(t => graphSpectrum(t, alpha, A), BLUE, 2.4);
    const here = graphSpectrum(state.theta, alpha, A);
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(px(state.theta), py(here), 6.5, 0, 2 * Math.PI); ctx.fill();
    $('#spec-a-value').textContent = `${state.a.toFixed(Math.abs(state.a * 100 - Math.round(state.a * 100)) > 1e-6 ? 4 : 2)}, b = ${state.b}`;
    $('#spec-level-value').textContent = A.toFixed(3); $('#spec-theta-value').textContent = state.theta.toFixed(2);
    $('#spec-alpha').textContent = alpha.toFixed(3); $('#spec-box').textContent = D.toFixed(3); $('#spec-assouad').textContent = A.toFixed(3);
    $('#spec-value').textContent = here.toFixed(3); $('#spec-upper').textContent = holderSpectrumBound(state.theta, alpha).toFixed(3);
    $('#spec-side').textContent = state.theta < alpha ? 'below the corner' : 'above the corner';
    pressed($$('[data-sbase]'), el => Number(el.dataset.sbase) === state.b);
    pressed($$('[data-known]'), el => { const k = KNOWN[el.dataset.known]; return k.b === state.b && Math.abs(k.a - state.a) < 1e-9 && Math.abs(k.A - A) < 5e-4; });
  }
  const bounds = () => { aInput.min = (Math.ceil(100 / state.b) + 2) / 100; state.a = Math.max(Number(aInput.min), Math.min(.95, state.a)); aInput.value = state.a; };
  $$('[data-sbase]').forEach(el => el.addEventListener('click', () => { state.b = Number(el.dataset.sbase); bounds(); draw(); }));
  $$('[data-known]').forEach(el => el.addEventListener('click', () => {
    const k = KNOWN[el.dataset.known]; state.b = k.b; bounds(); state.a = k.a; aInput.value = k.a;
    const D = 2 - holderExponent(k.a, k.b); state.level = (k.A - D) / (2 - D); levelInput.value = state.level; levelInput.dispatchEvent(new Event('playstop')); draw();
  }));
  aInput.addEventListener('input', () => { state.a = Number(aInput.value); draw(); });
  levelInput.addEventListener('input', () => { state.level = Number(levelInput.value); draw(); });
  thetaInput.addEventListener('input', () => { state.theta = Number(thetaInput.value); draw(); });
  bounds(); draw();
});

// ---------- 4. Where the graph spends its time: the density of the heights ----------
exhibit('#fig-density', () => {
  const canvas = $('#dens-canvas'), ctx = canvas.getContext('2d'), aInput = $('#dens-a'), tiltInput = $('#dens-tilt'), binsInput = $('#dens-bins'), DEPTH = 18, FINEST = 11;
  const state = {wave: 'tent', a: .7, tilt: 0, bins: 8};
  let samples, table;
  // The tilts of the zoomed columns of the Takagi function reach ±1/(2a − 1). The slider keeps to ±3.
  const reach = () => Math.min(3, 1 / (2 * state.a - 1));
  const sample = () => { samples = sampleGraph({wave: state.wave, a: state.a, b: 2, depth: DEPTH}); };
  function compute() {
    const values = closeUp(samples, {tilt: state.tilt}); table = [];
    for (let j = 5; j <= FINEST; j++) table[j] = heightDensity(values, 2 ** j);
  }
  function draw() {
    const {density, sup, l2} = table[state.bins], bins = density.length, W = canvas.width, H = canvas.height, L = 40, R = 14, T = 16, B = 40, top = Math.max(4, Math.ceil(table[FINEST].sup));
    const px = i => L + i / bins * (W - L - R), py = d => H - B - Math.min(d, top) / top * (H - T - B);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = '17px Geist, sans-serif'; ctx.textBaseline = 'middle';
    ctx.fillStyle = BLUE; for (let i = 0; i < bins; i++) ctx.fillRect(px(i), py(density[i]), Math.max(.6, px(i + 1) - px(i) - (bins <= 128 ? 1 : 0)), H - B - py(density[i]));
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(L, T); ctx.lineTo(L, H - B); ctx.lineTo(W - R, H - B); ctx.stroke();
    ctx.strokeStyle = OCHRE; ctx.setLineDash([5, 4]); ctx.beginPath(); ctx.moveTo(L, py(1)); ctx.lineTo(W - R, py(1)); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = MUTED; ctx.textAlign = 'right'; for (const d of [0, 1, top]) ctx.fillText(String(d), L - 8, py(d));
    ctx.textAlign = 'left'; ctx.fillText('lowest value', L, H - 16); ctx.textAlign = 'right'; ctx.fillText('highest value', W - R, H - 16);
    const points = [];
    for (let j = 5; j <= FINEST; j++) points.push({x: j, y: table[j].l2, colour: OCHRE, small: j !== state.bins}, {x: j, y: table[j].sup, colour: j === state.bins ? OCHRE : BLUE});
    plot($('#dens-plot'), points, {xlabel: 'bins: 2 to this power', ylabel: 'largest (blue), root mean square (ochre)', yrange: [0, top], xticks: [5, FINEST].map(at => ({at, label: String(at)})), yticks: [1, top].map(at => ({at, label: String(at)}))});
    $('#dens-a-value').textContent = state.a.toFixed(2); $('#dens-tilt-value').textContent = state.tilt ? state.tilt.toFixed(2).replace('-', '−') : 'none';
    $('#dens-bins-value').textContent = fmt(bins); $('#dens-sup').textContent = sup.toFixed(2); $('#dens-l2').textContent = l2.toFixed(3);
    $('#dens-share').textContent = `${(100 * sup / bins).toFixed(2)} %`;
    $('#dens-drift').textContent = (table[FINEST].sup - table[FINEST - 2].sup).toFixed(2).replace('-', '−');
    $('#dens-reach').textContent = state.wave === 'tent' ? `±${(1 / (2 * state.a - 1)).toFixed(2)}` : 'not only tilts';
    pressed($$('[data-dwave]'), el => el.dataset.dwave === state.wave);
  }
  const limits = () => { const r = reach(); tiltInput.min = -r; tiltInput.max = r; state.tilt = Math.max(-r, Math.min(r, state.tilt)); tiltInput.value = state.tilt; };
  $$('[data-dwave]').forEach(el => el.addEventListener('click', () => { state.wave = el.dataset.dwave; sample(); compute(); draw(); }));
  aInput.addEventListener('input', () => { state.a = Number(aInput.value); limits(); sample(); compute(); draw(); });
  tiltInput.addEventListener('input', () => { state.tilt = Number(tiltInput.value); compute(); draw(); });
  binsInput.addEventListener('input', () => { state.bins = Math.round(Number(binsInput.value)); draw(); });
  limits(); sample(); compute(); draw();
});

// ---------- 5. A count on a grid: a bound for every level at once ----------
exhibit('#fig-grid', () => {
  const canvas = $('#grid-canvas'), ctx = canvas.getContext('2d'), aInput = $('#grid-a'), levelInput = $('#grid-level'), picture = document.createElement('canvas');
  const SIZES = {coarse: [100, 200], fine: [200, 400]};
  const state = {a: .7, size: 'coarse', level: Number(levelInput.value)};
  let grid, history;
  function build() {
    const [tiltCells, heightCells] = SIZES[state.size];
    grid = sliceGrid({a: state.a, tiltCells, heightCells}); history = [{ratio: 2, rate: 2, count: 1}];
    picture.width = tiltCells; picture.height = heightCells;
  }
  // The table after `level` steps. Going back means starting again: the step cannot be undone.
  function advance() {
    if (state.level < grid.steps) build();
    while (grid.steps < state.level) { grid.step(); history.push({ratio: grid.ratio, rate: grid.rate, count: grid.count}); }
  }
  function draw() {
    const {tiltCells: kt, heightCells: kz, jlo, jhi, offset, table} = grid, W = canvas.width, H = canvas.height, L = 78, R = 30, T = 18, B = 62;
    // One pixel for each cell: paper outside the range of the column, then from a pale wash to a
    // dark blue with the square root of the entry, so that the ridges of the table stand out.
    const image = picture.getContext('2d').createImageData(kt, kz), px = image.data; let best = 0, bestI = 0, bestJ = 0;
    for (let k = 0; k < px.length; k += 4) { px[k] = 255; px[k + 1] = 254; px[k + 2] = 250; px[k + 3] = 255; }
    for (let i = 0; i < kt; i++) for (let j = jlo[i]; j <= jhi[i]; j++) {
      const v = table[offset[i] + j - jlo[i]], shade = Math.max(.07, Math.sqrt(v)), deep = Math.max(0, shade - .75) * 4, at = 4 * ((kz - 1 - j) * kt + i);
      px[at] = 255 - shade * 206 - deep * 22; px[at + 1] = 254 - shade * 160 - deep * 50; px[at + 2] = 250 - shade * 70 - deep * 90;
      if (v > best) { best = v; bestI = i; bestJ = j; }
    }
    picture.getContext('2d').putImageData(image, 0, 0);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.imageSmoothingEnabled = false; ctx.drawImage(picture, L, T, W - L - R, H - T - B);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(L + .5, T + .5, W - L - R - 1, H - T - B - 1);
    const x = i => L + (i + .5) / kt * (W - L - R), y = j => T + (kz - .5 - j) / kz * (H - T - B);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 3; ctx.beginPath(); ctx.arc(x(bestI), y(bestJ), 11, 0, 2 * Math.PI); ctx.stroke();
    ctx.fillStyle = MUTED; ctx.font = '22px Geist, sans-serif'; ctx.textBaseline = 'middle'; ctx.textAlign = 'center';
    for (const [t, label] of [[-grid.tiltMax, `−${grid.tiltMax.toFixed(2)}`], [0, '0'], [grid.tiltMax, grid.tiltMax.toFixed(2)]]) ctx.fillText(label, L + (t + grid.tiltMax) / (2 * grid.tiltMax) * (W - L - R), H - B + 20);
    ctx.fillText('tilt of the zoomed column', L + (W - L - R) / 2, H - 14);
    ctx.textAlign = 'right'; ctx.fillText(grid.zmax.toFixed(2), L - 10, T + 10); ctx.fillText(grid.zmin.toFixed(2).replace('-', '−'), L - 10, H - B - 10); ctx.fillText('height', L - 10, T + (H - T - B) / 2);
    const now = history[grid.steps], bound = Math.min(now.ratio, now.rate), alpha = holderExponent(state.a, 2), dimension = 1 + Math.log2(bound);
    $('#grid-a-value').textContent = state.a.toFixed(2); $('#grid-level-value').textContent = grid.steps;
    $('#grid-count').textContent = now.count < 1e9 ? fmt(now.count) : `about 10 to the power ${Math.log10(now.count).toFixed(1)}`;
    $('#grid-rate').textContent = now.rate.toFixed(4); $('#grid-ratio').textContent = now.ratio.toFixed(4);
    $('#grid-dimension').textContent = dimension.toFixed(3); $('#grid-box').textContent = (2 - alpha).toFixed(3); $('#grid-half').textContent = (2 - alpha / 2).toFixed(3);
    $('#grid-cells').textContent = fmt(grid.cells);
    $('#grid-verdict').textContent = dimension < 2 - alpha / 2 ? 'yes' : 'not yet';
    pressed($$('[data-gsize]'), el => el.dataset.gsize === state.size);
  }
  const refresh = () => { advance(); draw(); };
  $$('[data-gsize]').forEach(el => el.addEventListener('click', () => { state.size = el.dataset.gsize; build(); refresh(); }));
  aInput.addEventListener('input', () => { state.a = Number(aInput.value); build(); refresh(); });
  levelInput.addEventListener('input', () => { state.level = Math.round(Number(levelInput.value)); refresh(); });
  build(); refresh();
});

// The bound for every ratio a of the Takagi function: one run of the grid for each short interval of a.
exhibit('#fig-sweep', async () => {
  const canvas = $('#sweep-canvas'), ctx = canvas.getContext('2d'), input = $('#sweep-a');
  const {from, step, bounds} = await (await fetch(new URL('./takagi-sweep.json', import.meta.url))).json();
  const to = from + step * bounds.length, box = a => 2 + Math.log2(a), half = a => 2 + Math.log2(a) / 2;
  input.min = from; input.max = to - step; input.step = step;
  function draw() {
    const a = Number(input.value), piece = Math.min(bounds.length - 1, Math.max(0, Math.round((a - from) / step))), W = canvas.width, H = canvas.height, L = 50, R = 16, T = 16, B = 50;
    const px = v => L + (v - from) / (to - from) * (W - L - R), py = v => H - B - (v - 1) / 1 * (H - T - B);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = '17px Geist, sans-serif'; ctx.textBaseline = 'middle';
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(L, T); ctx.lineTo(L, H - B); ctx.lineTo(W - R, H - B); ctx.stroke();
    ctx.fillStyle = MUTED; ctx.textAlign = 'right'; for (const v of [1, 1.5, 2]) ctx.fillText(String(v), L - 8, py(v));
    ctx.textAlign = 'center'; for (const v of [.6, .7, .8, .9]) ctx.fillText(String(v), px(v), H - B + 16); ctx.fillText('ratio a', px((from + to) / 2), H - 12);
    const curve = (value, colour, width, dash = []) => { ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath(); for (let k = 0; k <= 200; k++) { const v = from + (to - from) * k / 200; ctx[k ? 'lineTo' : 'moveTo'](px(v), py(value(v))); } ctx.stroke(); ctx.setLineDash([]); };
    curve(box, MUTED, 1.4); curve(half, MUTED, 1.2, [5, 4]);
    ctx.strokeStyle = BLUE; ctx.lineWidth = 2; ctx.beginPath(); bounds.forEach((v, k) => { ctx[k ? 'lineTo' : 'moveTo'](px(from + k * step), py(v)); ctx.lineTo(px(from + (k + 1) * step), py(v)); }); ctx.stroke();
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(px(a + step / 2), py(bounds[piece]), 6, 0, 2 * Math.PI); ctx.fill();
    const lo = from + piece * step;
    $('#sweep-a-value').textContent = `${lo.toFixed(5)} to ${(lo + step).toFixed(5)}`;
    $('#sweep-bound').textContent = bounds[piece].toFixed(4); $('#sweep-box').textContent = `${box(lo).toFixed(4)} to ${box(lo + step).toFixed(4)}`;
    $('#sweep-half').textContent = half(lo).toFixed(4); $('#sweep-gap').textContent = (bounds[piece] - box(lo)).toFixed(4);
  }
  input.addEventListener('input', draw); input.value = .7; draw();
});

// ---------- 6. Shadows: a square whose shadow collapses for a whole circle of planes ----------
exhibit('#fig-square', () => {
  const canvas = $('#square-canvas'), ctx = canvas.getContext('2d'), view = {yaw: -.6, pitch: .45}, state = {tilt: 55, turn: 20};
  const dot = (p, q) => p[0] * q[0] + p[1] * q[1] + p[2] * q[2];
  function draw() {
    const W = canvas.width, H = canvas.height, unit = 92, phi = state.tilt * Math.PI / 180, psi = state.turn * Math.PI / 180;
    // The plane is spanned by u1 and u2. The square lies in the plane z = 0.
    const u1 = [Math.cos(psi), Math.sin(psi), 0], u2 = [-Math.sin(psi) * Math.cos(phi), Math.cos(psi) * Math.cos(phi), Math.sin(phi)];
    const normal = [Math.sin(psi) * Math.sin(phi), -Math.cos(psi) * Math.sin(phi), Math.cos(phi)];
    const onPlane = (s, t) => [0, 1, 2].map(i => s * u1[i] + t * u2[i]), shadowOf = p => onPlane(dot(p, u1), dot(p, u2));
    const cy = Math.cos(view.yaw), sy = Math.sin(view.yaw), cp = Math.cos(view.pitch), sp = Math.sin(view.pitch);
    const screen = ([x, y, z]) => { const X = x * cy - y * sy, Y = x * sy + y * cy; return [W / 2 + X * unit, H / 2 - (z * cp - Y * sp) * unit]; };
    const path = points => { ctx.beginPath(); points.forEach((p, i) => { const [x, y] = screen(p); if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y); }); ctx.closePath(); };
    const corners = [[-1, -1, 0], [1, -1, 0], [1, 1, 0], [-1, 1, 0]], shadow = corners.map(shadowOf);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.lineJoin = 'round';
    path([[-2, -2], [2, -2], [2, 2], [-2, 2]].map(([s, t]) => onPlane(s, t))); ctx.fillStyle = 'rgba(85,96,106,.07)'; ctx.fill(); ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.stroke();
    path(shadow); ctx.fillStyle = 'rgba(161,76,35,.3)'; ctx.fill(); ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.stroke();
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    corners.forEach((c, i) => { const [x0, y0] = screen(c), [x1, y1] = screen(shadow[i]); ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke(); });
    ctx.setLineDash([]);
    path(corners); ctx.fillStyle = 'rgba(49,94,180,.28)'; ctx.fill(); ctx.strokeStyle = BLUE; ctx.lineWidth = 2; ctx.stroke();
    const [ox, oy] = screen([0, 0, 0]), [nx, ny] = screen(normal.map(v => v * 1.5)), angle = Math.atan2(ny - oy, nx - ox);
    ctx.strokeStyle = INK; ctx.fillStyle = INK; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(ox, oy); ctx.lineTo(nx, ny); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(nx, ny); ctx.lineTo(nx - 9 * Math.cos(angle - .4), ny - 9 * Math.sin(angle - .4)); ctx.lineTo(nx - 9 * Math.cos(angle + .4), ny - 9 * Math.sin(angle + .4)); ctx.closePath(); ctx.fill();
    const flat = state.tilt >= 90;
    $('#square-tilt-value').textContent = `${state.tilt}°`; $('#square-turn-value').textContent = `${state.turn}°`;
    $('#square-area').textContent = Math.max(0, 4 * Math.cos(phi)).toFixed(2);
    $('#square-dim').textContent = flat ? '1' : '2'; $('#square-verdict').textContent = flat ? 'exceptional, for every turn' : 'not exceptional';
  }
  $('#square-tilt').addEventListener('input', e => { state.tilt = Math.round(Number(e.target.value)); draw(); });
  $('#square-turn').addEventListener('input', e => { state.turn = Math.round(Number(e.target.value)); draw(); });
  turnable(canvas, view, draw, [.1, 1.4]);
  draw();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
document.documentElement.dataset.ready = 'true';
