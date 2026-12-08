// Figure of the exhibit "cascade": the bifurcation diagram with a zoom, the superstable parameters and the ratios of
// their gaps, and under the diagram the real axis of the Mandelbrot set in the same columns.
import {$, $$, PAPER, OCHRE, hues, reducedMotion} from '../book.mjs';
import {pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {DELTA, MAPS, superstable, cascadeTable, accumulation, cOfR, rOfC, wholeView, zoomView, period3View, PERIOD3,
  windowOnset, viewFromRectangle, viewAround, diagram, advance, clearCounts, shades, escapeTime} from './engine-cascade.mjs';

const ROWS = 13;                                    // n = 0 … 12; beyond that rounding spoils the ratios
const NAME = {logistic: 'r', sine: 'a'};
const minus = s => String(s).replace(/-/g, '−');
const sup = n => String(n).replace(/-/g, '⁻').replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const exp = (v, digits = 3) => { if (v >= .01) return v.toPrecision(digits + 1); const [m, e] = v.toExponential(digits).split('e'); return `${m} × 10${sup(Number(e))}`; };
const hex = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16));
const BLUE_RGB = hues[0], PAPER_RGB = hex(PAPER), INK_RGB = INK;

// Text centred at x, moved so that it stays between left and right.
function label(ctx, text, x, y, left, right) {
  const w = ctx.measureText(text).width, at = Math.max(left + w / 2, Math.min(right - w / 2, x));
  ctx.textAlign = 'center'; ctx.fillText(text, at, y);
}

// Ticks at round values between a and b, about `count` of them.
function ticks(a, b, count) {
  const lo = Math.min(a, b), hi = Math.max(a, b), raw = (hi - lo) / Math.max(1, count), power = 10 ** Math.floor(Math.log10(raw));
  const step = [1, 2, 5, 10].map(m => m * power).find(s => s >= raw) || 10 * power, digits = Math.max(0, -Math.floor(Math.log10(step) + 1e-9));
  const out = [];
  for (let t = Math.ceil(lo / step) * step; t <= hi + step * 1e-9; t += step) out.push({at: t, label: minus(t.toFixed(digits))});
  return out;
}

export function build(el) {
  const canvas = $('#cascade-canvas', el), ctx = canvas.getContext('2d');
  const state = {kind: 'logistic', view: wholeView(MAPS.logistic), preset: 'whole', k: 0, selected: 1, history: []};
  const tables = {}, ends = {}, onsets = {};
  let g = null, d = null, strip = null, job = 0, frame = 0, snapshot = null;

  const map = () => MAPS[state.kind];
  function table() {
    if (!tables[state.kind]) {
      const R = superstable(map(), ROWS);
      tables[state.kind] = cascadeTable(R); ends[state.kind] = accumulation(R); onsets[state.kind] = state.kind === 'logistic' ? PERIOD3 : windowOnset(map(), 3);
    }
    return tables[state.kind];
  }

  // The size of the canvas follows its width on the screen, so the text stays readable. u is canvas pixels per CSS pixel.
  function layout() {
    const css = canvas.getBoundingClientRect().width || 700, ratio = Math.min(2, window.devicePixelRatio || 1);
    const W = Math.max(320, Math.min(1400, Math.round(css * ratio))), H = Math.round(W * (css < 480 ? .86 : .72)), u = W / css;
    if (canvas.width !== W || canvas.height !== H) { canvas.width = W; canvas.height = H; }
    const L = Math.round(40 * u), R = Math.round(8 * u), T = Math.round(22 * u), font = 12 * u;
    const stripH = Math.round(H * .16), bottom = H - Math.round(24 * u), S1 = bottom, S0 = S1 - stripH, D = S0 - Math.round(30 * u);
    g = {W, H, u, L, R, T, D, S0, S1, font, plotW: W - L - R, plotH: D - T, stripH};
  }

  const px = p => g.L + (p - state.view.p0) / (state.view.p1 - state.view.p0) * g.plotW;
  const py = x => g.T + (state.view.x1 - x) / (state.view.x1 - state.view.x0) * g.plotH;

  // The diagram as pixels: blue on paper, darker where the orbit spends more of its time.
  function diagramImage() {
    const img = ctx.createImageData(g.plotW, g.plotH), s = shades(d), out = img.data;
    for (let j = 0; j < g.plotH; j++) for (let i = 0; i < g.plotW; i++) {
      const a = s[j * g.plotW + i], o = 4 * (j * g.plotW + i);
      for (let c = 0; c < 3; c++) out[o + c] = Math.round(PAPER_RGB[c] * (1 - a) + BLUE_RGB[c] * a);
      out[o + 3] = 255;
    }
    return img;
  }

  // The strip of the Mandelbrot set. Column i has the same r as column i of the diagram, so c = r/2 − r²/4.
  // The height in c is chosen so that one pixel is about as tall as it is wide in the middle of the strip.
  // The strip is symmetric about the real axis. It is made a few rows at a time, from the real axis outward.
  function stripJob() {
    const {p0, p1} = state.view, w = g.plotW, h = g.stripH, img = ctx.createImageData(w, h);
    for (let o = 0; o < img.data.length; o += 4) { img.data[o] = PAPER_RGB[0]; img.data[o + 1] = PAPER_RGB[1]; img.data[o + 2] = PAPER_RGB[2]; img.data[o + 3] = 255; }
    const mid = (p0 + p1) / 2, cell = Math.abs((mid - 1) / 2) * (p1 - p0) / w, depth = Math.log(map().view[1] - map().view[0]) - Math.log(p1 - p0);
    return {img, w, h, half: Math.ceil(h / 2), cell, limit: Math.round(160 + 60 * Math.max(0, depth)), next: 0, cs: Float64Array.from({length: w}, (_, i) => cOfR(p0 + (i + .5) / w * (p1 - p0)))};
  }
  function stripStep(job, budget) {
    const {img: {data: out}, w, h, half, cell, limit, cs} = job, begin = performance.now();
    while (job.next < half && performance.now() - begin < budget) {
      const j = half - 1 - job.next++, ci = (half - j - .5) * cell;
      for (let i = 0; i < w; i++) {
        const n = escapeTime(cs[i], ci, limit), a = n >= limit ? .3 : .12 * Math.min(1, Math.log1p(n) / Math.log1p(limit)) ** 3;
        for (const row of [j, h - 1 - j]) {
          const o = 4 * (row * w + i);
          for (let c = 0; c < 3; c++) out[o + c] = Math.round(PAPER_RGB[c] * (1 - a) + INK_RGB[c] * a);
        }
      }
    }
    return job.next >= half;
  }

  // The vertical lines: dashed grey for fixed parameters, ochre for the chosen row of the table.
  function marks() {
    const R = table(), end = ends[state.kind], name = NAME[state.kind];
    const list = state.kind === 'logistic'
      ? [{p: 3, label: '3'}, {p: 1 + Math.sqrt(6), label: '1 + √6'}, {p: end, label: 'R∞'}, {p: PERIOD3, label: '1 + √8'}]
      : [{p: end, label: 'R∞'}, {p: onsets.sine, label: 'period 3'}];
    return {fixed: list.filter(m => m.p > state.view.p0 && m.p < state.view.p1), chosen: R[state.selected].value, name};
  }

  function paint() {
    const {W, H, u, L, T, D, S0, S1, plotW, plotH, font} = g, logistic = state.kind === 'logistic';
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.putImageData(diagramImage(), L, T);
    if (logistic && strip) ctx.putImageData(strip.img, L, S0);
    ctx.font = `${font}px Geist, sans-serif`; ctx.textBaseline = 'alphabetic';
    // frames
    ctx.strokeStyle = LINE; ctx.lineWidth = Math.max(1, u);
    ctx.strokeRect(L - .5, T - .5, plotW + 1, plotH + 1);
    if (logistic) ctx.strokeRect(L - .5, S0 - .5, plotW + 1, S1 - S0 + 1);
    // the real axis: every real c between −2 and ¼ is in the Mandelbrot set
    if (logistic) { ctx.strokeStyle = `rgba(${INK.join(',')},.85)`; ctx.lineWidth = Math.max(1, .8 * u); ctx.beginPath(); ctx.moveTo(L, (S0 + S1) / 2); ctx.lineTo(L + plotW, (S0 + S1) / 2); ctx.stroke(); }
    // ticks of r under the diagram, of x on the left, of c under the strip
    ctx.fillStyle = MUTED; ctx.strokeStyle = LINE; ctx.lineWidth = Math.max(1, u);
    const tickCount = Math.max(3, Math.round(plotW / u / 80));
    for (const t of ticks(state.view.p0, state.view.p1, tickCount)) { const x = px(t.at); ctx.beginPath(); ctx.moveTo(x, D); ctx.lineTo(x, D + 4 * u); ctx.stroke(); label(ctx, t.label, x, D + 17 * u, L - 2 * u, W - 2 * u); }
    ctx.textAlign = 'left'; ctx.fillText(NAME[state.kind], 4 * u, D + 17 * u);
    ctx.textAlign = 'right';
    for (const t of ticks(state.view.x0, state.view.x1, Math.max(2, Math.round(plotH / u / 60)))) { const y = py(t.at); ctx.beginPath(); ctx.moveTo(L - 4 * u, y); ctx.lineTo(L, y); ctx.stroke(); ctx.fillText(t.label, L - 6 * u, y + 4 * u); }
    ctx.textAlign = 'left'; ctx.fillText('x', 4 * u, T + 4 * u);
    if (logistic) {
      const c0 = cOfR(state.view.p0), c1 = cOfR(state.view.p1);
      for (const t of ticks(c1, c0, tickCount)) { const x = px(rOfC(t.at)); if (x < L - 1 || x > L + plotW + 1) continue; ctx.beginPath(); ctx.moveTo(x, S1); ctx.lineTo(x, S1 + 4 * u); ctx.stroke(); label(ctx, t.label, x, S1 + 17 * u, L - 2 * u, W - 2 * u); }
      ctx.textAlign = 'left'; ctx.fillText('c', 4 * u, S1 + 17 * u);
    } else {
      ctx.textAlign = 'center'; ctx.fillText('The sine map has no change of variable to z² + c, so there is no strip of the Mandelbrot set.', L + plotW / 2, (S0 + S1) / 2 + 4 * u);
    }
    // the marks
    const {fixed, chosen} = marks();
    ctx.setLineDash([4 * u, 4 * u]); ctx.strokeStyle = MUTED; ctx.lineWidth = Math.max(1, .8 * u);
    let lastRight = -Infinity; ctx.textAlign = 'center'; ctx.fillStyle = MUTED;
    for (const m of fixed) {
      const x = Math.round(px(m.p)) + .5; ctx.beginPath(); ctx.moveTo(x, T); ctx.lineTo(x, D); if (logistic) { ctx.moveTo(x, S0); ctx.lineTo(x, S1); } ctx.stroke();
      const w = ctx.measureText(m.label).width; if (x - w / 2 > lastRight + 6 * u && x + w / 2 < W) { ctx.fillText(m.label, x, T - 7 * u); lastRight = x + w / 2; }
    }
    ctx.setLineDash([]);
    if (chosen > state.view.p0 && chosen < state.view.p1) {
      const x = Math.round(px(chosen)) + .5; ctx.strokeStyle = OCHRE; ctx.lineWidth = Math.max(1, 1.2 * u);
      ctx.beginPath(); ctx.moveTo(x, T); ctx.lineTo(x, D); if (logistic) { ctx.moveTo(x, S0); ctx.lineTo(x, S1); } ctx.stroke();
      if (state.view.x0 < .5 && state.view.x1 > .5) { ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, py(.5), 3.5 * u, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.2 * u; ctx.stroke(); }
      if (logistic) { ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, (S0 + S1) / 2, 3 * u, 0, 2 * Math.PI); ctx.fill(); }
    }
  }

  function report() {
    const v = state.view, rows = table(), name = NAME[state.kind], base = wholeView(map());
    const dp = Math.max(3, Math.ceil(-Math.log10(v.p1 - v.p0)) + 2), dx = Math.max(3, Math.ceil(-Math.log10(v.x1 - v.x0)) + 2);
    $('#cascade-k-value', el).textContent = `k = ${state.k.toFixed(2)}`;
    $('#cascade-view-p-label', el).textContent = `View in ${name}`;
    $('#cascade-view-p', el).textContent = `${v.p0.toFixed(dp)} to ${v.p1.toFixed(dp)}`;
    $('#cascade-view-x', el).textContent = `${v.x0.toFixed(dx)} to ${v.x1.toFixed(dx)}`;
    const mp = (base.p1 - base.p0) / (v.p1 - v.p0), mx = (base.x1 - base.x0) / (v.x1 - v.x0), m = z => z < 100 ? z.toFixed(z < 10 ? 2 : 1) : Math.round(z).toLocaleString('en');
    $('#cascade-magnification', el).textContent = `× ${m(mp)} and × ${m(mx)}`;
    const last = rows[ROWS - 1];
    $('#cascade-ratio-label', el).textContent = `Ratio of the last two gaps, n = ${last.n}`;
    $('#cascade-ratio', el).textContent = last.ratio.toFixed(6);
    $('#cascade-end-label', el).innerHTML = 'End of the cascade <i>R</i><sub>∞</sub>, from the table';
    $('#cascade-end', el).textContent = ends[state.kind].toFixed(12);
    const R = rows[state.selected].value;
    $('#cascade-chosen-label', el).innerHTML = state.kind === 'logistic' ? `Chosen row: <i>R</i><sub>${state.selected}</sub> and its <i>c</i>` : `Chosen row: <i>R</i><sub>${state.selected}</sub>`;
    $('#cascade-chosen', el).textContent = state.kind === 'logistic' ? `${R.toFixed(10)} ↔ ${minus(cOfR(R).toFixed(10))}` : R.toFixed(10);
    $('#cascade-param-head', el).innerHTML = `<i>R</i><sub><i>n</i></sub> (${name})`;
    $$('#cascade-table tbody tr', el).forEach((tr, n) => {
      const row = rows[n], cells = tr.querySelectorAll('td');
      cells[0].textContent = row.value.toFixed(10);
      cells[1].textContent = n ? exp(row.gap, 3) : '—';
      cells[2].textContent = n >= 2 ? row.ratio.toFixed(6) : '—';
      tr.classList.toggle('active', n === state.selected);
      tr.querySelector('button').setAttribute('aria-pressed', n === state.selected);
    });
    pressed($$('[data-map]', el), b => b.dataset.map === state.kind);
    pressed($$('[data-view]', el), b => b.dataset.view === state.preset);
    $('#cascade-back', el).disabled = !state.history.length;
  }

  // Run the orbits in slices, one slice per frame, and show the picture as it fills in.
  function start() {
    const id = ++job; cancelAnimationFrame(frame); clearTimeout(frame);
    layout(); table();
    d = diagram(map(), state.view, g.plotW, g.plotH);
    advance(d, {skip: 300, count: 150});
    strip = state.kind === 'logistic' ? stripJob() : null; el.dataset.state = 'drawing';
    if (strip) stripStep(strip, 4);
    paint(); report();
    const zoomDepth = Math.max(0, Math.log((map().view[1] - map().view[0]) / (state.view.p1 - state.view.p0)) / Math.log(DELTA));
    const target = Math.round(6000 + 3000 * Math.min(6, zoomDepth));
    let counted = 150, cleared = false, shown = performance.now();
    const slice = () => {
      if (id !== job) return;
      if (!visible.has(el)) { frame = setTimeout(slice, 200); return; }
      const begin = performance.now();
      const stripDone = !strip || stripStep(strip, 6);
      while (performance.now() - begin < 10 && counted < target) {
        advance(d, {count: 250}); counted += 250;
        // the first steps are still close to the start: forget them once
        if (!cleared && counted >= 1500) { clearCounts(d); cleared = true; }
      }
      const done = counted >= target && stripDone, now = performance.now();
      if (done || (!reducedMotion && now - shown > 90)) { paint(); shown = now; }
      if (done) { el.dataset.state = 'done'; return; }
      frame = requestAnimationFrame(slice);
    };
    frame = requestAnimationFrame(slice);
  }

  function setView(view, {preset = null, remember = true} = {}) {
    if (remember) state.history.push({view: state.view, preset: state.preset, k: state.k});
    state.view = view; state.preset = preset;
    start();
  }

  // Buttons
  $$('[data-map]', el).forEach(b => b.addEventListener('click', () => {
    if (state.kind === b.dataset.map) return;
    state.kind = b.dataset.map; state.history = []; state.k = 0; $('#cascade-k', el).value = '0';
    setView(wholeView(map()), {preset: 'whole', remember: false});
  }));
  $$('[data-view]', el).forEach(b => b.addEventListener('click', () => {
    state.k = 0; $('#cascade-k', el).value = '0';
    setView(b.dataset.view === 'whole' ? wholeView(map()) : period3View(map()), {preset: b.dataset.view});
  }));
  $('#cascade-back', el).addEventListener('click', () => {
    const last = state.history.pop(); if (!last) return;
    state.k = last.k; $('#cascade-k', el).value = String(last.k);
    setView(last.view, {preset: last.preset, remember: false});
  });
  $('#cascade-k', el).addEventListener('input', e => {
    const k = Number(e.target.value); state.k = k;
    table(); setView(zoomView(map(), ends[state.kind], k), {preset: k === 0 ? 'whole' : null, remember: false});
  });
  $('#cascade-table tbody', el).addEventListener('click', e => {
    const tr = e.target.closest('tr'); if (!tr) return;
    state.selected = Number(tr.dataset.n); paint(); report();
  });

  // Drag a rectangle to zoom into it. A click or a tap zooms in by 2 around that point.
  const at = e => { const b = canvas.getBoundingClientRect(), s = canvas.width / b.width; return [(e.clientX - b.left) * s, (e.clientY - b.top) * s]; };
  let drag = null;
  canvas.addEventListener('pointerdown', e => {
    const [x, y] = at(e); if (x < g.L || x > g.L + g.plotW || y < g.T || y > g.D) return;
    drag = {x, y, ex: x, ey: y}; snapshot = ctx.getImageData(0, 0, g.W, g.H); canvas.setPointerCapture(e.pointerId);
  });
  canvas.addEventListener('pointermove', e => {
    if (!drag) return;
    const [x, y] = at(e); drag.ex = Math.max(g.L, Math.min(g.L + g.plotW, x)); drag.ey = Math.max(g.T, Math.min(g.D, y));
    ctx.putImageData(snapshot, 0, 0);
    ctx.setLineDash([4 * g.u, 3 * g.u]); ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5 * g.u;
    ctx.strokeRect(Math.min(drag.x, drag.ex), Math.min(drag.y, drag.ey), Math.abs(drag.ex - drag.x), Math.abs(drag.ey - drag.y)); ctx.setLineDash([]);
  });
  const finish = e => {
    if (!drag) return;
    const {x, y, ex, ey} = drag, small = 6 * g.u, fx = v => (v - g.L) / g.plotW, fy = v => (v - g.T) / g.plotH; drag = null;
    if (e.type === 'pointercancel') { if (snapshot) ctx.putImageData(snapshot, 0, 0); return; }
    const wide = Math.abs(ex - x) > small, tall = Math.abs(ey - y) > small;
    state.k = 0; $('#cascade-k', el).value = '0';
    if (!wide && !tall) return setView(viewAround(state.view, fx(x), fy(y), 2));
    setView(viewFromRectangle(state.view, wide ? [fx(x), fx(ex)] : [0, 1], tall ? [fy(y), fy(ey)] : [0, 1]));
  };
  canvas.addEventListener('pointerup', finish); canvas.addEventListener('pointercancel', finish);

  // A new width of the canvas on the screen gives new pixel columns.
  let lastWidth = canvas.getBoundingClientRect().width;
  new ResizeObserver(() => { const w = canvas.getBoundingClientRect().width; if (Math.abs(w - lastWidth) > 24) { lastWidth = w; start(); } }).observe(canvas);

  start();
}
