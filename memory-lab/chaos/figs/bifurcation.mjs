// The bifurcation diagram: for every value of r across, run the loop, throw away the first passes, and plot the
// states it keeps visiting. Options
//   map       'logistic' or 'sine'
//   view      'whole', 'zoom' or 'three'
//   compact   no controls: a small fixed picture
//   mandel    add the real axis of the Mandelbrot set under the diagram, column by column at c = r/2 − r²/4
//   marks     draw the lines of the first doublings
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER, SERIF, MONO} from '../../article.mjs';
import {MAPS, DELTA, R_INFINITY, PERIOD3, wholeView, zoomView, period3View, diagram, advance, clearCounts, shades, escapeTime, period, superstable, accumulation} from '../engine-cascade.mjs';

const BLUE = [49, 94, 180], WASH = [255, 254, 250];
const MARKS = {logistic: [[3, '3'], [1 + Math.sqrt(6), '1 + √6'], [R_INFINITY, 'r∞'], [PERIOD3, '1 + √8']], sine: []};
const fmtR = (v, span) => v.toFixed(Math.max(2, Math.min(9, Math.ceil(-Math.log10(span)) + 3)));

export function build(el, {map: kind = 'logistic', view = 'whole', compact = false, mandel = false, marks = !compact, aspect} = {}) {
  const map = MAPS[kind], pInf = kind === 'logistic' ? R_INFINITY : accumulation(superstable(map, 10));
  const views = {whole: () => wholeView(map), zoom: k => zoomView(map, pInf, k), three: () => period3View(map)};
  const state = {v: views[view](view === 'zoom' ? 1 : 0), k: view === 'zoom' ? 1 : 0, d: null, img: null, strip: null, pointer: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  if (!compact) el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const off = document.createElement('canvas'), offStrip = document.createElement('canvas');
  let g = null, run = null;

  const layout = (w, h) => {
    const dpr = Math.min(2, window.devicePixelRatio || 1), stripH = mandel ? Math.round(h * .28) : 0;
    const top = compact ? (marks ? 22 : 8) : 26;
    const l = compact ? 28 : 40, r = compact ? 8 : 12, t = top;
    const bot = compact ? (mandel ? 20 : 22) : 34;
    const b = h - bot - (mandel ? stripH + 24 : 0);
    return {w, h, dpr, l, r: w - r, t, b, stripT: b + 24, stripB: b + 24 + stripH, cols: Math.max(10, Math.round((w - r - l) * dpr)), rows: Math.max(10, Math.round((b - t) * dpr)), stripRows: 2 * Math.round(stripH * dpr / 2)};
  };

  const startDiagram = () => {
    if (!g) return;
    state.d = diagram(map, state.v, g.cols, g.rows);
    advance(state.d, {skip: 300, count: 0}); clearCounts(state.d);
    // Paint a quick initial preview synchronously so continuous ▷ zoom never flashes blank white.
    advance(state.d, {skip: 0, count: 40});
    off.width = g.cols; off.height = g.rows; state.img = off.getContext('2d').createImageData(g.cols, g.rows);
    paintImage();
    if (mandel) startStrip();
    run?.start();
  };
  // the strip of the Mandelbrot set: column i has the r of column i of the diagram
  const startStrip = () => {
    const {p0, p1} = state.v, w = g.cols, h = g.stripRows, img = offStrip.getContext('2d').createImageData(w, h);
    offStrip.width = w; offStrip.height = h;
    const cs = Float64Array.from({length: w}, (_, i) => { const r = p0 + (i + .5) / w * (p1 - p0); return r / 2 - r * r / 4; });
    state.strip = {img, cs, row: 0, half: Math.max(.25, .5 * Math.abs(cs[w - 1] - cs[0]) * h / w)};
  };
  const stripStep = budget => {
    const s = state.strip; if (!s) return true;
    const w = g.cols, h = g.stripRows, mid = h / 2, out = s.img.data, end = performance.now() + budget;
    while (s.row < Math.ceil(mid) && performance.now() < end) {
      const ci = (s.row + .5) / mid * s.half;
      for (const j of [Math.floor(mid) - 1 - s.row, Math.ceil(mid) + s.row]) {
        if (j < 0 || j >= h) continue;
        for (let i = 0; i < w; i++) {
          const n = escapeTime(s.cs[i], ci, 300), a = n >= 300 ? .42 : .1 * Math.min(1, Math.log1p(n) / Math.log1p(300)) ** 2, o = 4 * (j * w + i);
          out[o] = WASH[0] + (32 - WASH[0]) * a; out[o + 1] = WASH[1] + (38 - WASH[1]) * a; out[o + 2] = WASH[2] + (42 - WASH[2]) * a; out[o + 3] = 255;
        }
      }
      s.row++;
    }
    offStrip.getContext('2d').putImageData(s.img, 0, 0);
    return s.row >= Math.ceil(mid);
  };

  const paintImage = () => {
    const s = shades(state.d, compact ? .7 : .55), out = state.img.data;
    for (let i = 0; i < s.length; i++) { const a = s[i], o = 4 * i; out[o] = WASH[0] + (BLUE[0] - WASH[0]) * a; out[o + 1] = WASH[1] + (BLUE[1] - WASH[1]) * a; out[o + 2] = WASH[2] + (BLUE[2] - WASH[2]) * a; out[o + 3] = 255; }
    off.getContext('2d').putImageData(state.img, 0, 0);
  };

  const draw = (ctx, w, h) => {
    const fresh = !g || g.w !== w || g.h !== h;
    if (fresh) { g = layout(w, h); }
    ctx.clearRect(0, 0, w, h);
    const {l, r, t, b} = g, {p0, p1, x0, x1} = state.v, X = p => l + (p - p0) / (p1 - p0) * (r - l), Y = x => b - (x - x0) / (x1 - x0) * (b - t);
    ctx.fillStyle = PAPER; ctx.fillRect(l, t, r - l, b - t);
    if (state.img) ctx.drawImage(off, l, t, r - l, b - t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, t, r - l, b - t);
    if (mandel) {
      ctx.drawImage(offStrip, l, g.stripT, r - l, g.stripB - g.stripT); ctx.strokeRect(l, g.stripT, r - l, g.stripB - g.stripT);
      label(ctx, 'Mandelbrot set, c = r/2 − r²/4', l + 6, g.stripT + 14, {colour: INK});
      for (const rv of [2.8, 3.0, 3.4, 3.8, 4.0]) {
        if (rv < p0 - 1e-6 || rv > p1 + 1e-6) continue;
        const cv = rv / 2 - rv * rv / 4;
        label(ctx, `c = ${cv.toFixed(2).replace('-', '−')}`, X(rv), g.stripB + 13, {align: rv === 2.8 ? 'left' : rv === 4.0 ? 'right' : 'center', size: 10.5});
      }
    }
    // the first doublings
    if (marks) for (const [m, text] of MARKS[kind]) {
      if (m < p0 || m > p1) continue;
      ctx.strokeStyle = K[2]; ctx.globalAlpha = .7; ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(X(m), t); ctx.lineTo(X(m), b);
      if (mandel) { ctx.moveTo(X(m), g.stripT); ctx.lineTo(X(m), g.stripB); }
      ctx.stroke(); ctx.setLineDash([]); ctx.globalAlpha = 1;
      label(ctx, text, X(m), t - 8, {align: 'center', colour: K[2], size: 12});
    }
    // axes
    const span = p1 - p0, base = 10 ** Math.floor(Math.log10(span)), want = compact ? 3 : 5;
    const step = [1, .5, .2, .1].map(m => m * base).find(st => span / st >= want) || base / 10, digits = Math.max(1, -Math.floor(Math.log10(step) + 1e-9));
    const minGap = compact ? 34 : Math.max(42, (digits + 3) * 7.5);
    let lastTickX = -1e9;
    const litR = state.lit === 'r';
    if (litR) { ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(l, b); ctx.lineTo(r, b); ctx.stroke(); ctx.lineWidth = 1; }
    for (let v = Math.ceil(p0 / step - 1e-9) * step; v <= p1 + step * 1e-6; v += step) {
      const xv = X(v);
      ctx.strokeStyle = litR ? K[1] : LINE; ctx.beginPath(); ctx.moveTo(xv, b); ctx.lineTo(xv, b + 4); ctx.stroke();
      if (xv - lastTickX >= minGap) {
        const align = xv < l + 16 ? 'left' : xv > r - 16 ? 'right' : 'center';
        label(ctx, v.toFixed(digits), xv, b + 15, {align, size: compact ? 11 : 12, colour: litR ? K[1] : MUTED});
        lastTickX = xv;
      }
    }
    const pSym = kind === 'sine' ? 'a →' : 'r →';
    if (!compact) { label(ctx, pSym, r, h - 3, {align: 'right', colour: K[1], font: SERIF, size: 13.5, weight: litR ? '600' : ''}); label(ctx, 'x', l - 26, (t + b) / 2 + 5, {colour: K[0], font: SERIF, size: 15}); }
    for (const v of [x0, x1]) label(ctx, v.toFixed(v === 0 || v === 1 ? 0 : 3), l - 5, Y(v) + (v === x1 ? 10 : 0), {align: 'right', size: 11});
    // the pointer
    if (state.pointer !== null) {
      const px = X(state.pointer.r);
      ctx.strokeStyle = K[1]; ctx.lineWidth = litR ? 2 : 1.2; ctx.beginPath(); ctx.moveTo(px, t); ctx.lineTo(px, mandel ? g.stripB : b); ctx.stroke();
    }
    if (fresh) startDiagram();
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), aspect || (compact ? .62 : mandel ? .62 : .48), draw);

  run = animate(el, dt => {
    if (!state.d) return false;
    const reduced = dt > 100;
    const end = performance.now() + (reduced ? 1e6 : 9), goal = reduced ? 200 : 400;
    while (performance.now() < end && state.d.passes < goal) advance(state.d, {skip: 0, count: 40});
    const stripDone = stripStep(reduced ? 1e6 : 4);
    paintImage(); fig.redraw();
    return state.d.passes < goal || !stripDone;
  });
  if (state.d) run.start();

  const setView = v => { state.v = v; startDiagram(); fig.redraw(); report(); };
  let outs = null, picks = null, zoom = null;
  const report = () => {
    if (!outs) return;
    const {p0, p1} = state.v;
    outs.view.textContent = `${fmtR(p0, p1 - p0)} to ${fmtR(p1, p1 - p0)}`;
    if (state.pointer) { outs.r.textContent = fmtR(state.pointer.r, p1 - p0); outs.loop.textContent = state.pointer.q ? `${state.pointer.q}` : 'none up to 64'; }
    else { outs.r.textContent = '—'; outs.loop.textContent = '—'; }
  };
  if (!compact) {
    const controls = el.querySelector('.fig-controls');
    picks = choice(controls, [['whole', 'Whole picture'], ['zoom', 'Zoom into the end'], ['three', 'Window of period 3']], view, v => {
      zoom.dispatchEvent(new Event('playstop'));
      zoom.parentElement.hidden = v !== 'zoom';
      if (v === 'zoom') { zoom.setValue(1); state.k = 1; setView(views.zoom(1)); } else setView(views[v]());
    }, 'View');
    zoom = slider(controls, {label: 'Zoom steps <i>k</i> (each one × <i class="k3">δ</i> across)', min: 0, max: 4, step: .02, value: 1, format: v => v.toFixed(2), play: 10,
      oninput: v => { state.k = v; setView(views.zoom(v)); }});
    zoom.parentElement.hidden = view !== 'zoom';
    outs = readout(el, [['view', '<i class="k2">r</i> from'], ['r', 'Pointer at <i class="k2">r</i> ='], ['loop', 'Loop length:']]);
    report();
    const canvas = fig.canvas; let pending = 0;
    const inspect = e => {
      const rect = canvas.getBoundingClientRect(), u = (e.clientX - rect.left - g.l) / (g.r - g.l);
      if (u < 0 || u > 1) { state.pointer = null; fig.redraw(); report(); return; }
      const r = state.v.p0 + u * (state.v.p1 - state.v.p0);
      state.pointer = {r, q: state.pointer?.q}; fig.redraw();
      cancelAnimationFrame(pending); pending = requestAnimationFrame(() => { state.pointer && (state.pointer.q = period(map, r, {skip: 6000})); report(); });
    };
    canvas.addEventListener('pointermove', inspect);
    canvas.addEventListener('pointerdown', inspect);
    canvas.addEventListener('pointerleave', () => { state.pointer = null; fig.redraw(); report(); });
  }
  return {
    set(o) {
      if (zoom) zoom.dispatchEvent(new Event('playstop'));
      if (o.view === 'zoom') { state.k = o.k ?? 1; picks?.select('zoom'); if (zoom) { zoom.parentElement.hidden = false; zoom.setValue(state.k); } setView(views.zoom(state.k)); }
      else if (o.view) { picks?.select(o.view); if (zoom) zoom.parentElement.hidden = true; setView(views[o.view]()); }
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
