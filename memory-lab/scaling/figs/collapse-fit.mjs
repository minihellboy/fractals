// The data collapse. The curves of four sizes are drawn against u = (p − p_c)·L^(1/ν), with p_c and 1/ν from two
// sliders. The ochre band is the spread of the curves at each u; the mismatch m is the root mean square distance of the
// curves from their mean. family 'warm': a made-up family that collapses exactly at p_c = 0.6, 1/ν = 0.5.
// family 'perc': the simulated percolation curves, with a map of the mismatch over the two settings beside them.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, PAPER, SERIF} from '../../article.mjs';
import {P_C, NU, SIZES, WARM, warmCurve, overlap, mismatch} from '../engine-collapse.mjs';
import {attach, curves as simCurves, fitOf, finished, samples, simulation, sizeColour, sizeKey} from './collapse.mjs';

const SETUP = {
  warm: {a: [0, 1], c: [.55, .65], start: {a: 0, c: .6}, known: {a: WARM.exponent, c: WARM.centre}},
  perc: {a: [.45, 1.05], c: [.575, .615], start: {a: 1 / NU, c: .5927}, known: {a: 1 / NU, c: P_C}},
};
const MAP = {nc: 56, na: 45, points: 40};
const clamp = (v, [lo, hi]) => Math.min(hi, Math.max(lo, v));
const num = (v, d) => v.toFixed(d).replace('-', '−');
function ticks(lo, hi, n = 5) {
  const raw = (hi - lo) / n, mag = 10 ** Math.floor(Math.log10(raw)), step = [1, 2, 5, 10].map(m => m * mag).find(s => s >= raw);
  const out = []; for (let t = Math.ceil(lo / step) * step; t <= hi + 1e-12; t += step) out.push(Math.abs(t) < step / 1e6 ? 0 : t);
  return {values: out, digits: Math.max(0, -Math.floor(Math.log10(step) + 1e-9))};
}
// a colour between paper and ochre, t from 0 to 1
const OCHRE = [161, 76, 35], WHITE = [255, 254, 250];

export function build(el, {family = 'warm'} = {}) {
  const S = SETUP[family], perc = family === 'perc';
  const state = {a: S.start.a, c: S.start.c, from: 8, lit: null, t: 0};
  const warm = SIZES.map(warmCurve);
  const list = () => (perc ? simCurves() : warm).filter(k => k.L >= state.from);

  el.insertAdjacentHTML('afterbegin', `<div class="${perc ? 'collapse-panels collapse-map' : ''}"><div class="fig-canvas"></div>${perc ? '<div class="fig-canvas"></div>' : ''}</div><div class="fig-controls"></div><div class="fig-out"></div>`);
  const [curveBox, mapBox] = el.querySelectorAll('.fig-canvas'), controls = el.querySelector('.fig-controls');

  const fig = canvasIn(curveBox, perc ? .66 : .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const ks = list(), range = overlap(ks, state.c, state.a);
    const box = {l: 34, r: w - 12, t: 12, b: h - 36};
    if (!range) return;
    const {X, Y} = axes(ctx, box, {x0: range[0], x1: range[1], y0: 0, y1: 1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const v of [0, .5, 1]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, v === .5 ? '½' : String(v), box.l - 6, Y(v) + 4, {align: 'right'}); }
    const xt = ticks(range[0], range[1], w < 420 ? 3 : 5);
    for (const t of xt.values) label(ctx, num(t, xt.digits), X(t), box.b + 15, {align: 'center'});
    label(ctx, 'u = (p − pc)·L^(1/ν) →', box.r, h - 4, {align: 'right', colour: state.lit === 'nu' ? K[2] : state.lit === 'p' ? K[1] : MUTED, weight: state.lit === 'nu' || state.lit === 'p' ? '600' : ''});
    // the spread of the curves at each u
    const n = Math.max(2, Math.round((box.r - box.l) / 2)), lo = [], hi = [];
    for (let j = 0; j <= n; j++) {
      const u = range[0] + (range[1] - range[0]) * j / n, ys = ks.map(k => k.at(state.c + u * k.L ** -state.a));
      lo.push([X(u), Y(Math.min(...ys))]); hi.push([X(u), Y(Math.max(...ys))]);
    }
    ctx.fillStyle = K[1]; ctx.globalAlpha = state.lit === 'm' ? .55 : .28; ctx.beginPath();
    lo.forEach(([x, y], j) => j ? ctx.lineTo(x, y) : ctx.moveTo(x, y)); [...hi].reverse().forEach(([x, y]) => ctx.lineTo(x, y)); ctx.closePath(); ctx.fill();
    ctx.globalAlpha = 1;
    // u = 0 is p = p_c
    if (range[0] < 0 && range[1] > 0) {
      ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'pc' ? 3 : 1.5; ctx.setLineDash([5, 4]);
      ctx.beginPath(); ctx.moveTo(X(0), box.t); ctx.lineTo(X(0), box.b); ctx.stroke(); ctx.setLineDash([]);
    }
    for (const k of ks) {
      ctx.strokeStyle = sizeColour(SIZES.indexOf(k.L)); ctx.lineWidth = state.lit === 'R' ? 3.4 : 2.2; ctx.lineJoin = 'round'; ctx.beginPath();
      for (let j = 0; j <= n; j++) { const u = range[0] + (range[1] - range[0]) * j / n, x = X(u), y = Y(k.at(state.c + u * k.L ** -state.a)); j ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }
      ctx.stroke();
    }
    sizeKey(ctx, ks.map(k => k.L), box.l + 12, box.t + 18);
  });

  // The map of the mismatch over the two settings (percolation only). Pale: the curves agree; ochre: they do not.
  let grid = null; const mapView = {};
  const mapGrid = () => {
    const key = `${simulation().seed}:${simulation().version}:${state.from}`;
    if (grid?.key === key) return grid;
    const ks = list(), m = new Float64Array(MAP.nc * MAP.na);
    for (let i = 0; i < MAP.nc; i++) for (let j = 0; j < MAP.na; j++) {
      const c = S.c[0] + (S.c[1] - S.c[0]) * (i + .5) / MAP.nc, a = S.a[0] + (S.a[1] - S.a[0]) * (j + .5) / MAP.na;
      m[i * MAP.na + j] = mismatch(ks, c, a, MAP.points);
    }
    return grid = {key, m};
  };
  const map = perc && canvasIn(mapBox, .99, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 10, t: 16, b: h - 36}, A = axes(ctx, box, {x0: S.c[0], x1: S.c[1], y0: S.a[0], y1: S.a[1]});
    const {m} = mapGrid(), lo = Math.log(.003), hi = Math.log(.06);
    const off = document.createElement('canvas'); off.width = MAP.nc; off.height = MAP.na;
    const octx = off.getContext('2d'), img = octx.createImageData(MAP.nc, MAP.na);
    for (let i = 0; i < MAP.nc; i++) for (let j = 0; j < MAP.na; j++) {
      const t = .05 + .62 * clamp((Math.log(m[i * MAP.na + j]) - lo) / (hi - lo), [0, 1]), q = 4 * ((MAP.na - 1 - j) * MAP.nc + i);
      for (let k = 0; k < 3; k++) img.data[q + k] = Math.round(WHITE[k] + (OCHRE[k] - WHITE[k]) * t);
      img.data[q + 3] = 255;
    }
    octx.putImageData(img, 0, 0);
    ctx.imageSmoothingEnabled = true; ctx.drawImage(off, box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const v of [.58, .59, .6, .61]) label(ctx, v.toFixed(2), A.X(v), box.b + 15, {align: 'center'});
    for (const v of [.5, .6, .7, .8, .9, 1]) label(ctx, v.toFixed(1), box.l - 6, A.Y(v) + 4, {align: 'right', colour: state.lit === 'nu' ? K[2] : MUTED});
    label(ctx, 'pc →', box.r, h - 4, {align: 'right', colour: K[3]});
    label(ctx, '1/ν', box.l - 6, box.t - 3, {colour: K[2], font: SERIF, size: 13.5, align: 'right', weight: state.lit === 'nu' ? '700' : ''});
    // the known values: a purple cross
    const kx = A.X(S.known.c), ky = A.Y(S.known.a), r = state.lit === 'pc' || state.lit === 'nu' ? 8 : 6;
    ctx.strokeStyle = K[3]; ctx.lineWidth = 2.2; ctx.beginPath(); ctx.moveTo(kx - r, ky - r); ctx.lineTo(kx + r, ky + r); ctx.moveTo(kx + r, ky - r); ctx.lineTo(kx - r, ky + r); ctx.stroke();
    // the least mismatch: a dark dot
    const best = fitOf(state.from);
    if (best) { ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(A.X(best.c), A.Y(best.a), 4, 0, 7); ctx.fill(); }
    // the sliders: a ring
    ctx.strokeStyle = INK; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(A.X(state.c), A.Y(state.a), 8, 0, 7); ctx.stroke();
    mapView.A = A;
  });

  const outs = readout(el.querySelector('.fig-out'), perc
    ? [['m', 'Mismatch <i class="k2">m</i>'], ['best', 'Least <i class="k2">m</i> at <i class="k4">p</i><sub>c</sub>, <i class="k3">1/ν</i> ='], ['n', 'Samples per size']]
    : [['m', 'Mismatch <i class="k2">m</i>']]);
  const report = () => {
    const m = mismatch(list(), state.c, state.a);
    outs.m.textContent = Number.isFinite(m) ? m.toFixed(4) : '—';
    if (perc) {
      const best = fitOf(state.from);
      outs.best.textContent = best ? `${best.c.toFixed(4)}, ${best.a.toFixed(3)}` : 'after the simulation';
      outs.n.textContent = samples().toLocaleString('en-US');
      el.dataset.state = finished() ? 'done' : 'running';
    }
  };
  let pendingBest = false;
  const update = () => {
    if (perc && pendingBest && finished()) {
      const b = fitOf(state.from);
      if (b) { pendingBest = false; put(b.c, b.a); return; }
    }
    report(); fig.redraw(); if (map) map.redraw();
  };

  const sa = slider(controls, {label: '<i class="k3">1/ν</i>', min: S.a[0], max: S.a[1], step: .001, value: state.a, format: v => v.toFixed(3), play: 6,
    oninput: v => { playing = false; pendingBest = false; state.a = v; update(); }});
  const sc = slider(controls, {label: '<i class="k4">p</i><sub>c</sub>', min: S.c[0], max: S.c[1], step: .0001, value: state.c, format: v => v.toFixed(4),
    oninput: v => { playing = false; pendingBest = false; state.c = v; update(); }});
  const put = (c, a) => {
    playing = false; pendingBest = false; state.t = 1; for (const s of [sa, sc]) s.dispatchEvent(new Event('playstop'));
    state.c = clamp(c, S.c); state.a = clamp(a, S.a); sc.setValue(state.c); sa.setValue(state.a); update();
  };
  let sizes = null;
  if (perc) {
    sizes = choice(controls, [[8, '<i>L</i> = 8 to 64'], [16, '<i>L</i> = 16 to 64']], 8, v => { state.from = Number(v); update(); }, 'Sizes used');
    // a click or a drag on the map moves both sliders
    const canvas = mapBox.querySelector('canvas');
    const pick = e => { if (!mapView.A) return; const r = canvas.getBoundingClientRect(); put(mapView.A.invX(e.clientX - r.left), mapView.A.invY(e.clientY - r.top)); };
    canvas.classList.add('collapse-pick');
    canvas.addEventListener('pointerdown', e => { canvas.setPointerCapture(e.pointerId); pick(e); });
    canvas.addEventListener('pointermove', e => { if (canvas.hasPointerCapture(e.pointerId)) pick(e); });
    attach(el, update);
  }

  // The warm-up turns 1/ν from 0 to its exact value once, when it first comes on the screen.
  // animate() also calls the tick when the figure comes back on the screen; it only moves while `playing`.
  let playing = false;
  const run = animate(el, dt => {
    if (!playing) return false;
    state.t = Math.min(1, state.t + dt / 3.2);
    const s = state.t * state.t * (3 - 2 * state.t);
    state.a = S.known.a * s; sa.setValue(Number(state.a.toFixed(3))); update();
    return playing = state.t < 1;
  });
  if (!perc) el.addEventListener('onscreen', () => { if (!state.t) { playing = true; run.start(); } });

  update();
  return {
    set(o) {
      if (o.from && sizes) { state.from = o.from; sizes.select(o.from); }
      if (o.known) put(S.known.c, S.known.a);
      else if (o.best) { const b = fitOf(state.from); if (b) put(b.c, b.a); else { pendingBest = true; update(); } }
      else if (o.a !== undefined || o.c !== undefined) put(o.c ?? state.c, o.a ?? state.a);
      else update();
    },
    highlight(key) { state.lit = key; fig.redraw(); if (map) map.redraw(); }
  };
}
