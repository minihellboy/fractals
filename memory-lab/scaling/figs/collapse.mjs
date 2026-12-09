// The spanning probability R_L(p) of site percolation for L = 8, 16, 32, 64, from the simulation of Newman and Ziff.
// This module also keeps the one simulation of the page: the figures of the chapter share it. It runs a few
// samples of every size per frame while one of its figures is on the screen.
import {canvasIn, readout, axes, label, isVisible, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {reducedMotion} from '../../book.mjs';
import {P_C, SIZES, P_RANGE, TRIALS, createSpanRun, curveOf, bestFit, valuesAt} from '../engine-collapse.mjs';

// ---- The shared simulation ----
export const FIRST_SEED = 2026, START = 300, BATCH = 25;
const figures = new Set(), listeners = new Set();
let sim = null, looping = false;
const make = seed => { const s = {seed, runs: SIZES.map(L => createSpanRun(L, seed + L)), version: 0, fits: {}, cache: null}; for (const r of s.runs) r.step(START); return s; };
export const finished = (s = simulation()) => s.runs.every(r => r.trials >= TRIALS);
export function simulation() { return sim ??= make(FIRST_SEED); }
// The curves R_L(p) of the samples so far, remade only when there are new samples.
export function curves(s = simulation()) {
  if (!s.cache || s.cache.version !== s.version) s.cache = {version: s.version, all: s.runs.map(curveOf)};
  return s.cache.all;
}
// The best fit of the finished simulation, for the sizes from `from` on.
export function fitOf(from, s = simulation()) { return finished(s) ? s.fits[from] ??= bestFit(curves(s).filter(k => k.L >= from)) : null; }
export const samples = (s = simulation()) => s.runs[0].trials;
const notify = () => listeners.forEach(fn => fn());
function pump() {
  if (looping || finished()) return;
  looping = true;
  let shown = performance.now();
  const slice = () => {
    if (![...figures].some(isVisible)) { looping = false; return; }
    const s = simulation(), begin = performance.now();
    while (performance.now() - begin < 9 && !finished(s)) for (const r of s.runs) r.step(Math.min(BATCH, TRIALS - r.trials));
    s.version++;
    const done = finished(s), now = performance.now();
    if (done || (!reducedMotion && now - shown > 180)) { notify(); shown = now; }
    if (done) { looping = false; return; }
    requestAnimationFrame(slice);
  };
  requestAnimationFrame(slice);
}
// A figure that uses the simulation: it is told of new samples, and it keeps the simulation running while visible.
export function attach(el, onUpdate) { simulation(); figures.add(el); listeners.add(onUpdate); el.addEventListener('onscreen', pump); }
export function newSamples() { sim = make(simulation().seed + 1000); notify(); pump(); }

// ---- The figure ----
const BLUE = [49, 94, 180], WHITE = [255, 254, 250], SHADE = [.38, .58, .8, 1];
export const sizeColour = i => `rgb(${BLUE.map((c, k) => Math.round(WHITE[k] + (c - WHITE[k]) * SHADE[i])).join(',')})`;
export function sizeKey(ctx, list, x, y) {
  list.forEach((L, i) => {
    const yy = y + 17 * i, j = SIZES.indexOf(L);
    ctx.strokeStyle = sizeColour(j); ctx.lineWidth = 2.6; ctx.beginPath(); ctx.moveTo(x, yy - 4); ctx.lineTo(x + 18, yy - 4); ctx.stroke();
    label(ctx, `L = ${L}`, x + 24, yy, {colour: INK});
  });
}

export function build(el) {
  const state = {lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div><div class="fig-controls"></div><div class="fig-out"></div>');
  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 12, t: 12, b: h - 36}, {X, Y} = axes(ctx, box, {x0: P_RANGE[0], x1: P_RANGE[1], y0: 0, y1: 1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const v of [0, .5, 1]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, v === .5 ? '½' : String(v), box.l - 6, Y(v) + 4, {align: 'right'}); }
    const litP = state.lit === 'p';
    if (litP) { ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke(); ctx.lineWidth = 1; }
    for (const v of [.4, .5, .6, .7, .8]) label(ctx, v.toFixed(1), X(v), box.b + 15, {align: v === .8 ? 'right' : v === .4 ? 'left' : 'center', colour: litP ? K[1] : MUTED});
    label(ctx, 'p →', box.r, h - 4, {align: 'right', colour: K[1], font: SERIF, size: 14, weight: litP ? '600' : ''});
    // the threshold
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'pc' ? 3 : 1.5; ctx.setLineDash([5, 4]);
    ctx.beginPath(); ctx.moveTo(X(P_C), box.t); ctx.lineTo(X(P_C), box.b); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, 'pc = 0.5927', X(P_C) + 6, box.b - 8, {colour: K[3]});
    const all = curves(), n = Math.max(2, Math.round(box.r - box.l));
    all.forEach((k, i) => {
      ctx.strokeStyle = sizeColour(i); ctx.lineWidth = state.lit === 'R' ? 3.4 : 2.2; ctx.lineJoin = 'round'; ctx.beginPath();
      for (let j = 0; j <= n; j++) { const p = P_RANGE[0] + (P_RANGE[1] - P_RANGE[0]) * j / n; j ? ctx.lineTo(X(p), Y(k.at(p))) : ctx.moveTo(X(p), Y(k.at(p))); }
      ctx.stroke();
    });
    sizeKey(ctx, SIZES, box.l + 12, box.t + 18);
  });
  const outs = readout(el.querySelector('.fig-out'), [['n', 'Samples per size'], ['at', '<i class="k1">R</i><sub><i>L</i></sub>(<i class="k4">p</i><sub>c</sub>)']]);
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New samples'});
  again.addEventListener('click', newSamples);
  el.querySelector('.fig-controls').append(again);
  const update = () => {
    outs.n.textContent = samples().toLocaleString('en-US');
    outs.at.textContent = valuesAt(curves(), P_C).map(v => v.toFixed(3)).join(', ');
    el.dataset.state = finished() ? 'done' : 'running';
    fig.redraw();
  };
  attach(el, update);
  update();
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
