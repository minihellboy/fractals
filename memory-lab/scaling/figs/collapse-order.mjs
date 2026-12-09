// The method of Newman and Ziff, one sample at a time. Left: a 32 × 32 grid whose cells open one by one in a random
// order; union–find joins each new cell to its open neighbours. Right: whether this grid spans, against the share
// n/N of open cells. One sample is a step from 0 to 1 at its threshold n*; the average of the steps of all samples
// so far is the share R_n of grids that span with n open cells.
import {canvasIn, animate, slider, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {shuffledOrder, clustersAfter, firstSpan} from '../engine-collapse.mjs';
import {paintGrid} from './collapse-grid.mjs';

const L = 32, N = L * L, RATE = N / 4, FIRST = 7001;   // cells per second while the sample runs

export function build(el, {} = {}) {
  const state = {seed: FIRST, n: 0, t: 0, lit: null, stars: []};
  let order = shuffledOrder(L, state.seed), star = firstSpan(L, order), clusters = clustersAfter(L, order, 0);
  state.stars.push(star);
  el.insertAdjacentHTML('afterbegin', `<div class="collapse-panels"><div class="fig-canvas collapse-square"></div><div class="fig-canvas"></div></div><div class="fig-controls"></div><div class="fig-out"></div>`);
  const [gridBox, plotBox] = el.querySelectorAll('.fig-canvas'), controls = el.querySelector('.fig-controls');

  const grid = canvasIn(gridBox, 1, (ctx, w) => paintGrid(ctx, L, clusters.kind, 0, 0, w));
  let plotBoxGeom = null;
  const plot = canvasIn(plotBox, .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 12, t: 14, b: h - 36}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: 1});
    plotBoxGeom = box;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const v of [0, 1]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); }
    label(ctx, 'no', box.l - 6, Y(0) + 4, {align: 'right'}); label(ctx, 'yes', box.l - 6, Y(1) + 4, {align: 'right'});
    for (const v of [0, .25, .5, .75, 1]) label(ctx, String(v), X(v), box.b + 15, {align: v === 1 ? 'right' : v === 0 ? 'left' : 'center'});
    label(ctx, 'share of open cells n/N →', box.r, h - 4, {align: 'right'});
    // every earlier sample: a faint step at its threshold
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (const s of state.stars.slice(0, -1)) { ctx.beginPath(); ctx.moveTo(X(0), Y(0)); ctx.lineTo(X(s / N), Y(0)); ctx.lineTo(X(s / N), Y(1)); ctx.lineTo(X(1), Y(1)); ctx.stroke(); }
    // the average of the steps: the share of samples that span with n open cells
    if (state.stars.length > 1) {
      const sorted = [...state.stars].sort((a, b) => a - b), k = sorted.length;
      ctx.strokeStyle = K[0]; ctx.globalAlpha = .55; ctx.lineWidth = state.lit === 'R' ? 4 : 2.5; ctx.beginPath(); ctx.moveTo(X(0), Y(0));
      sorted.forEach((s, i) => { ctx.lineTo(X(s / N), Y(i / k)); ctx.lineTo(X(s / N), Y((i + 1) / k)); });
      ctx.lineTo(X(1), Y(1)); ctx.stroke(); ctx.globalAlpha = 1;
      label(ctx, w < 340 ? `average (${k})` : `share of ${k} samples that span`, X(.02), Y(.72), {colour: K[0]});
    }
    // this sample, as far as it has run
    const m = state.n / N;
    ctx.strokeStyle = K[0]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(X(0), Y(0));
    if (state.n < star) ctx.lineTo(X(m), Y(0)); else { ctx.lineTo(X(star / N), Y(0)); ctx.lineTo(X(star / N), Y(1)); ctx.lineTo(X(m), Y(1)); }
    ctx.stroke();
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'n' ? 3 : 1.5; ctx.beginPath(); ctx.moveTo(X(m), box.t); ctx.lineTo(X(m), box.b); ctx.stroke();
    label(ctx, 'n', X(m) > box.r - 18 ? X(m) - 5 : X(m) + 4, box.b - 8, {align: X(m) > box.r - 18 ? 'right' : 'left', colour: K[1], font: SERIF, size: 14});
    if (state.n >= star) {
      ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(star / N), Y(1), state.lit === 'star' ? 7 : 5, 0, 7); ctx.fill();
      label(ctx, 'n*', X(star / N) - 6, Y(1) + 18, {colour: K[3], font: SERIF, size: 14, align: 'right'});
    }
  });

  const outs = readout(el.querySelector('.fig-out'), [['n', 'Open <i class="k2">n</i>'], ['spans', 'Spans'], ['star', 'First spans at <i class="k4">n*</i> =']]);
  const show = () => {
    clusters = clustersAfter(L, order, state.n);
    outs.n.textContent = `${state.n} of ${N} = ${(state.n / N).toFixed(3)}`;
    outs.spans.textContent = clusters.spans ? 'yes' : 'no';
    outs.star.textContent = state.n >= star ? `${star} (${(star / N).toFixed(3)})` : 'not yet';
    el.dataset.n = String(state.n); el.dataset.star = String(star); el.dataset.samples = String(state.stars.length);
    grid.redraw(); plot.redraw();
  };
  const cells = slider(controls, {label: 'Open cells <i class="k2">n</i>', min: 0, max: N, step: 1, value: 0, format: v => String(v),
    oninput: v => { playing = false; state.n = v; show(); }});

  // one sample runs from n = 0 up to its threshold, and stops there
  // animate() also calls the tick when the figure comes back on the screen; it only moves while `playing`.
  let playing = false;
  const run = animate(el, dt => {
    if (!playing) return false;
    state.t += dt * RATE;
    state.n = Math.min(star, Math.floor(state.t)); cells.setValue(state.n); show();
    return playing = state.n < star;
  });
  const next = () => { state.seed++; order = shuffledOrder(L, state.seed); star = firstSpan(L, order); state.stars.push(star); };
  const restart = () => { state.t = 0; state.n = 0; cells.setValue(0); show(); playing = true; run.start(); };

  const group = document.createElement('div'); group.className = 'fig-buttons'; group.setAttribute('role', 'group'); group.setAttribute('aria-label', 'Samples');
  const button = (text, act) => { const b = Object.assign(document.createElement('button'), {type: 'button', innerHTML: text}); b.addEventListener('click', act); group.append(b); return b; };
  button('↻ Next sample', () => { next(); restart(); });
  button('+ 50 samples', () => { for (let i = 0; i < 50; i++) next(); playing = false; state.n = star; cells.setValue(star); show(); });
  controls.append(group);

  // click or drag on the plot to scrub n directly
  plot.canvas.classList.add('draggable');
  const scrub = e => {
    if (!plotBoxGeom) return;
    const rect = plot.canvas.getBoundingClientRect(), u = Math.max(0, Math.min(1, (e.clientX - rect.left - plotBoxGeom.l) / (plotBoxGeom.r - plotBoxGeom.l)));
    playing = false; state.n = Math.round(u * N); state.t = state.n; cells.setValue(state.n); show();
  };
  plot.canvas.addEventListener('pointerdown', e => { plot.canvas.setPointerCapture(e.pointerId); scrub(e); });
  plot.canvas.addEventListener('pointermove', e => { if (plot.canvas.hasPointerCapture(e.pointerId)) scrub(e); });

  show();
  el.addEventListener('onscreen', () => { if (!state.t) { playing = true; run.start(); } });
  return {
    set(o) { if (o.n !== undefined) { const n = o.n === 'star' ? star : o.n; playing = false; state.n = n; state.t = n; cells.setValue(n); show(); } },
    highlight(key) { state.lit = key; plot.redraw(); }
  };
}
