// How the three estimates behave as the sample grows. For each size n, 24 samples with the seeds 1001 … 1024; each
// line joins the means of the 24 estimates, and the band around it is one standard deviation each side. The work
// runs a little in each frame while the figure is on the screen, so the lines grow from left to right.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, RED, SERIF} from '../../article.mjs';
import {study, SIZES} from '../engine-trial.mjs';
import {scale, frame, groupDigits} from './trial.mjs';

const done = new Map();          // α → the finished study, shared by every copy of the figure
const METHODS = [['histogram', RED, 'hist'], ['complementary', INK, 'ccdf'], ['mle', K[2], 'mle']];

export function build(el, {alpha = 2.5} = {}) {
  const state = {alpha, rows: [], it: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 14, t: 12, b: h - 34}, a = state.alpha;
    const X = scale(35, 150000, box.l, box.r, true), Y = scale(a - .85, a + .45, box.b, box.t, false);
    const ys = [-.8, -.6, -.4, -.2, 0, .2, .4].map(d => Math.round((a + d) * 10) / 10);
    frame(ctx, box, X, Y, {xs: [100, 1000, 10000, 100000], ys, xfmt: v => groupDigits(v), yfmt: v => v.toFixed(1), xlabel: 'sample size n  (log scale)'});
    label(ctx, 'estimate of α', box.l + 8, box.t + 15, {colour: MUTED});
    // the true exponent
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'alpha' ? 3.2 : 1.8; ctx.setLineDash([6, 5]);
    ctx.beginPath(); ctx.moveTo(box.l, Y(a)); ctx.lineTo(box.r, Y(a)); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, `true α = ${a.toFixed(1)}`, box.r - 6, Y(a) - 7, {align: 'right', colour: K[1], weight: 500});
    const rows = state.rows;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    for (const [key, colour, hl] of METHODS) {
      if (!rows.length) break;
      const lit = state.lit === hl;
      // the band: mean ± one standard deviation
      ctx.fillStyle = colour; ctx.globalAlpha = lit ? .22 : .12; ctx.beginPath();
      rows.forEach((r, i) => i ? ctx.lineTo(X(r.n), Y(r[key].mean + r[key].sd)) : ctx.moveTo(X(r.n), Y(r[key].mean + r[key].sd)));
      for (let i = rows.length - 1; i >= 0; i--) ctx.lineTo(X(rows[i].n), Y(rows[i][key].mean - rows[i][key].sd));
      ctx.closePath(); ctx.fill(); ctx.globalAlpha = 1;
      ctx.strokeStyle = colour; ctx.lineWidth = lit ? 3.4 : 2.1; ctx.beginPath();
      rows.forEach((r, i) => i ? ctx.lineTo(X(r.n), Y(r[key].mean)) : ctx.moveTo(X(r.n), Y(r[key].mean)));
      ctx.stroke();
      ctx.fillStyle = colour; for (const r of rows) { ctx.beginPath(); ctx.arc(X(r.n), Y(r[key].mean), 3, 0, 7); ctx.fill(); }
    }
    ctx.restore();
    if (rows.length < SIZES.length) label(ctx, `computing n = ${groupDigits(SIZES[rows.length])} …`, box.r - 6, box.b - 10, {align: 'right', colour: MUTED});
  });

  const outs = readout(el, [['histogram', '<span class="trial-swatch" style="--c: var(--trial-red)"></span>Histogram line'], ['complementary', '<span class="trial-swatch" style="--c: var(--ink)"></span>Line through <i>P</i>(<i>x</i>)'], ['mle', '<span class="trial-swatch" style="--c: var(--k3)"></span><i class="k3">α̂</i>']]);
  const report = () => {
    const r = state.rows.at(-1);
    for (const [key] of METHODS) { const d = key === 'mle' ? 3 : 2; outs[key].textContent = r ? `${r[key].mean.toFixed(d)} ± ${r[key].sd.toFixed(d)}` : '…'; }
    el.dataset.n = r ? r.n : 0;
    if (state.rows.length === SIZES.length) el.dataset.studied = String(state.alpha);
  };
  const heading = el.querySelector('.fig-readout');
  heading.insertAdjacentHTML('afterbegin', '<span class="trial-at">At the largest <i>n</i> so far, mean ± spread:</span>');

  const run = animate(el, dt => {
    if (!state.it) return false;
    const until = performance.now() + (dt > 1 ? 1e9 : 10);
    let step;
    do step = state.it.next(); while (!step.done && performance.now() < until);
    if (step.done) { done.set(state.alpha, step.value); state.it = null; }
    if (step.value.length !== state.rows.length || step.done) { state.rows = step.value.slice(); report(); fig.redraw(); }
    return !step.done;
  });
  const start = () => {
    delete el.dataset.studied;
    if (done.has(state.alpha)) { state.rows = done.get(state.alpha); state.it = null; report(); fig.redraw(); return; }
    state.rows = []; state.it = study(state.alpha); report(); fig.redraw(); run.start();
  };
  const picks = choice(el.querySelector('.fig-controls'), [[2, 'α = 2.0'], [2.5, '2.5'], [3, '3.0']], state.alpha, v => { state.alpha = Number(v); start(); }, 'True exponent α');
  state.it = study(state.alpha);
  report();

  return {
    set(o) { if (o.alpha !== undefined) { state.alpha = o.alpha; picks.select(o.alpha); start(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
