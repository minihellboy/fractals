// "Avalanches", the sizes: a long seeded run of 100,000 grains on the 64 × 64 pile, computed in slices of a few
// milliseconds per frame. Purple: the histogram of the avalanche sizes in log bins (4 per factor 2), as a probability
// per size. Shaded: the sizes 10 … 1000 that enter the fit. Green: the least-squares line through them.
// The buttons choose what is counted: topplings, or different cells that toppled (as Bak, Tang and Wiesenfeld did).
import {canvasIn, animate, choice, readout, label, K, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {SIDE, RUN_GRAINS, FIT, createRun, logHistogram, fitSizes} from '../engine-sandpile.mjs';
import {int, minus} from './sandpile.mjs';

const BUDGET = 8, CHUNK = 500;
const sup = e => String(e).replace('-', '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);

export function build(el, {seed = 1, count = 'size'} = {}) {
  const caption = el.querySelector('figcaption');
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const state = {seed, count, lit: null, hist: null, fit: null};
  let run = null;

  const compute = () => {
    const values = state.count === 'size' ? run.sizes : run.areas;
    state.hist = logHistogram(values);
    const fit = state.hist.xs.length > 4 ? fitSizes(state.hist) : null;
    state.fit = fit && fit.bins >= 2 && Number.isFinite(fit.slope) ? fit : null;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 52, r: w - 14, t: 14, b: h - 40}, xs = [0, 5], ys = [-10, 0];
    const X = v => box.l + (Math.log10(v) - xs[0]) / (xs[1] - xs[0]) * (box.r - box.l);
    const Y = v => box.b - (Math.log10(v) - ys[0]) / (ys[1] - ys[0]) * (box.b - box.t);
    // the fitted range
    ctx.fillStyle = FAINT; ctx.fillRect(X(FIT.lo), box.t, X(FIT.hi) - X(FIT.lo), box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let e = xs[0]; e <= xs[1]; e++) { ctx.beginPath(); ctx.moveTo(X(10 ** e), box.t); ctx.lineTo(X(10 ** e), box.b); ctx.stroke(); label(ctx, `10${sup(e)}`, X(10 ** e), box.b + 16, {align: 'center', size: 11.5}); }
    for (let e = ys[0]; e <= ys[1]; e += 2) { ctx.beginPath(); ctx.moveTo(box.l, Y(10 ** e)); ctx.lineTo(box.r, Y(10 ** e)); ctx.stroke(); label(ctx, `10${sup(e)}`, box.l - 6, Y(10 ** e) + 4, {align: 'right', size: 11.5}); }
    label(ctx, state.count === 'size' ? 'size s = topplings in one avalanche →' : 'cells that toppled in one avalanche →', box.r, box.b + 32, {align: 'right'});
    label(ctx, 'P(s), share of avalanches per size', box.l + 8, box.t + 14, {colour: MUTED});
    label(ctx, 'fitted range', (X(FIT.lo) + X(FIT.hi)) / 2, box.b - 8, {align: 'center', colour: MUTED, size: 11});
    if (!state.hist) return;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    if (state.fit) {
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'tau' ? 3.6 : 2.2; ctx.beginPath();
      ctx.moveTo(X(1), Y(state.fit.at(1))); ctx.lineTo(X(1e5), Y(state.fit.at(1e5))); ctx.stroke();
    }
    ctx.fillStyle = K[3]; ctx.strokeStyle = PAPER; ctx.lineWidth = 1;
    state.hist.xs.forEach((x, k) => { ctx.beginPath(); ctx.arc(X(x), Y(state.hist.ys[k]), state.lit === 's' ? 5 : 3.8, 0, 7); ctx.fill(); ctx.stroke(); });
    ctx.restore();
    if (state.fit) label(ctx, `slope ${minus(state.fit.slope.toFixed(2))}`, X(300) + 10, Y(state.fit.at(300)) - 10, {colour: K[2], weight: 500});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [['size', 'Count topplings'], ['area', 'Count cells']], state.count, v => { state.count = v; compute(); report(); }, 'What is counted');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed++; restart(); });
  controls.append(again);
  const outs = readout(el, [['tau', 'Fitted slope, 10 ≤ <i class="k4">s</i> ≤ 1000'], ['n', 'Avalanches'], ['max', 'Largest']]);
  const report = () => {
    outs.tau.textContent = state.fit ? minus(state.fit.slope.toFixed(2)) : '…';
    outs.n.textContent = `${int(state.hist?.total || 0)} from ${int(run.sizes.length)} grains`;
    const values = state.count === 'size' ? run.sizes : run.areas;
    let m = 0; for (const v of values) if (v > m) m = v;
    outs.max.textContent = int(m);
    el.dataset.done = String(run.sizes.length >= RUN_GRAINS);
    el.dataset.seed = state.seed;
    fig.redraw();
  };

  let last = 0;
  const anim = animate(el, dt => {
    const jump = dt > 100, start = performance.now();
    while (run.sizes.length < RUN_GRAINS && (jump || performance.now() - start < BUDGET)) run.more(Math.min(CHUNK, RUN_GRAINS - run.sizes.length));
    const done = run.sizes.length >= RUN_GRAINS, now = performance.now();
    if (done || now - last > 150) { last = now; compute(); report(); }
    return !done;
  });
  function restart() { run = createRun(SIDE, state.seed); state.hist = null; state.fit = null; report(); anim.start(); }
  run = createRun(SIDE, state.seed).more(5000); compute(); report();
  el.addEventListener('onscreen', () => { if (run.sizes.length < RUN_GRAINS && !anim.running) anim.start(); });

  if (caption) el.append(caption);
  return {
    set(o) {
      if (o.count) { state.count = o.count; picks.select(o.count); }
      if (o.seed !== undefined && o.seed !== state.seed) { state.seed = o.seed; restart(); return; }
      compute(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
