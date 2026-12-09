// "A walk hits a wall": how long a fair walk takes. 2,000 walks from the start k (walls 0 and N = 48), run a few
// dozen per frame; the histogram of their stopping times T fills while the figure is on the screen. Blue bars: the
// sample. Blue dashed line: its mean. Green line: the exact mean k(N − k). The axis is the same for every k, 0 to
// 4,800 steps; longer walks, if any, go into the last bar.
import {canvasIn, animate, slider, choice, readout, label, K, MUTED, SERIF} from '../../article.mjs';
import {durationStudy, durationExact, DURATIONS} from '../engine-ruin.mjs';
import {grid, group, newButton} from './ruin.mjs';

const TMAX = 4800, WIDTH = 80, BINS = TMAX / WIDTH;

export function build(el, {k = DURATIONS.k, seed = DURATIONS.seed} = {}) {
  const {N, p, count} = DURATIONS;
  const state = {k, seed, log: false, lit: null, it: null, sum: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  let outs = null;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 42, r: w - 14, t: 14, b: h - 30}, lit = state.lit, s = state.sum;
    const bins = new Array(BINS).fill(0);
    if (s) for (const t of s.steps) bins[Math.min(BINS - 1, Math.floor(t / WIDTH))]++;
    const top = Math.max(40, ...bins) * 1.1, ystep = [20, 50, 100, 200].find(v => top / v <= 5) || 500;
    const X = t => box.l + t / TMAX * (box.r - box.l);
    // a linear count, or a log count from 0.5 (a bar of one walk is visible) to 2·top
    const lo = Math.log10(.5), hi = Math.log10(top * 2);
    const Y = state.log ? c => box.b - (Math.log10(Math.max(.5, c)) - lo) / (hi - lo) * (box.b - box.t) : c => box.b - c / top * (box.b - box.t);
    const ys = []; if (state.log) for (let c = 1; c <= top * 2; c *= 10) ys.push(c); else for (let c = 0; c <= top; c += ystep) ys.push(c);
    grid(ctx, box, Y, ys);
    for (let t = 0; t <= TMAX; t += w < 560 ? 1600 : 800) label(ctx, group(t), X(t), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'steps until a wall, T →', box.r, box.b + 27, {align: 'right', size: 11});
    label(ctx, 'walks', box.l + 6, box.t + 14, {size: 11});
    // the bars
    ctx.fillStyle = K[0]; ctx.globalAlpha = lit === 'k' ? .9 : .7;
    bins.forEach((c, i) => { if (c) ctx.fillRect(X(i * WIDTH) + .5, Y(c), X(WIDTH) - X(0) - 1, box.b - Y(c)); });
    ctx.globalAlpha = 1;
    // the exact mean and the mean of the sample
    const D = durationExact(state.k, N, p);
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'D' ? 3.6 : 2.4; ctx.beginPath(); ctx.moveTo(X(D), box.t); ctx.lineTo(X(D), box.b); ctx.stroke();
    label(ctx, `k(N − k) = ${group(D)}`, X(D) + 6, box.t + 30, {colour: K[2], font: SERIF, size: 14});
    if (s) {
      ctx.strokeStyle = K[0]; ctx.lineWidth = 1.6; ctx.setLineDash([5, 4]); ctx.beginPath(); ctx.moveTo(X(s.mean), box.t + 40); ctx.lineTo(X(s.mean), box.b); ctx.stroke(); ctx.setLineDash([]);
      label(ctx, `sample mean ${group(Math.round(s.mean))}`, X(Math.max(s.mean, D)) + 6, box.t + 50, {colour: K[0], size: 11.5});
      // the longest walk
      const lx = X(Math.min(TMAX, s.longest));
      ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(lx, box.b - 4, lit === 'T' ? 5.5 : 4, 0, 7); ctx.fill();
      const lb = bins[Math.min(BINS - 1, Math.floor(s.longest / WIDTH))], flipL = lx + 28 > box.r;
      label(ctx, 'longest', flipL ? box.r - 2 : lx, Math.min(box.b - 12, Y(lb) - 6), {align: flipL ? 'right' : 'center', colour: K[3], size: 11});
    }
    if (s && s.count < count) label(ctx, `${group(s.count)} of ${group(count)} walks …`, box.r - 8, box.t + 14, {align: 'right', colour: MUTED, size: 11.5});
  });

  outs = readout(el, [['mean', 'Mean of the sample'], ['exact', 'Exact <i class="k1">k</i>(<i class="k4">N</i> − <i class="k1">k</i>)'], ['longest', 'Longest walk']]);
  const report = () => {
    const s = state.sum;
    outs.mean.textContent = s ? s.mean.toFixed(1) : '…';
    outs.exact.textContent = group(durationExact(state.k, N, p));
    outs.longest.textContent = s ? group(s.longest) : '…';
    el.dataset.done = String(!!s && s.count === count);
  };
  const run = animate(el, dt => {
    if (!state.it) return false;
    const until = performance.now() + (dt > 1 ? 1e9 : 6);
    let step;
    do step = state.it.next(); while (!step.done && performance.now() < until && dt > 1);
    state.sum = step.value;
    if (step.done) state.it = null;
    report(); fig.redraw();
    return !step.done;
  });
  const restart = () => { state.it = durationStudy(state.k, N, p, count, state.seed, 40); state.sum = state.it.next().value; report(); fig.redraw(); run.start(); };
  const controls = el.querySelector('.fig-controls');
  const kSlider = slider(controls, {label: 'Start <i class="k1">k</i>', min: 1, max: N - 1, step: 1, value: state.k, oninput: v => { state.k = v; restart(); }});
  const scalePicks = choice(controls, [['lin', 'count'], ['log', 'log count']], 'lin', v => { state.log = v === 'log'; fig.redraw(); }, 'Scale of the count');
  newButton(controls, '↻ New sample', () => { state.seed++; restart(); });
  const cap = el.querySelector('figcaption'); if (cap) el.append(cap);
  state.it = durationStudy(state.k, N, p, count, state.seed, 40); state.sum = state.it.next().value; report(); fig.redraw();
  el.addEventListener('onscreen', () => { if (state.it) run.start(); });

  return {
    set(o) { if (o.log !== undefined) { state.log = o.log; scalePicks.select(o.log ? 'log' : 'lin'); if (o.k === undefined) { fig.redraw(); return; } } if (o.k !== undefined) { state.k = o.k; kSlider.setValue(o.k); state.seed = o.seed ?? DURATIONS.seed; } else if (o.seed !== undefined) state.seed = o.seed; restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
