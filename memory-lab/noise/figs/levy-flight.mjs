// A Lévy flight: a walker in the plane takes steps in random directions with lengths L, P(L > r) = r^(−α) for r ≥ 1.
// The path is drawn step by step while the figure is on the screen, scaled to fit. The longest step is purple. The
// same seed gives the same directions for every α, so moving α changes only the lengths.
import {canvasIn, animate, slider, readout, label, K, MUTED, LINE, PAPER} from '../../article.mjs';
import {flight, bounds} from '../engine-levy.mjs';
import {button, groupDigits} from './levy.mjs';

export const STEPS = [100, 300, 1000, 3000, 10000];
const SECONDS = 2.5;

export function build(el, {alpha = 1.5, steps = 3000, seed = 1} = {}) {
  const state = {alpha, steps, seed, path: null, box: null, shown: 0, t: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const compute = () => { state.path = flight(state.steps, state.alpha, state.seed); state.box = bounds(state.path.xs, state.path.ys); };
  compute();

  const fig = canvasIn(el.querySelector('.fig-canvas'), 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {xs, ys, at} = state.path, {cx, cy, half} = state.box, k = (Math.min(w, h) / 2 - 10) / half;
    const X = x => w / 2 + (x - cx) * k, Y = y => h / 2 - (y - cy) * k;
    // a bar of 1 step length, and of 100 when that is visible
    const unit = 10 ** Math.max(0, Math.floor(Math.log10(half / 2)));
    ctx.strokeStyle = MUTED; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(12, h - 12); ctx.lineTo(12 + unit * k, h - 12); ctx.stroke();
    label(ctx, `length ${groupDigits(unit)}`, 12, h - 18, {size: 11});
    const n = state.shown;
    ctx.strokeStyle = K[0]; ctx.globalAlpha = .75; ctx.lineWidth = state.lit === 'path' ? 1.6 : .9; ctx.beginPath();
    ctx.moveTo(X(xs[0]), Y(ys[0]));
    for (let i = 1; i <= n; i++) ctx.lineTo(X(xs[i]), Y(ys[i]));
    ctx.stroke(); ctx.globalAlpha = 1;
    if (n > at) {
      ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'longest' ? 4.5 : 3; ctx.beginPath();
      ctx.moveTo(X(xs[at]), Y(ys[at])); ctx.lineTo(X(xs[at + 1]), Y(ys[at + 1])); ctx.stroke();
    }
    // the start and the walker
    ctx.strokeStyle = LINE; ctx.fillStyle = PAPER; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.arc(X(0), Y(0), 4.5, 0, 7); ctx.fill(); ctx.strokeStyle = K[0]; ctx.stroke();
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(xs[n]), Y(ys[n]), 4, 0, 7); ctx.fill();
    label(ctx, `α = ${state.alpha.toFixed(1)}`, w - 10, 16, {align: 'right', colour: state.lit === 'alpha' ? K[1] : MUTED, size: state.lit === 'alpha' ? 13.5 : 11.5, weight: state.lit === 'alpha' ? 700 : 500});
  });

  const controls = el.querySelector('.fig-controls');
  const aSlider = slider(controls, {label: 'Tail exponent <i class="k2">α</i>', min: .5, max: 2.5, step: .1, value: state.alpha, play: 8,
    format: v => v.toFixed(1), oninput: v => { state.alpha = Math.round(v * 10) / 10; update(false); }});
  const index = v => STEPS.reduce((b, m, i) => Math.abs(Math.log(m / v)) < Math.abs(Math.log(STEPS[b] / v)) ? i : b, 0);
  const nSlider = slider(controls, {label: 'Steps <i>N</i>', min: 0, max: STEPS.length - 1, step: 1, value: index(state.steps),
    format: v => groupDigits(STEPS[v]), oninput: v => { state.steps = STEPS[v]; update(true); }});
  button(controls, '↻ New sample', () => { state.seed += 1; update(true); });
  const outs = readout(el, [['longest', '<span class="k4">Longest step</span>'], ['total', 'Distance walked'], ['share', '<span class="k4">Its share</span>']]);
  const report = () => {
    const p = state.path;
    outs.longest.textContent = p.longest < 1e5 ? p.longest.toFixed(1) : p.longest.toExponential(2);
    outs.total.textContent = p.total < 1e7 ? groupDigits(Math.round(p.total)) : p.total.toExponential(2);
    outs.share.textContent = `${(100 * p.share).toFixed(1)} %`;
    Object.assign(el.dataset, {alpha: state.alpha, steps: state.steps, seed: state.seed});
  };

  const run = animate(el, dt => {
    state.t += dt;
    state.shown = Math.min(state.steps, Math.ceil(state.steps * state.t / SECONDS));
    fig.redraw();
    return state.shown < state.steps;
  });
  // a new path is drawn again from its start; a new α redraws the whole path at once
  const update = again => { compute(); report(); if (again) { state.t = 0; state.shown = 0; run.start(); } else { state.shown = state.steps; state.t = SECONDS; } fig.redraw(); };
  report();

  return {
    set(o) {
      if (o.alpha !== undefined) { state.alpha = o.alpha; aSlider.setValue(o.alpha); }
      if (o.steps !== undefined) { state.steps = o.steps; nSlider.setValue(index(o.steps)); }
      if (o.seed !== undefined) state.seed = o.seed;
      update(o.steps !== undefined || o.seed !== undefined);
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
