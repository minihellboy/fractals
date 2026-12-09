// "A fitted slope is not the exponent": the exact steps of the model (no randomness) and the least-squares line that
// a program fits to them on log–log axes, over the ranks 1 … 10^W. Green: the curve of slope close to −a. Ochre,
// dashed: the fitted line, an estimate of −a. The error of the estimate shrinks only like 1/W.
import {canvasIn, slider, choice, readout, K, INK} from '../../article.mjs';
import {envelope, modelSteps, modelFit, logRanks, stepValue} from '../engine-zipf.mjs';
import {logAxes, minus, symbol} from './zipf-plot.mjs';

const TYPISTS = {2: 1 / 3, 5: .2, 26: .18}, X1 = 7;

export function build(el, {M = 2, W = 2} = {}) {
  const caption = el.querySelector('figcaption');
  const state = {M, W, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const fitNow = () => { const q = TYPISTS[state.M], rMax = Math.round(10 ** state.W); return {q, rMax, e: envelope(state.M, q), fit: modelFit(state.M, q, rMax)}; };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {q, rMax, e, fit} = fitNow(), {M} = state, lit = state.lit;
    const y1 = Math.log10(q / M) + .9, y0 = Math.log10(e.at(10 ** X1)) - .6;
    const box = {l: 50, r: w - 14, t: 10, b: h - 38};
    const {X, Y} = logAxes(ctx, box, {x0: 0, x1: X1, y0, y1, yName: 'probability of one word', litX: lit === 'r'});
    // the window of the fit
    ctx.fillStyle = 'rgba(161, 76, 35, .07)'; ctx.fillRect(box.l, box.t, X(rMax) - box.l, box.b - box.t);
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // the curve of slope close to −a
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'a' ? 3.4 : 2; ctx.beginPath();
    for (let i = 0; i <= 200; i++) { const r = 10 ** (X1 * i / 200); i ? ctx.lineTo(X(r), Y(e.at(r))) : ctx.moveTo(X(r), Y(e.at(r))); }
    ctx.stroke();
    // the steps: dark inside the window, faint outside
    ctx.lineWidth = 2.2; ctx.lineCap = 'round';
    for (const s of modelSteps(M, q, 10 ** X1)) {
      ctx.strokeStyle = s.from > rMax ? '#b9b8b0' : INK;
      ctx.beginPath(); ctx.moveTo(X(s.from), Y(s.p)); ctx.lineTo(X(Math.min(s.to, 10 ** X1)), Y(s.p)); ctx.stroke();
    }
    // the points that the fit uses, and the fitted line
    ctx.fillStyle = K[1];
    const steps = modelSteps(M, q, rMax).map(s => ({from: s.from, to: s.to, count: s.p}));
    for (const r of logRanks(rMax)) { ctx.beginPath(); ctx.arc(X(r), Y(stepValue(steps, r).count), 2.2, 0, 7); ctx.fill(); }
    ctx.strokeStyle = K[1]; ctx.lineWidth = lit === 'a' ? 2.6 : 2; ctx.setLineDash([7, 5]); ctx.beginPath();
    ctx.moveTo(X(1), Y(10 ** fit.intercept)); ctx.lineTo(X(10 ** X1), Y(10 ** (fit.intercept + fit.slope * X1))); ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
    symbol(ctx, `fitted slope ${minus(fit.slope.toFixed(3))}`, box.r - 10, box.t + 18, K[1], {align: 'right', size: 14});
    symbol(ctx, `−a = ${minus((-e.a).toFixed(3))}`, box.r - 10, box.t + 38, K[2], {align: 'right', size: 14});
  });

  const outs = readout(el, [['s', 'Fitted slope'], ['a', '−<i class="k3">a</i>'], ['err', 'Error']]);
  const report = () => {
    const {e, fit} = fitNow();
    outs.s.textContent = minus(fit.slope.toFixed(3)); outs.a.textContent = minus((-e.a).toFixed(3)); outs.err.textContent = Math.abs(fit.slope + e.a).toFixed(3);
    fig.redraw();
  };
  const controls = el.querySelector('.fig-controls');
  const ws = slider(controls, {label: 'Decades of rank, <i>W</i>', min: 1, max: X1, step: .1, value: state.W, format: v => `${v.toFixed(1)}  (ranks 1 to ${Math.round(10 ** v).toLocaleString('en-US')})`, play: 8, oninput: v => { state.W = v; report(); }});
  const picks = choice(controls, [[2, '<i>M</i> = 2, <i>q</i> = 1/3'], [5, '5, 0.2'], [26, '26, 0.18']], state.M, v => { state.M = Number(v); report(); }, 'Typist');
  report();
  if (caption) el.append(caption);
  return {
    set(o) { if (o.M !== undefined) { state.M = o.M; picks.select(o.M); } if (o.W !== undefined) { state.W = o.W; ws.setValue(o.W); } report(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
