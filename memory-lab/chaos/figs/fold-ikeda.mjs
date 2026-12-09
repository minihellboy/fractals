// "Stretch and fold": the same recipe in another map. The Ikeda map turns each state about 0 by an angle that
// depends on its distance to 0, shrinks it by u and shifts it by 1. The figure plots 30,000 states of one run after
// 2,000 passes, and measures the largest Lyapunov exponent along the run.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {orbitPoints, lyapunov} from '../engine-fold.mjs';

const VIEW = {x0: -.6, x1: 1.9, y0: -2.3, y1: .95};
const POINTS = 30000;
const minus = s => String(s).replace(/-/g, '−');
export const exponent = u => lyapunov('ikeda', {u}, {steps: 30000, skip: 2000}).largest;

export function build(el, {u = .9} = {}) {
  const state = {u, lit: null};
  let run = null, lyap = 0, loopSize = 0;
  const compute = () => {
    run = orbitPoints('ikeda', {u: state.u}, [.1, .1], POINTS, 2000);
    lyap = exponent(state.u);
    const distinct = new Set();
    for (let i = run.count - 200; i < run.count; i++) distinct.add(`${run.xs[i].toFixed(5)},${run.ys[i].toFixed(5)}`);
    loopSize = distinct.size < 60 ? distinct.size : 0;
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), (VIEW.y1 - VIEW.y0) / (VIEW.x1 - VIEW.x0) * .92, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 8, t: 8, b: h - 24}, {X, Y} = axes(ctx, box, VIEW);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.beginPath(); ctx.moveTo(X(0), box.t); ctx.lineTo(X(0), box.b); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke();
    for (const v of [0, 1]) label(ctx, String(v), X(v), box.b + 16, {align: 'center'});
    for (const v of [-2, -1, 0]) label(ctx, minus(v), box.l - 6, Y(v) + 4, {align: 'right'});
    // a loop of a few states is drawn with large dots, a cloud with small ones
    ctx.fillStyle = K[0];
    if (loopSize) for (let i = run.count - 200; i < run.count; i++) { ctx.beginPath(); ctx.arc(X(run.xs[i]), Y(run.ys[i]), state.lit === 'x' ? 6 : 4.5, 0, 7); ctx.fill(); }
    else { ctx.globalAlpha = state.lit === 'x' ? .85 : .5; for (let i = 0; i < run.count; i++) ctx.fillRect(X(run.xs[i]) - .6, Y(run.ys[i]) - .6, 1.3, 1.3); ctx.globalAlpha = 1; }
    label(ctx, `u = ${state.u.toFixed(3)}`, box.l + 8, box.t + 16, {colour: state.lit === 'u' ? K[1] : MUTED, weight: state.lit === 'u' ? '600' : ''});
    label(ctx, `λ = ${minus(lyap.toFixed(2))}`, box.r - 8, box.t + 16, {align: 'right', colour: state.lit === 'lambda' ? K[2] : MUTED, weight: state.lit === 'lambda' ? '600' : ''});
    el.dataset.loop = loopSize ? String(loopSize) : '';
  });
  const outs = readout(el, [['lyap', 'Largest exponent <i class="k3">λ</i>'], ['area', 'Area per pass ×'], ['run', 'Long run']]);
  const report = () => {
    outs.lyap.textContent = minus(lyap.toFixed(2));
    outs.area.textContent = (state.u * state.u).toFixed(3);
    outs.run.textContent = loopSize ? `loop of ${loopSize}` : 'band (no short loop)';
  };
  const us = slider(el.querySelector('.fig-controls'), {label: '<i class="k2">u</i>', min: .5, max: .9, step: .005, value: state.u, play: 10, format: v => v.toFixed(3),
    oninput: v => { state.u = Math.round(v * 1000) / 1000; compute(); report(); fig.redraw(); }});
  report();
  return {
    set(o) { if (o.u !== undefined) { state.u = o.u; us.setValue(o.u); compute(); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
