// Level sets of the spectrum of a measure on sequences of two digits (chances p and 1 − p). Over the value α: the
// Hausdorff dimension of the set of points where the spectrum at the parameter θ is α. For θ → 0 it is the classical
// hill f; for θ → 1 the right half is flat at 1; in between the right half lies on the straight line between the two.
// The axis of the values is fixed (0 to 3.7), so the chance p changes the width of the hill and not only its numbers.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../../../article.mjs';
import {bernoulli, levelDim} from '../engine.mjs';

export function build(el, {theta = .5, p = .8} = {}) {
  const state = {theta, p, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const compact = w < 480, M = bernoulli(state.p), B = {l: 40, r: w - 14, t: 14, b: h - 38};
    // one fixed axis for every chance p: the hill gets wider when the chances get more unequal
    const A = axes(ctx, B, {x0: 0, x1: 3.7, y0: 0, y1: 1.08}), half = A.X(M.gmax) - A.X(M.mean), narrow = half < 60;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (const y of [0, .5, 1]) { label(ctx, String(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11}); if (y) { ctx.beginPath(); ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); ctx.stroke(); } }
    for (const x of [0, 1, 2, 3]) { ctx.beginPath(); ctx.moveTo(A.X(x), B.b); ctx.lineTo(A.X(x), B.b + 3); ctx.stroke(); }
    ctx.strokeStyle = MUTED;
    for (const [x, text, align, shift] of [[M.gmin, M.gmin.toFixed(2), narrow ? 'right' : 'center', narrow ? -4 : 0], [M.mean, 'α₀', 'center', 0], [M.gmax, M.gmax.toFixed(2), narrow ? 'left' : 'center', narrow ? 4 : 0]]) {
      ctx.beginPath(); ctx.moveTo(A.X(x), B.b); ctx.lineTo(A.X(x), B.b + 6); ctx.stroke();
      label(ctx, text, A.X(x) + shift, B.b + 18, {align, size: x === M.mean ? 13 : 11});
    }
    ctx.strokeStyle = LINE;
    label(ctx, 'value α of the spectrum →', (B.l + B.r) / 2, B.b + 32, {align: 'center', size: 11.5});
    label(ctx, compact ? 'dimension' : 'dimension of the set of points', B.l + 6, B.t + 15, {size: 11.5});
    const curve = (t, from = M.gmin) => { ctx.beginPath(); for (let i = 0; i <= 240; i++) { const a = from + (M.gmax - from) * i / 240; i ? ctx.lineTo(A.X(a), A.Y(levelDim(M, t, a))) : ctx.moveTo(A.X(a), A.Y(levelDim(M, t, a))); } ctx.stroke(); };
    // the two known cases
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2; curve(0, M.mean); curve(1, M.mean); ctx.setLineDash([]);
    // the level sets at the parameter θ
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'curve' ? 4 : 2.6; curve(state.theta);
    // the largest value: the dimension θ
    ctx.strokeStyle = K[2]; ctx.lineWidth = 1.2; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(B.l, A.Y(state.theta)); ctx.lineTo(A.X(M.gmax), A.Y(state.theta)); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(A.X(M.gmax), A.Y(state.theta), 5.5, 0, 7); ctx.fill();
    label(ctx, 'θ', B.l + 6, A.Y(state.theta) - 6, {colour: K[2], font: SERIF, size: 15});
    if (!compact && half > 140) {
      const x = M.mean + (M.gmax - M.mean) * .62;
      if (state.theta < .86) label(ctx, 'θ → 1: Anttila and Suomala', A.X(x), A.Y(1) - 6, {align: 'center', size: 11});
      if (state.theta > .14) label(ctx, 'θ → 0: classical', A.X(M.mean + (M.gmax - M.mean) * .62) - 14, A.Y(levelDim(M, 0, M.mean + (M.gmax - M.mean) * .62)) + 4, {align: 'right', size: 11});
    }
  });

  const outs = readout(el, [['mean', 'Typical value <i>α</i><sub>0</sub> ='], ['top', 'Largest value ='], ['dim', 'Dimension at the largest value =']]);
  const report = () => { const M = bernoulli(state.p); outs.mean.textContent = M.mean.toFixed(3); outs.top.textContent = M.gmax.toFixed(3); outs.dim.textContent = state.theta.toFixed(2); };
  const controls = el.querySelector('.fig-controls');
  const ts = slider(controls, {label: '<i>θ</i>', min: 0, max: 1, step: .01, value: state.theta, format: v => v.toFixed(2), play: 9, oninput: v => { state.theta = v; report(); fig.redraw(); }});
  const ps = slider(controls, {label: 'Chance <i>p</i> of the digit 0', min: .55, max: .9, step: .01, value: state.p, format: v => v.toFixed(2), oninput: v => { state.p = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) {
      if (o.theta !== undefined) { state.theta = o.theta; ts.setValue(o.theta); }
      if (o.p !== undefined) { state.p = o.p; ps.setValue(o.p); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
