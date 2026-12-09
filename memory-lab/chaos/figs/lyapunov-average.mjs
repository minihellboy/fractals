// λ as a running average. Top: the stretch of each pass, ln|f′(xₙ)|, as a bar (up: the pass makes an error
// larger; down: smaller). Bottom: the running average of the bars so far. It settles at λ, the dashed line,
// which is the average over 10,000 passes.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT} from '../../article.mjs';
import {runningMean, lyapunov} from '../engine-lyapunov.mjs';

const N = 200, RATE = 40, LOW = -4;

export function build(el, {r = 3.7, x0 = .3} = {}) {
  const state = {r, x0, t: 0, shown: 0, lit: null};
  let run, lambda;
  const compute = () => { run = runningMean(state.r, state.x0, N); lambda = lyapunov(state.r); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const split = Math.round(h * .5), k = state.shown;
    // top: one bar per pass
    const A = {l: 40, r: w - 10, t: 22, b: split - 8}, top = Math.log(4) + .2;
    const P = axes(ctx, A, {x0: -.5, x1: N - .5, y0: LOW, y1: top});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(A.l, A.t, A.r - A.l, A.b - A.t);
    ctx.beginPath(); ctx.moveTo(A.l, P.Y(0)); ctx.lineTo(A.r, P.Y(0)); ctx.stroke();
    for (const v of [-4, -2, 0, 1]) label(ctx, String(v).replace('-', '−'), A.l - 6, P.Y(v) + 4, {align: 'right', size: 11});
    label(ctx, 'stretch of pass n:  ln|f ′(xₙ)|', A.l, A.t - 8, {colour: K[2]});
    const bw = Math.max(1, (A.r - A.l) / N * .7);
    ctx.fillStyle = K[2]; ctx.globalAlpha = state.lit === 'stretch' ? 1 : .6;
    for (let n = 0; n < k; n++) {
      const v = Math.max(LOW, run.terms[n]), y = P.Y(v);
      ctx.fillRect(P.X(n) - bw / 2, Math.min(y, P.Y(0)), bw, Math.abs(y - P.Y(0)));
    }
    ctx.globalAlpha = 1;
    // bottom: the running average
    const B = {l: 40, r: w - 10, t: split + 22, b: h - 26}, lo = -1.2, hi = 1.4;
    const Q = axes(ctx, B, {x0: -.5, x1: N - .5, y0: lo, y1: hi}), clamp = v => Math.max(lo, Math.min(hi, v));
    ctx.strokeStyle = LINE; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(B.l, Q.Y(0)); ctx.lineTo(B.r, Q.Y(0)); ctx.stroke();
    for (const v of [-1, 0, 1]) label(ctx, String(v).replace('-', '−'), B.l - 6, Q.Y(v) + 4, {align: 'right', size: 11});
    label(ctx, 'running average:  (sum of the bars so far) / n', B.l, B.t - 8, {colour: INK});
    ctx.strokeStyle = MUTED; ctx.setLineDash([6, 4]); ctx.lineWidth = state.lit === 'lambda' ? 2.6 : 1.3;
    ctx.beginPath(); ctx.moveTo(B.l, Q.Y(clamp(lambda))); ctx.lineTo(B.r, Q.Y(clamp(lambda))); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, `λ = ${lambda.toFixed(3)} (10,000 passes)`, B.r - 6, Q.Y(clamp(lambda)) + (lambda > .9 ? 16 : -6), {align: 'right', colour: K[2]});
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'lambda' ? 3.4 : 2.4; ctx.beginPath();
    for (let n = 0; n < k; n++) n ? ctx.lineTo(Q.X(n), Q.Y(clamp(run.mean[n]))) : ctx.moveTo(Q.X(n), Q.Y(clamp(run.mean[n])));
    ctx.stroke();
    if (k > 0) { ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(Q.X(k - 1), Q.Y(clamp(run.mean[k - 1])), 4, 0, 7); ctx.fill(); }
    for (let n = 0; n < N; n += 50) label(ctx, String(n), Q.X(n), B.b + 16, {align: 'center', size: 11});
    label(ctx, 'pass n →', B.r, h - 4, {align: 'right'});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [[3.5, 'r = 3.5'], [3.7, '3.7'], [3.83, '3.83'], [4, '4']], state.r, v => { state.r = Number(v); restart(); }, 'Value of r');
  const xs = slider(controls, {label: 'Start <i class="k1">x</i><sub>0</sub>', min: .05, max: .95, step: .01, value: state.x0, format: v => v.toFixed(2),
    oninput: v => { state.x0 = v; restart(true); }});
  const outs = readout(el, [['n', 'Pass'], ['mean', 'Running average'], ['lambda', '<i class="k3">λ</i> over 10,000 passes']]);
  const report = () => {
    outs.n.textContent = String(state.shown);
    const m = state.shown ? run.mean[state.shown - 1] : NaN;
    outs.mean.textContent = !state.shown ? '—' : Number.isFinite(m) ? m.toFixed(3) : '−∞ (hit x = ½)';
    outs.lambda.textContent = Number.isFinite(lambda) ? lambda.toFixed(3) : '−∞';
  };

  const tick = animate(el, dt => {
    state.t += dt * RATE;
    const k = Math.min(N, Math.floor(state.t));
    if (k !== state.shown) { state.shown = k; fig.redraw(); report(); }
    return k < N;
  });
  // a new start from the slider shows the whole run at once; a new r plays it again
  const restart = (all = false) => { compute(); state.t = all ? N : 0; state.shown = all ? N : 0; report(); fig.redraw(); if (!all) tick.start(); };
  report();
  el.addEventListener('onscreen', () => { if (!state.t) tick.start(); });

  return {
    set(o) {
      if (o.r !== undefined) { state.r = o.r; picks.select(o.r); }
      if (o.x0 !== undefined) { state.x0 = o.x0; xs.setValue(o.x0); }
      restart();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
