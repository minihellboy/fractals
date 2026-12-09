// The distance between the two runs, |a − b|, after each pass, on a logarithmic scale. Growth like e^{λn} is a
// straight line there. The green dashed line starts at the first error and has the slope λ measured over 10,000
// passes; the green step on it shows the passes in which the error grows tenfold, ln 10 / λ.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {pair, lyapunov, firstAbove, stepsPerDigit} from '../engine-lyapunov.mjs';

const N = 100, RATE = 40, X0 = .3, LO = -16, HI = 0.5;
const sup = e => String(e).split('').map(c => c === '-' ? '⁻' : '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join('');

export function build(el, {r = 3.7, k = 10} = {}) {
  const state = {r, k, t: 0, shown: 0, lit: null};
  let run, lambda;
  const compute = () => { run = pair(state.r, X0, 10 ** -state.k, N); lambda = lyapunov(state.r); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 10, t: 12, b: h - 28}, {X, Y} = axes(ctx, box, {x0: 0, x1: N, y0: LO, y1: HI});
    // grid of decades
    ctx.lineWidth = 1;
    for (let e = LO; e <= 0; e += 2) {
      ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(box.l, Y(e)); ctx.lineTo(box.r, Y(e)); ctx.stroke();
      label(ctx, e === 0 ? '1' : `10${sup(e)}`, box.l - 6, Y(e) + 4, {align: 'right', size: 11});
    }
    ctx.strokeStyle = LINE; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (let n = 0; n < N; n += 20) label(ctx, String(n), X(n), box.b + 16, {align: 'center'});
    label(ctx, 'pass n →', box.r, h - 4, {align: 'right'});
    label(ctx, 'distance |a − b|', box.l + 8, box.t + 14, {colour: K[1]});
    // the line of slope λ, from the first error, up to the distance 1
    const d0 = Math.log10(10 ** -state.k), slope = lambda / Math.LN10, end = slope > 0 ? Math.min(N, -d0 / slope) : N;
    const yEnd = Math.max(LO, d0 + slope * end);
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.strokeStyle = K[2]; ctx.setLineDash([6, 4]); ctx.lineWidth = state.lit === 'lambda' ? 3 : 1.6;
    ctx.beginPath(); ctx.moveTo(X(0), Y(d0)); ctx.lineTo(X(slope < 0 ? Math.min(N, (LO - d0) / slope) : end), Y(slope < 0 ? Math.max(LO, d0 + slope * N) : yEnd)); ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
    // the step: ln 10 / λ passes for one decade
    if (slope > 0) {
      const run10 = 1 / slope, n0 = Math.max(4, end * .35), y0 = d0 + slope * n0;
      if (n0 + run10 < N) {
        ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'lambda' ? 2.4 : 1.3;
        ctx.beginPath(); ctx.moveTo(X(n0), Y(y0)); ctx.lineTo(X(n0 + run10), Y(y0)); ctx.lineTo(X(n0 + run10), Y(y0 + 1)); ctx.stroke();
        const midX = X(n0 + run10 / 2), nearLeft = midX < box.l + 44;
        label(ctx, `${run10.toFixed(1)} passes`, nearLeft ? X(n0) : midX, Math.min(box.b - 6, Y(y0) + 15), {align: nearLeft ? 'left' : 'center', colour: K[2]});
        label(ctx, '× 10', X(n0 + run10) + 5, Y(y0 + .5) + 4, {colour: K[2]});
      }
    }
    // the distances; a hollow dot on the bottom edge: the two numbers are equal or the distance is below the plot
    const k = state.shown;
    for (let n = 0; n <= k; n++) {
      const d = run.d[n];
      if (d > 0 && Math.log10(d) >= LO) { ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(X(n), Y(Math.log10(d)), state.lit === 'e' ? 3.6 : 2.7, 0, 7); ctx.fill(); }
      else { ctx.strokeStyle = K[1]; ctx.lineWidth = 1; ctx.beginPath(); ctx.arc(X(n), box.b - 3, 2.4, 0, 7); ctx.stroke(); }
    }
    label(ctx, `slope λ = ${lambda.toFixed(3)} per pass`, box.r - 8, box.b - 10, {align: 'right', colour: K[2]});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [[3.2, 'r = 3.2'], [3.5, '3.5'], [3.7, '3.7'], [3.9, '3.9'], [4, '4']], state.r, v => { state.r = Number(v); restart(); }, 'Value of r');
  const ks = slider(controls, {label: 'First error <i class="k2">e</i><sub>0</sub>', min: 2, max: 15, step: 1, value: state.k, format: v => `10<sup>−${v}</sup>`,
    oninput: v => { state.k = v; restart(); }});
  const outs = readout(el, [['lambda', 'Slope <i class="k3">λ</i>'], ['digit', 'Passes per ×10, ln 10 / <i class="k3">λ</i>:'], ['cross', 'Distance &gt; 0.1 at pass']]);
  const report = () => {
    const c = firstAbove(run.d, .1), s = stepsPerDigit(lambda);
    outs.lambda.textContent = lambda.toFixed(3);
    outs.digit.textContent = Number.isFinite(s) ? s.toFixed(2) : 'none: the error shrinks';
    outs.cross.textContent = c >= 0 ? String(c) : `not within ${N}`;
  };

  const tick = animate(el, dt => {
    state.t += dt * RATE;
    const k = Math.min(N, Math.floor(state.t));
    if (k !== state.shown) { state.shown = k; fig.redraw(); }
    return k < N;
  });
  const restart = () => { compute(); report(); state.t = 0; state.shown = 0; fig.redraw(); tick.start(); };
  report();
  el.addEventListener('onscreen', () => { if (!state.t) tick.start(); });

  return {
    set(o) {
      if (o.r !== undefined) { state.r = o.r; picks.select(o.r); }
      if (o.k !== undefined) { state.k = o.k; ks.setValue(o.k); }
      restart();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
