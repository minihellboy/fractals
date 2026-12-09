// The first return time T. On log–log axes: the exact tail P(T > 2n) = C(2n, n)/4^n (black), its approximation
// 1/√(πn) of slope −1/2 (green, dashed), and the fraction of simulated walks still away after 2n steps (blue dots).
// Each simulated walk stops at 16,384 steps. The walks run a few milliseconds per frame, so the dots settle while
// the reader watches.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE, FAINT} from '../../article.mjs';
import {returnSampler, fractionAbove, tailSteps, uTable, tailAsymptote, u} from '../engine-zeros.mjs';
import {thousands} from './zeros.mjs';

export const CAP = 16384, AT = 100, SEED = 1;
const KS = tailSteps(CAP), U = uTable(CAP / 2);

export function build(el, {n = 10000, seed = SEED} = {}) {
  const state = {n, seed, ts: null, done: 0, next: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 50, r: w - 14, t: 14, b: h - 36}, lit = state.lit;
    const X = k => box.l + Math.log2(k) / 14.2 * (box.r - box.l), Y = p => box.b - (Math.log10(p) + 2.6) / 2.7 * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const p of [1, .1, .01]) { label(ctx, String(p), box.l - 6, Y(p) + 4, {align: 'right', size: 11}); ctx.beginPath(); ctx.moveTo(box.l, Y(p)); ctx.lineTo(box.r, Y(p)); ctx.strokeStyle = FAINT; ctx.stroke(); }
    for (const k of [2, 16, 128, 1024, 8192]) label(ctx, thousands(k), X(k), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'steps 2n  (log scale)', box.r, h - 4, {align: 'right', size: 11});
    label(ctx, 'P(T > 2n)', box.r - 8, box.t + 15, {align: 'right', colour: INK, size: 12});
    label(ctx, '1/√(πn), slope −1/2', box.r - 8, box.t + 31, {align: 'right', colour: K[2], size: 11.5});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // 1/√(πn), slope −1/2
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'slope' ? 3 : 1.8; ctx.setLineDash([7, 5]); ctx.beginPath();
    ctx.moveTo(X(1), Y(tailAsymptote(.5))); ctx.lineTo(X(CAP * 1.1), Y(tailAsymptote(CAP * .55))); ctx.stroke(); ctx.setLineDash([]);
    // the exact tail: a value for every even number of steps, joined
    ctx.strokeStyle = INK; ctx.lineWidth = lit === 'exact' ? 2.8 : 1.5; ctx.beginPath();
    let lastX = -1;
    for (let m = 1; m <= CAP / 2; m++) { const x = X(2 * m); if (x - lastX < .7 && m < CAP / 2) continue; lastX = x; m === 1 ? ctx.moveTo(x, Y(U[m])) : ctx.lineTo(x, Y(U[m])); }
    ctx.stroke();
    // the simulated fractions
    if (state.done) for (const k of KS) {
      const f = fractionAbove(state.ts, k, state.done);
      if (!(f > 0)) continue;
      ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(k), Y(f), lit === 'T' ? 5 : 4, 0, 7); ctx.fill();
    }
    // the check point 2n = 100
    ctx.strokeStyle = MUTED; ctx.setLineDash([2, 3]); ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(X(AT), box.t); ctx.lineTo(X(AT), box.b); ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
    label(ctx, '2n = 100', X(AT) + 4, box.b - 6, {size: 11});
  });

  const outs = readout(el, [['run', 'Walks run'], ['m', 'Measured <i>P</i>(<i class="k1">T</i> &gt; 100)'], ['x', 'Exact']]);
  const report = () => {
    outs.run.textContent = thousands(state.done);
    outs.m.textContent = state.done ? fractionAbove(state.ts, AT, state.done).toFixed(4) : '…';
    outs.x.textContent = u(AT / 2).toFixed(4);
    el.dataset.done = state.done === state.n ? `${state.n}:${state.seed}` : '';
  };

  const run = animate(el, dt => {
    const until = performance.now() + (dt > 1 ? 1e9 : 8);
    while (state.done < state.n && performance.now() < until) for (let i = 0; i < 200 && state.done < state.n; i++) state.ts[state.done++] = state.next();
    report(); fig.redraw();
    return state.done < state.n;
  });
  const start = () => { state.ts = new Float64Array(state.n); state.done = 0; state.next = returnSampler(state.seed, CAP); report(); fig.redraw(); run.start(); };

  const picks = choice(controls, [[1000, '1,000 walks'], [10000, '10,000'], [100000, '100,000']], state.n, v => { state.n = Number(v); start(); }, 'Number of walks');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed += 1; start(); });
  controls.append(again);
  state.ts = new Float64Array(state.n); state.next = returnSampler(state.seed, CAP); report();
  el.addEventListener('onscreen', () => { if (state.done < state.n) run.start(); });

  return {
    set(o) {
      if (o.seed !== undefined) state.seed = o.seed;
      if (o.n !== undefined) { state.n = o.n; picks.select(o.n); }
      start();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
