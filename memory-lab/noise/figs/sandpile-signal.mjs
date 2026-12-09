// "Avalanches", the sandpile as a noise source: topple all unstable cells at once per time step, write down
// V(t) = topplings in step t, and join the avalanches one after the other (Laurson, Alava and Zapperi 2005).
// Top: the first steps of the signal (blue). Bottom: its power spectrum on log–log axes in log bins (blue dots),
// the least-squares line over the shaded band of frequencies (green), and the slopes −1 and −2 for reference.
import {canvasIn, readout, choice, label, K, MUTED, LINE, FAINT} from '../../article.mjs';
import {toppleSignal, signalSpectrum, BAND} from '../engine-sandpile.mjs';
import {int, minus} from './sandpile.mjs';

const N = 1 << 16, SHOWN = 1200;
const sup = e => String(e).replace('-', '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);

export function build(el, {L = 64, seed = 1} = {}) {
  const caption = el.querySelector('figcaption');
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas sandpile-trace"></div><div class="fig-canvas sandpile-spectrum"></div><div class="fig-controls"></div>`);
  const state = {L, seed, lit: null, V: null, sp: null};
  const compute = () => { state.V = toppleSignal(state.L, state.seed, N); state.sp = signalSpectrum(state.V); };
  compute();

  const trace = canvasIn(el.querySelector('.sandpile-trace'), .24, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 8, t: 18, b: h - 16}, V = state.V;
    let top = 1; for (let t = 0; t < SHOWN; t++) top = Math.max(top, V[t]);
    ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(box.l, box.b + .5); ctx.lineTo(box.r, box.b + .5); ctx.stroke();
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'V' ? 1.8 : 1; ctx.beginPath();
    for (let t = 0; t < SHOWN; t++) { const x = box.l + t / (SHOWN - 1) * (box.r - box.l), y = box.b - V[t] / top * (box.b - box.t); t ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }
    ctx.stroke();
    label(ctx, String(top), box.l - 6, box.t + 4, {align: 'right', size: 11}); label(ctx, '0', box.l - 6, box.b + 4, {align: 'right', size: 11});
    label(ctx, `V(t), topplings per step: the first ${int(SHOWN)} of ${int(N)} steps`, box.l + 6, box.t - 5, {colour: MUTED, size: 11.5});
  });

  const spec = canvasIn(el.querySelector('.sandpile-spectrum'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 52, r: w - 12, t: 12, b: h - 38}, xr = [-5, -0.3], yr = [-2.2, 5.5];
    const X = f => box.l + (Math.log10(f) - xr[0]) / (xr[1] - xr[0]) * (box.r - box.l);
    const Y = p => box.b - (Math.log10(p) - yr[0]) / (yr[1] - yr[0]) * (box.b - box.t);
    ctx.fillStyle = FAINT; ctx.fillRect(X(BAND.lo), box.t, X(BAND.hi) - X(BAND.lo), box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let e = -5; e <= -1; e++) { ctx.beginPath(); ctx.moveTo(X(10 ** e), box.t); ctx.lineTo(X(10 ** e), box.b); ctx.stroke(); label(ctx, `10${sup(e)}`, X(10 ** e), box.b + 16, {align: 'center', size: 11.5}); }
    for (const e of [-2, 0, 2, 4]) { ctx.beginPath(); ctx.moveTo(box.l, Y(10 ** e)); ctx.lineTo(box.r, Y(10 ** e)); ctx.stroke(); label(ctx, `10${sup(e)}`, box.l - 6, Y(10 ** e) + 4, {align: 'right', size: 11.5}); }
    label(ctx, 'frequency f, cycles per step →', box.r, box.b + 32, {align: 'right'});
    label(ctx, 'power S(f)', box.l + 8, box.t + 14, {colour: MUTED});
    const {f, p, at, slope} = state.sp;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // reference slopes −1 and −2 through the middle of the band
    const fm = Math.sqrt(BAND.lo * BAND.hi), pm = at(fm);
    ctx.setLineDash([5, 5]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2;
    for (const b of [1, 2]) {
      const f0 = 10 ** -2.6, f1 = 10 ** -.45; ctx.beginPath(); ctx.moveTo(X(f0), Y(pm * (f0 / fm) ** -b)); ctx.lineTo(X(f1), Y(pm * (f1 / fm) ** -b)); ctx.stroke();
      label(ctx, b === 1 ? 'slope −1' : 'slope −2', X(f0) - 4, Y(pm * (f0 / fm) ** -b) + 4, {align: 'right', colour: MUTED, size: 11.5});
    }
    ctx.setLineDash([]);
    ctx.fillStyle = K[0];
    f.forEach((v, k) => { ctx.beginPath(); ctx.arc(X(v), Y(p[k]), state.lit === 'S' || state.lit === 'V' ? 4.2 : 3, 0, 7); ctx.fill(); });
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'beta' ? 4 : 2.6; ctx.beginPath(); ctx.moveTo(X(BAND.lo), Y(at(BAND.lo))); ctx.lineTo(X(BAND.hi), Y(at(BAND.hi))); ctx.stroke();
    ctx.restore();
    label(ctx, `fitted slope ${minus(slope.toFixed(2))}`, X(fm) - 6, Y(at(fm)) + 26, {align: 'right', colour: K[2], weight: 500});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [[32, 'Grid 32 × 32'], [64, '64 × 64'], [128, '128 × 128']], state.L, v => { state.L = Number(v); update(); }, 'Side of the grid');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed++; update(); });
  controls.append(again);
  const outs = readout(el, [['beta', 'Fitted slope, <i class="k3">−β</i>'], ['a', 'Avalanches joined']]);
  const report = () => {
    outs.beta.textContent = minus(state.sp.slope.toFixed(2));
    outs.a.textContent = int(state.V.avalanches);
    el.dataset.seed = state.seed; el.dataset.side = state.L;
    trace.redraw(); spec.redraw();
  };
  function update() { compute(); report(); }
  report();

  if (caption) el.append(caption);
  return {
    set(o) {
      if (o.L !== undefined) { state.L = o.L; picks.select(o.L); }
      if (o.seed !== undefined) state.seed = o.seed;
      update();
    },
    highlight(key) { state.lit = key; trace.redraw(); spec.redraw(); }
  };
}
