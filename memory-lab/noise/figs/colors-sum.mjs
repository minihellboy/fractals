// Brown noise is a running sum. Left: white noise x (grey) and the running sum y ← y + x (blue), drawn while the loop
// runs. Right: both spectra on log–log axes, with the lines fitted to the frequencies up to 1/8 cycle per sample
// (green). The sum lowers the slope by 2.
import {canvasIn, animate, readout, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {N, runningSum, spectrumOf, SUM_FMAX} from '../engine-colors.mjs';
import {whiteNoise} from '../engine.mjs';
import {fmt, drawPath, frameBox, button, pow10} from './colors.mjs';

const RATE = N / 2.4;    // samples per second while the loop runs
const GREY = '#8c949b';

export function build(el, {seed = 1} = {}) {
  const state = {seed, t: 0, lit: null};
  const compute = () => {
    state.x = whiteNoise(N, state.seed); state.y = runningSum(state.x);
    state.sx = spectrumOf(state.x, {fMax: SUM_FMAX}); state.sy = spectrumOf(state.y, {fMax: SUM_FMAX});
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="colors-panels"><div class="fig-canvas" data-panel="time"></div><div class="fig-canvas" data-panel="spectrum"></div></div><div class="fig-controls"></div>`);

  const time = canvasIn(el.querySelector('[data-panel=time]'), .9, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const half = h / 2, top = {l: 8, r: w - 8, t: 22, b: half - 8}, bot = {l: 8, r: w - 8, t: half + 22, b: h - 8};
    const X = b => i => b.l + i / (N - 1) * (b.r - b.l);
    // x
    frameBox(ctx, top);
    const Yx = v => (top.t + top.b) / 2 - v / 4.2 * (top.b - top.t) / 2;
    drawPath(ctx, state.x, X(top), Yx, {colour: state.lit === 'x' ? INK : GREY, width: 1});
    label(ctx, 'x: white noise', top.l + 4, top.t - 7, {font: SERIF, size: 14, colour: INK});
    // y, up to the current step
    frameBox(ctx, bot);
    let lo = Infinity, hi = -Infinity; for (const v of state.y) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
    const pad = (hi - lo) * .08, Yy = v => bot.b - (v - lo + pad) / (hi - lo + 2 * pad) * (bot.b - bot.t);
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(bot.l, Yy(0)); ctx.lineTo(bot.r, Yy(0)); ctx.stroke();
    const k = Math.min(N - 1, Math.floor(state.t));
    if (k > 0) drawPath(ctx, state.y, X(bot), Yy, {to: k, colour: K[0], width: state.lit === 'y' ? 1.9 : 1.3});
    if (k < N - 1) {
      ctx.strokeStyle = MUTED; ctx.setLineDash([2, 3]); ctx.beginPath(); ctx.moveTo(X(top)(k), top.t); ctx.lineTo(X(top)(k), bot.b); ctx.stroke(); ctx.setLineDash([]);
      ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(bot)(k), Yy(state.y[k]), 3.5, 0, 7); ctx.fill();
    }
    label(ctx, 'y ← y + x', bot.l + 4, bot.t - 7, {font: SERIF, size: 14, colour: K[0]});
    label(ctx, `t = ${k + 1}`, bot.r, bot.t - 7, {align: 'right', size: 11});
  });

  const spec = canvasIn(el.querySelector('[data-panel=spectrum]'), .9, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 40, r: w - 8, t: 22, b: h - 34}, x0 = Math.log10(1 / N), x1 = Math.log10(.5);
    const all = [...state.sx.ps, ...state.sy.ps].map(Math.log10), y0 = Math.floor(Math.min(...all) - .3), y1 = Math.ceil(Math.max(...all) + .2);
    const X = v => b.l + (Math.log10(v) - x0) / (x1 - x0) * (b.r - b.l), Y = v => b.b - (Math.log10(v) - y0) / (y1 - y0) * (b.b - b.t);
    // the frequencies left out of the fit
    ctx.fillStyle = FAINT; ctx.fillRect(X(SUM_FMAX), b.t, b.r - X(SUM_FMAX), b.b - b.t);
    const step = y1 - y0 > 6 ? 2 : 1;
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let k = y0; k <= y1; k += step) { ctx.beginPath(); ctx.moveTo(b.l, Y(10 ** k)); ctx.lineTo(X(SUM_FMAX), Y(10 ** k)); ctx.stroke(); label(ctx, pow10(k), b.l - 4, Y(10 ** k) + 4, {align: 'right', size: 10.5}); }
    const fitted = (s, colour, lit) => {
      // the fitted line through the centre of the averages used in the fit
      let mx = 0, my = 0, c = 0; s.f.forEach((f, i) => { if (f <= SUM_FMAX) { mx += Math.log10(f); my += Math.log10(s.ps[i]); c++; } }); mx /= c; my /= c;
      const line = v => 10 ** (my + s.slope * (Math.log10(v) - mx));
      ctx.strokeStyle = K[2]; ctx.lineWidth = lit ? 3.4 : 2;
      ctx.beginPath(); ctx.moveTo(X(1 / N), Y(line(1 / N))); ctx.lineTo(X(SUM_FMAX), Y(line(SUM_FMAX))); ctx.stroke();
      ctx.fillStyle = colour; s.f.forEach((f, i) => { ctx.beginPath(); ctx.arc(X(f), Y(s.ps[i]), 2.8, 0, 7); ctx.fill(); });
    };
    ctx.save(); ctx.beginPath(); ctx.rect(b.l, b.t, b.r - b.l, b.b - b.t); ctx.clip();
    fitted(state.sx, GREY, state.lit === 'slope'); fitted(state.sy, K[0], state.lit === 'slope');
    ctx.restore();
    frameBox(ctx, b);
    for (const [v, t] of [[.001, '0.001'], [.01, '0.01'], [.125, '1/8']]) label(ctx, t, X(v), b.b + 14, {align: 'center', size: 10.5});
    label(ctx, 'frequency f', b.r, b.b + 28, {align: 'right', size: 11.5, font: SERIF});
    label(ctx, 'power', b.l + 4, b.t - 7, {font: SERIF, size: 14, colour: INK});
    label(ctx, `y: ${fmt(state.sy.slope)}`, b.r - 4, b.t + 15, {align: 'right', colour: K[0], weight: 500});
    label(ctx, `x: ${fmt(state.sx.slope)}`, b.r - 4, b.t + 31, {align: 'right', colour: GREY, weight: 500});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['x', 'Slope of <i>x</i> ='], ['y', 'Slope of <i class="k1">y</i> ='], ['d', 'Difference <i class="k3">Δ</i> =']]);
  const report = () => { outs.x.textContent = fmt(state.sx.slope); outs.y.textContent = fmt(state.sy.slope); outs.d.textContent = fmt(state.sy.slope - state.sx.slope); };
  const redraw = () => { time.redraw(); spec.redraw(); };
  const run = animate(el, dt => { state.t = Math.min(N, state.t + dt * RATE); time.redraw(); return state.t < N; });
  const restart = () => { compute(); state.t = 0; report(); redraw(); run.start(); };
  button(controls, '↻ New sample', () => { state.seed += 1; restart(); });
  button(controls, '▷ Run the loop again', () => { state.t = 0; run.start(); });
  report();

  return {
    set(o) { if (o.seed !== undefined) state.seed = o.seed; restart(); },
    highlight(key) { state.lit = key; redraw(); }
  };
}
