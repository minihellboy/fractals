// One panel of the zoom trio (no controls). Top: the whole signal, with its first quarter marked (purple). Bottom: that
// quarter, stretched by 4 in time and by a factor c in value, on the same vertical scale as the whole. For brown noise
// (a random walk) c = 2 = 4^(1/2); for white and pink noise c = 1.
import {canvasIn, label, K, INK, MUTED, FAINT, SERIF} from '../../article.mjs';
import {N, zoomSignal, ZOOM_FACTOR} from '../engine-colors.mjs';
import {drawPath, frameBox} from './colors.mjs';

export function build(el, {kind = 'brown', seed = 3} = {}) {
  const state = {lit: null}, y = zoomSignal(kind, seed), c = ZOOM_FACTOR[kind], Q = N / 4;
  let mean = 0; for (const v of y) mean += v; mean /= N;
  let qm = 0; for (let i = 0; i < Q; i++) qm += y[i]; qm /= Q;
  let lo = Infinity, hi = -Infinity; for (const v of y) { lo = Math.min(lo, v - mean); hi = Math.max(hi, v - mean); }
  for (let i = 0; i < Q; i++) { lo = Math.min(lo, c * (y[i] - qm)); hi = Math.max(hi, c * (y[i] - qm)); }
  const zoomed = Float64Array.from({length: Q}, (_, i) => c * (y[i] - qm)), whole = Float64Array.from(y, v => v - mean);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .95, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const half = h / 2, top = {l: 4, r: w - 4, t: 20, b: half - 6}, bot = {l: 4, r: w - 4, t: half + 20, b: h - 4};
    const pad = (hi - lo) * .06, Y = b => v => b.b - (v - lo + pad) / (hi - lo + 2 * pad) * (b.b - b.t);
    const lit = state.lit === 'window';
    // the whole, and its first quarter
    const Xw = i => top.l + i / (N - 1) * (top.r - top.l);
    ctx.fillStyle = K[3]; ctx.globalAlpha = lit ? .2 : .1; ctx.fillRect(top.l, top.t, Xw(Q) - top.l, top.b - top.t); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[3]; ctx.lineWidth = lit ? 2.4 : 1.4; ctx.strokeRect(top.l + .5, top.t + .5, Xw(Q) - top.l, top.b - top.t);
    frameBox(ctx, top);
    drawPath(ctx, whole, Xw, Y(top), {width: state.lit === 'x' ? 1.6 : 1});
    label(ctx, 'the whole', top.l, top.t - 6, {size: 11.5, font: SERIF, colour: INK});
    label(ctx, '¼', Xw(Q) - 4, top.t - 6, {size: 12, align: 'right', colour: K[3], weight: 500});
    // the quarter, stretched
    const Xq = i => bot.l + i / (Q - 1) * (bot.r - bot.l);
    ctx.fillStyle = K[3]; ctx.globalAlpha = lit ? .12 : .05; ctx.fillRect(bot.l, bot.t, bot.r - bot.l, bot.b - bot.t); ctx.globalAlpha = 1;
    frameBox(ctx, bot);
    drawPath(ctx, zoomed, Xq, Y(bot), {width: state.lit === 'x' ? 1.6 : 1});
    label(ctx, '¼ of it, × 4 in time,', bot.l, bot.t - 6, {size: 11.5, font: SERIF, colour: K[3]});
    ctx.font = `11.5px ${SERIF}`; const wq = ctx.measureText('¼ of it, × 4 in time, ').width;
    label(ctx, `× ${c} in value`, bot.l + wq, bot.t - 6, {size: 11.5, font: SERIF, colour: K[1], weight: 600});
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
