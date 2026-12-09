// "A walk hits a wall": one panel of the small multiples on bias. The exact probability of ruin u_k for
// k = 0 … N = 200 and one value of p (green), the fair line 1 − k/N for comparison (dashed grey), and the start
// k = 100, equal money, as a blue dot with its value. No controls.
import {canvasIn, label, K, MUTED, LINE, SERIF} from '../../article.mjs';
import {ruinCurve, ruinExact, BIAS} from '../engine-ruin.mjs';
import {grid, prob} from './ruin.mjs';

export function build(el, {p = .5} = {}) {
  const {N, k} = BIAS, u = ruinCurve(N, p), state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-head"><b><i class="k2">p</i> = ${p}</b><span>ruin from <i class="k1">k</i> = ${k}: <output class="k3">${prob(ruinExact(k, N, p))}</output></span></div><div class="fig-canvas"></div>`);
  const headP = el.querySelector('.fig-head b');
  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 10, t: 10, b: h - 28}, lit = state.lit;
    const X = x => box.l + x / N * (box.r - box.l), Y = v => box.b - v * (box.b - box.t);
    grid(ctx, box, Y, [0, .5, 1], v => String(v));
    for (const x of [0, 100, 200]) label(ctx, String(x), X(x), box.b + 14, {align: 'center', size: 10.5});
    label(ctx, 'k', box.r - 2, box.b + 25, {align: 'right', size: 12, font: SERIF});
    // the fair line, for comparison
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([4, 4]); ctx.beginPath(); ctx.moveTo(X(0), Y(1)); ctx.lineTo(X(N), Y(0)); ctx.stroke(); ctx.setLineDash([]);
    // the exact probability of ruin
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'u' || lit === 'p' ? 3.4 : 2.2; ctx.beginPath();
    u.forEach((v, x) => x ? ctx.lineTo(X(x), Y(v)) : ctx.moveTo(X(x), Y(v))); ctx.stroke();
    // the walls
    ctx.fillStyle = K[3]; for (const x of [0, N]) { ctx.beginPath(); ctx.arc(X(x), Y(u[x]), lit === 'N' ? 5 : 3.5, 0, 7); ctx.fill(); }
    // equal money
    ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(X(k), box.b); ctx.lineTo(X(k), Y(u[k])); ctx.stroke();
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(k), Y(u[k]), lit === 'k' ? 6 : 4.5, 0, 7); ctx.fill();
  });
  return {highlight(key) { state.lit = key; headP?.classList.toggle('lit', key === 'p'); fig.redraw(); }};
}
