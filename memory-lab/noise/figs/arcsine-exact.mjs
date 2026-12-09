// "How unfair a fair game looks", small multiples: the exact law P(K = 2k) = u_{2k} · u_{2n−2k} of a game of 2n tosses,
// drawn at a = k/n with the height n · P(K = 2k), so that it can stand beside the arcsine density (green).
// No controls: the three copies differ only in 2n.
import {canvasIn, axes, label, K, MUTED, LINE} from '../../article.mjs';
import {leadLaw} from '../engine-arcsine.mjs';
import {fractionAxis, densityCurve} from './arcsine.mjs';

export const TOP = 6;

// Stems and dots of n · p[k] at k/n. tail(k) → true draws the stem strong, false faded (for the tails figure).
export function stems(ctx, X, Y, p, {lit = false, strong = () => true, y1 = TOP} = {}) {
  const n = p.length - 1, r = n > 150 ? 1.6 : n > 30 ? 2.4 : 3.6;
  ctx.lineWidth = n > 150 ? 1 : 1.6;
  for (let k = 0; k <= n; k++) {
    const v = Math.min(y1, n * p[k]), on = strong(k);
    ctx.strokeStyle = ctx.fillStyle = on ? K[0] : '#a9b9d8';
    ctx.beginPath(); ctx.moveTo(X(k / n), Y(0)); ctx.lineTo(X(k / n), Y(v)); ctx.stroke();
    ctx.beginPath(); ctx.arc(X(k / n), Y(v), lit && on ? r + 1.2 : r, 0, 7); ctx.fill();
  }
}

export function build(el, {n = 5} = {}) {
  const p = leadLaw(n), state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 26, r: w - 12, t: 16, b: h - 38}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: TOP});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let v = 2; v <= TOP; v += 2) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, String(v), box.l - 5, Y(v) + 4, {align: 'right', size: 11}); }
    fractionAxis(ctx, box, X, {title: 'a = k / n'});
    densityCurve(ctx, box, X, Y, {width: state.lit === 'density' ? 3.2 : 2});
    stems(ctx, X, Y, p, {lit: state.lit === 'law'});
    label(ctx, `2n = ${2 * n} tosses`, X(.5), box.t + 14, {align: 'center', colour: MUTED, size: 12.5, weight: 500});
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
