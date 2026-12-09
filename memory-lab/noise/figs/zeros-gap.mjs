// One walk of 4,096 steps (blue) with its recorded zeros (purple ticks) and its longest gap (purple band). The
// stretch after the last zero counts as a gap: the walk has not come back yet. No controls; the seed is fixed.
import {canvasIn, readout, label, K, MUTED} from '../../article.mjs';
import {walk, zeros, gaps, SHARE} from '../engine-zeros.mjs';
import {drawPath, drawTicks, pct, thousands} from './zeros.mjs';

export function build(el, {seed = 1, L = SHARE.L} = {}) {
  const s = walk(L, seed), z = zeros(s), g = gaps(z, L), state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 8, r: w - 8, t: 36, b: h - 26}, X = t => box.l + t / L * (box.r - box.l);
    const [a, b] = g.longest;
    ctx.fillStyle = K[3]; ctx.globalAlpha = state.lit === 'gap' ? .28 : .14; ctx.fillRect(X(a), box.t - 6, X(b) - X(a), h - box.t - 8); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[3]; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(X(a), box.t - 10); ctx.lineTo(X(b), box.t - 10);
    ctx.moveTo(X(a), box.t - 14); ctx.lineTo(X(a), box.t - 6); ctx.moveTo(X(b), box.t - 14); ctx.lineTo(X(b), box.t - 6); ctx.stroke();
    const mid = (X(a) + X(b)) / 2, text = `longest gap ${pct(g.share)}`;
    label(ctx, text, Math.min(Math.max(mid, box.l + 60), box.r - 60), box.t - 18, {align: 'center', colour: K[3], size: 12, weight: 500});
    drawPath(ctx, s, 0, L, {...box, b: box.b - 14}, {width: state.lit === 's' ? 2 : 1.1});
    drawTicks(ctx, z, 0, L, box.l, box.r, box.b - 8, box.b + 2, {lit: state.lit === 'zero'});
    label(ctx, `${thousands(L)} steps`, box.r, h - 6, {align: 'right', size: 11, colour: MUTED});
  });
  const outs = readout(el, [['share', 'Longest gap'], ['n', 'Returns']]);
  outs.share.textContent = pct(g.share); outs.n.textContent = String(z.length);
  el.dataset.share = g.share;
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
