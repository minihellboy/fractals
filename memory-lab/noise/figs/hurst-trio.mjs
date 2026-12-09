// "Zoom into a random path": one panel of the three paths without controls. The same seed for every H, so the paths
// differ only in the correlation of their steps. The readings: the exact ρ₁ = 2^(2H − 1) − 1 and the value measured
// on the drawn path.
import {canvasIn, readout, label, K, FAINT} from '../../article.mjs';
import {fractionalPath, adjacentCorrelation, measuredAdjacent} from '../engine-hurst.mjs';
import {drawPath, range, box, fmt} from './hurst.mjs';

const n = 2048;

export function build(el, {H = .5, seed = 1} = {}) {
  const state = {lit: null}, path = fractionalPath(n, H, seed);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 8, r: w - 8, t: 24, b: h - 8}, [lo, hi] = range(path), pad = (hi - lo) * .08;
    const X = i => b.l + i / n * (b.r - b.l), Y = v => b.b - (v - lo + pad) / (hi - lo + 2 * pad) * (b.b - b.t);
    box(ctx, b);
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(b.l, Y(0)); ctx.lineTo(b.r, Y(0)); ctx.stroke();
    drawPath(ctx, path, X, Y, {width: state.lit === 'B' ? 2 : 1.1});
    label(ctx, `H = ${H}`, b.l, 16, {colour: K[1], weight: state.lit === 'H' ? 700 : 500, size: 13});
    label(ctx, `ρ₁ = ${fmt(adjacentCorrelation(H), 2)}`, b.r, 16, {align: 'right', colour: K[2], weight: state.lit === 'rho' ? 700 : 500, size: state.lit === 'rho' ? 14 : 12});
  });
  const outs = readout(el, [['exact', '<i class="k3">ρ</i>₁'], ['measured', 'measured']]);
  outs.exact.textContent = fmt(adjacentCorrelation(H), 3);
  outs.measured.textContent = fmt(measuredAdjacent(path), 3);
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
