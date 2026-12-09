// "One rule at every fork": a tree drawn by the recursion fork(d, l, n). Every fork obeys d₀^Δ = d₁^Δ + d₂^Δ, so a
// branch with the share q of the flow has the diameter q^(1/Δ) and the length q^(1/2), as multiples of the trunk.
// This module draws one such tree, growing one generation at a time (used three times, for three values of Δ),
// and exports drawTree for the other figures of the chapter.
import {canvasIn, animate, label, K, SERIF} from '../../article.mjs';
import {tree, bounds} from '../engine-branch.mjs';

export const DIM = 2;           // the lengths shrink by q^(1/D) with D = 2
export const TRUNK = .16;       // the diameter of the trunk, as a multiple of its length

// Draw the branches of a tree into the box of w × h CSS pixels, bottom centre, at a scale that fits the tree.
// upto: draw only the first `upto` branches (depth-first order, the order of the calls); gen: draw only generations
// up to gen; current: the index of the branch of the current call, drawn in purple.
export function drawTree(ctx, w, h, branches, {upto = Infinity, gen = Infinity, current = -1, lit = false, pad = 8, box = null} = {}) {
  const b = box || bounds(branches), s = Math.min((w - 2 * pad) / (b.x1 - b.x0), (h - 2 * pad) / (b.y1 - b.y0));
  const ox = w / 2 - s * (b.x0 + b.x1) / 2, oy = h - pad + s * b.y0;
  const P = (x, y) => [ox + s * x, oy - s * y];
  ctx.lineCap = 'round';
  const n = Math.min(upto, branches.length);
  ctx.strokeStyle = K[0];
  for (let i = 0; i < n; i++) {
    const r = branches[i]; if (r.gen > gen) continue;
    const [x0, y0] = P(r.x0, r.y0), [x1, y1] = P(r.x1, r.y1);
    ctx.lineWidth = Math.max(lit ? 1.4 : .7, r.d * s);
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
  }
  if (current >= 0 && current < branches.length) {
    const r = branches[current], [x0, y0] = P(r.x0, r.y0), [x1, y1] = P(r.x1, r.y1);
    ctx.strokeStyle = K[3]; ctx.lineWidth = Math.max(2.4, r.d * s);
    ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
  }
  return s;
}

export function build(el, {delta = 3, p = .5, n = 7} = {}) {
  const branches = tree({delta, dim: DIM, p, generations: n, trunk: TRUNK});
  const state = {g: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .82, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    drawTree(ctx, w, h, branches, {gen: Math.floor(state.g), lit: state.lit === 'd', pad: 10});
    label(ctx, `Δ = ${delta}`, 10, 22, {colour: K[1], font: SERIF, size: state.lit === 'delta' ? 19 : 16, weight: state.lit === 'delta' ? 600 : ''});
  });
  animate(el, dt => {
    state.g = Math.min(n, state.g + dt * 3);
    fig.redraw();
    return state.g < n;
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
