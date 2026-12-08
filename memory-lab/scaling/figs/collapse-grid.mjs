// One grid of site percolation, without controls: each cell is open when its random number is below p. The spanning
// cluster is blue; when no cluster joins the top to the bottom, the largest cluster is pale blue.
import {canvasIn, K, PAPER} from '../../article.mjs';
import {cellValues, openingOrder, openCount, clustersAfter} from '../engine-collapse.mjs';

export const OPEN = '#c9c6bb', PALE = '#9db3dc';
export const COLOUR = [PAPER, OPEN, PALE, K[0]];   // closed, open, largest cluster, spanning cluster

// Paint the cells of an L × L grid into the square box (x, y, side) of a canvas.
export function paintGrid(ctx, L, kind, x, y, side) {
  const c = side / L;
  ctx.fillStyle = PAPER; ctx.fillRect(x, y, side, side);
  for (let i = 0; i < kind.length; i++) {
    if (!kind[i]) continue;
    const cx = i % L, cy = (i - cx) / L;
    ctx.fillStyle = COLOUR[kind[i]];
    ctx.fillRect(x + cx * c, y + cy * c, Math.ceil(c), Math.ceil(c));
  }
}

export function build(el, {p = .59, L = 48, seed = 12} = {}) {
  const values = cellValues(L, seed), order = openingOrder(values), n = openCount(values, p), c = clustersAfter(L, order, n);
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.dataset.spans = String(c.spans); el.dataset.open = String(n);
  canvasIn(el.querySelector('.fig-canvas'), 1, (ctx, w, h) => paintGrid(ctx, L, c.kind, 0, 0, w));
  return {};
}
