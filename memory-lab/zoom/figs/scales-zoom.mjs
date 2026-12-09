// Chapter 1 trio: the gasket at ×1, ×8 and ×64 looks identical each time.
import {canvasIn, label, K, LINE, PAPER} from '../../article.mjs';
import {rasterCarpet} from '../engine.mjs';
import {GASKET, paintRaster} from './shared.mjs';

export function build(el, {zoom = 1} = {}) {
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const grid = rasterCarpet(GASKET, 0, 0, 1 / zoom, 256);
  canvasIn(el.querySelector('.fig-canvas'), 1, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 8, size = Math.min(w, h) - 2 * pad;
    paintRaster(ctx, grid, 256, {x: pad, y: pad, size});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(pad, pad, size, size);
    // Mark the next ×8 corner window on the first two frames
    if (zoom < 64) {
      const sub = size / 8;
      ctx.strokeStyle = K[1]; ctx.lineWidth = 2;
      ctx.strokeRect(pad, pad + size - sub, sub, sub);
      label(ctx, '×8', pad + sub + 4, pad + size - 3, {colour: K[1], size: 11, weight: 500});
    }
  });
  return {};
}
