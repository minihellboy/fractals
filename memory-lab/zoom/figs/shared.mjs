// Shared drawing helpers and cross-chapter carpet state for "Zooming in".
import {hues} from '../../book.mjs';
import {carpet} from '../engine.mjs';
import {boxDimension} from '../../work/engine.mjs';

export const WASH = [221, 230, 245];
export const PAPER_RGB = [255, 254, 250];
export const BLUE_RGB = hues[0];
export const OCHRE_RGB = [161, 76, 35];
export const GREEN_RGB = [43, 124, 108];

export const MCMULLEN = carpet(2, 3, [[0, 0], [0, 2], [1, 1]]);
export const GASKET = carpet(2, 2, [[0, 0], [1, 0], [0, 1]]);
export const SIERPINSKI = carpet(3, 3, [[0, 0], [1, 0], [2, 0], [0, 1], [2, 1], [0, 2], [1, 2], [2, 2]]);
export const DUST = carpet(3, 3, [[0, 0], [2, 0], [0, 2], [2, 2]]);

// Shared user-designed carpet from Chapter 4, consumed by Chapters 4, 5 and 7.
let currentCarpet = MCMULLEN;
export const getOwnCarpet = () => currentCarpet;
export function setOwnCarpet(c) {
  currentCarpet = c;
  document.dispatchEvent(new CustomEvent('zoomcarpet', {detail: c}));
}

export const superscript = n => String(n).replace(/[-0-9]/g, d => ({'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'})[d]);
export const minus = s => String(s).replace(/-/g, '−');
export const windowExponent = counts => boxDimension(counts, {from: 8, to: 128});

// Thicken horizontal rows by 1 pixel so thin tangent lines stay visible when scaled down.
export function thicken(grid, res) {
  const out = grid.slice();
  for (let y = 1; y + 1 < res; y++) for (let x = 0; x < res; x++) {
    if (grid[(y + 1) * res + x] || grid[(y - 1) * res + x]) out[y * res + x] = 1;
  }
  return out;
}

// Draw a 0/1 square raster into rectangle {x, y, size} on a DPR-scaled ctx.
// With mesh > 0 (in raster pixels), occupied mesh cells are tinted and grid lines drawn.
export function paintRaster(ctx, grid, res, rect, {mesh = 0, ink = BLUE_RGB, wash = WASH, smooth = false, gridAlpha = .28} = {}) {
  const small = document.createElement('canvas');
  small.width = small.height = res;
  const sc = small.getContext('2d'), im = sc.createImageData(res, res);
  const n = mesh ? Math.round(res / mesh) : 0, hit = mesh ? new Uint8Array(n * n) : null;
  if (mesh) {
    for (let y = 0; y < res; y++) for (let x = 0; x < res; x++) {
      if (grid[y * res + x]) hit[Math.floor(y / mesh) * n + Math.floor(x / mesh)] = 1;
    }
  }
  for (let y = 0; y < res; y++) for (let x = 0; x < res; x++) {
    const i = 4 * (y * res + x);
    const colour = grid[y * res + x] ? ink : mesh && hit[Math.floor(y / mesh) * n + Math.floor(x / mesh)] ? wash : PAPER_RGB;
    im.data[i] = colour[0]; im.data[i + 1] = colour[1]; im.data[i + 2] = colour[2]; im.data[i + 3] = 255;
  }
  sc.putImageData(im, 0, 0);
  ctx.save();
  ctx.imageSmoothingEnabled = smooth;
  ctx.drawImage(small, rect.x, rect.y, rect.size, rect.size);
  if (mesh >= 8) {
    const step = mesh * rect.size / res;
    ctx.strokeStyle = `rgba(49,94,180,${gridAlpha})`;
    ctx.lineWidth = 1;
    ctx.beginPath();
    for (let k = 0; k <= n; k++) {
      const gx = rect.x + k * step, gy = rect.y + k * step;
      ctx.moveTo(gx, rect.y); ctx.lineTo(gx, rect.y + rect.size);
      ctx.moveTo(rect.x, gy); ctx.lineTo(rect.x + rect.size, gy);
    }
    ctx.stroke();
  }
  ctx.restore();
}
