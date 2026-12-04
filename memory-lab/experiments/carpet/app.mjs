import {carpet, carpetDimensions, rasterCarpet} from '../../zoom/engine.mjs';
import {palette, followPalette} from '../palette.mjs';

const cells = document.querySelector('.cells');
const canvas = document.querySelector('canvas');
const ctx = canvas.getContext('2d');
const kept = new Set([0, 1, 2, 5, 6, 12]);
for (let row = 4; row >= 0; row--) {
  for (let col = 0; col < 3; col++) {
    const key = row * 3 + col;
    const button = document.createElement('button');
    button.setAttribute('aria-label', `Column ${col+1}, row ${row+1}`);
    function sync() {
      button.setAttribute('aria-pressed', kept.has(key));
      button.textContent = kept.has(key) ? '✓' : '·';
    }
    sync();
    button.addEventListener('click', () => {
      if (kept.has(key)) kept.delete(key); else kept.add(key);
      sync(); draw();
    });
    cells.append(button);
  }
}
function draw() {
  const model = carpet(3, 5, [...kept].map(key => [key % 3, Math.floor(key / 3)]));
  const grid = rasterCarpet(model, 0, 0, 1, canvas.width);
  const colors = palette();
  ctx.fillStyle = colors.paper; ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.fillStyle = colors.blue;
  for (let y = 0; y < canvas.height; y++) {
    let x = 0;
    while (x < canvas.width) {
      const start = x;
      while (x < canvas.width && grid[y * canvas.width + x]) x++;
      if (x > start) ctx.fillRect(start, y, x-start, 1);
      x++;
    }
  }
  const dims = model.N ? carpetDimensions(model) : {};
  for (const id of ['lower','hausdorff','box','assouad']) {
    document.getElementById(id).textContent = model.N ? dims[id].toFixed(4) : '—';
  }
  document.querySelector('#count').textContent = model.N ? `${model.N} retained cells in ${model.M} occupied columns.` : 'Empty pattern. Keep a cell to compute its dimensions.';
}
followPalette(draw);
