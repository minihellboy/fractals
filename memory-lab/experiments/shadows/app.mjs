import {central, pieces, shadow, unionLength} from '../../projections/engine.mjs';
import {palette, followPalette} from '../palette.mjs';
const set = central(1/4), depth = 4, starts = pieces(set, depth);
for (const figure of document.querySelectorAll('.bench figure')) {
  const input = figure.querySelector('input'), ctx = figure.querySelector('canvas').getContext('2d');
  function draw() {
    const theta = Number(input.value) * Math.PI / 180;
    const projected = shadow(set, set, theta, depth);
    const colors = palette();
    ctx.fillStyle = colors.paper; ctx.fillRect(0, 0, 420, 340);
    ctx.fillStyle = colors.ink;
    for (const x of starts) for (const y of starts) {
      ctx.fillRect(110 + 200*x, 220 - 200*(y + 4**-depth), 200 * 4**-depth, 200 * 4**-depth);
    }
    ctx.strokeStyle = colors.ochre; ctx.lineWidth = 2; ctx.beginPath();
    ctx.moveTo(210 - 118*Math.cos(theta), 120 + 118*Math.sin(theta));
    ctx.lineTo(210 + 118*Math.cos(theta), 120 - 118*Math.sin(theta)); ctx.stroke();
    ctx.fillStyle = colors.line; ctx.fillRect(15, 275, 390, 1);
    ctx.fillStyle = colors.blue;
    const scale = 390 / Math.SQRT2;
    for (const x of projected.starts) ctx.fillRect(15 + scale*x, 263, scale*projected.width, 12);
    ctx.font = '16px system-ui'; ctx.fillStyle = colors.ink;
    ctx.fillText('0', 15, 300); ctx.fillText('√2', 385, 300);
    figure.querySelector('.angle').value = input.value + '°';
    figure.querySelector('.length').value = unionLength(projected.starts, projected.width).toFixed(5);
  }
  input.addEventListener('input', draw);
  followPalette(draw);
}
