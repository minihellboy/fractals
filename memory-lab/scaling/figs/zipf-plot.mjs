// Shared drawing for the figures of the chapter "Rank and frequency": log–log axes with a line at each power of 10,
// and the short tables of ranks under the programs. Not a figure by itself.
import {axes, label, K, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';

const SUP = {'-': '⁻', '.': '·', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const power = k => k === 0 ? '1' : k === 1 ? '10' : '10' + String(k).replace(/./g, c => SUP[c]);
export const int = n => Math.round(n).toLocaleString('en-US');
export const minus = x => String(x).replace(/-/g, '−');

// Log–log axes on a box {l, r, t, b}: x from 10^x0 to 10^x1, y from 10^y0 to 10^y1 (exponents of 10).
// Returns X(r), Y(f) in pixels. Grid lines at each power of 10 that lies inside.
export function logAxes(ctx, box, {x0 = 0, x1, y0, y1, xName = 'rank r', yName = 'count f', yUnit = k => power(k), litX = false}) {
  const A = axes(ctx, box, {x0, x1, y0, y1});
  ctx.lineWidth = 1;
  for (let k = Math.ceil(x0); k <= x1 + 1e-9; k++) {
    ctx.strokeStyle = k === x0 ? LINE : FAINT; ctx.beginPath(); ctx.moveTo(A.X(k), box.t); ctx.lineTo(A.X(k), box.b); ctx.stroke();
    label(ctx, power(k), A.X(k), box.b + 15, {align: 'center', size: 11, colour: litX ? K[0] : undefined, weight: litX ? 600 : ''});
  }
  const ySkip = y1 - y0 > 7 ? 2 : 1;
  for (let k = Math.ceil(y0); k <= y1 + 1e-9; k++) {
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(box.l, A.Y(k)); ctx.lineTo(box.r, A.Y(k)); ctx.stroke();
    if ((k - Math.ceil(y0)) % ySkip === 0) label(ctx, yUnit(k), box.l - 6, A.Y(k) + 4, {align: 'right', size: 11});
  }
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
  if (litX) { ctx.strokeStyle = K[0]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke(); }
  label(ctx, `${xName} →`, box.r, box.b + 30, {align: 'right', size: 12, colour: litX ? K[0] : undefined, weight: litX ? 600 : ''});
  label(ctx, yName, box.l + 8, box.t + 16, {size: 12, colour: MUTED});
  return {X: r => A.X(Math.log10(r)), Y: f => A.Y(Math.log10(f))};
}

// An italic letter on a canvas, in the serif of the formulas.
export const symbol = (ctx, text, x, y, colour, opts = {}) => label(ctx, text, x, y, {font: SERIF, size: 15, colour, ...opts});

// An arrow from (x0, y0) to (x1, y1).
export function arrow(ctx, x0, y0, x1, y1, colour, width = 1.6) {
  const a = Math.atan2(y1 - y0, x1 - x0), h = 7;
  ctx.strokeStyle = colour; ctx.fillStyle = colour; ctx.lineWidth = width;
  ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1 - Math.cos(a) * h * .6, y1 - Math.sin(a) * h * .6); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x1 - h * Math.cos(a - .4), y1 - h * Math.sin(a - .4)); ctx.lineTo(x1 - h * Math.cos(a + .4), y1 - h * Math.sin(a + .4)); ctx.fill();
}

// The rows of the table under a program: rank r, word, count f, and r × f.
export const TABLE_RANKS = [1, 2, 3, 10, 100, 1000];
export function tableHTML(rows) {
  return `<table class="zipf-table"><thead><tr><th><i class="k1">r</i></th><th>word</th><th><i class="k1">f</i></th><th><i class="k1">r</i> × <i class="k1">f</i></th></tr></thead><tbody>${
    rows.map(({r, word, count}) => `<tr><td>${int(r)}</td><td>${count ? word : '–'}</td><td>${count ? int(count) : '–'}</td><td>${count ? int(r * count) : '–'}</td></tr>`).join('')}</tbody></table>`;
}
