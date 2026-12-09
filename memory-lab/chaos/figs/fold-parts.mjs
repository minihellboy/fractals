// "Stretch and fold": one pass of the Hénon map in its three parts, side by side. Each panel shows the shape before
// its part (dashed) and moves it into the shape after it: the fold slides each point up or down by 1 − a·x², the
// squeeze multiplies x by b, the flip swaps x and y (shown as a turn about the diagonal, like a page turned over).
// The read-outs are the area of each shape divided by the area of the square, measured on the drawn outline.
import {canvasIn, animate, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {HENON, polygonArea} from '../engine-fold.mjs';

export const SQUARE = {cx: 0, cy: -.1, side: .7};
const VIEW = {x0: -.6, x1: 1.45, y0: -.62, y1: 1.43};
const DUR = 1.3, GAP = .5;                       // seconds for one part, and the pause before the next
const ease = t => t < 0 ? 0 : t > 1 ? 1 : t * t * (3 - 2 * t);
const {a, b} = HENON;

// The three parts, each as a motion from t = 0 (before) to t = 1 (after).
const MOVES = [
  (x, y, t) => [x, y + t * (1 - a * x * x)],
  (x, y, t) => [(1 - t * (1 - b)) * x, y],
  (x, y, t) => { const d = (x + y) / 2, q = (x - y) / 2, c = Math.cos(Math.PI * t); return [d + c * q, d - c * q]; }
];
// A point of the square after the first `part` parts, the last of them only up to t.
export function moved(x, y, part, t = 1) {
  for (let j = 0; j < part; j++) [x, y] = MOVES[j](x, y, j === part - 1 ? t : 1);
  return [x, y];
}

// The square as lines of points: its outline, its top edge, and a grid inside it.
function squareLines({cx, cy, side}, per = 90) {
  const h = side / 2, x0 = cx - h, x1 = cx + h, y0 = cy - h, y1 = cy + h, line = (ax, ay, bx, by) => Array.from({length: per + 1}, (_, i) => [ax + (bx - ax) * i / per, ay + (by - ay) * i / per]);
  const outline = [...line(x0, y0, x1, y0), ...line(x1, y0, x1, y1).slice(1), ...line(x1, y1, x0, y1).slice(1), ...line(x0, y1, x0, y0).slice(1, -1)];
  const grid = [];
  for (let i = 1; i < 4; i++) { const u = i / 4; grid.push(line(x0 + u * side, y0, x0 + u * side, y1), line(x0, y0 + u * side, x1, y0 + u * side)); }
  return {outline, top: line(x0, y1, x1, y1), grid, corner: [x0, y1]};
}
const SHAPE = squareLines(SQUARE);
const AREA0 = SQUARE.side ** 2;
// The signed area of the shape after `part` parts (the last up to t), divided by the area of the square.
export function areaRatio(part, t = 1) {
  const pts = SHAPE.outline.map(([x, y]) => moved(x, y, part, t));
  return polygonArea({xs: pts.map(p => p[0]), ys: pts.map(p => p[1]), count: pts.length}) / AREA0;
}

const TITLES = ['1 · fold', '2 · squeeze', '3 · flip'];
const CAPS = [
  '(<i class="k1">x</i>, <i class="k1">y</i>) ← (<i class="k1">x</i>, <i class="k1">y</i> + 1 − <i class="k2" data-hl="a">a</i><i class="k1">x</i>²)',
  '(<i class="k1">x</i>, <i class="k1">y</i>) ← (<i class="k2" data-hl="b">b</i><i class="k1">x</i>, <i class="k1">y</i>)',
  '(<i class="k1">x</i>, <i class="k1">y</i>) ← (<i class="k1">y</i>, <i class="k1">x</i>)'
];

export function build(el, {part = 0} = {}) {
  const state = {t: 0, only: part, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fold-panels">${TITLES.map((_, i) => `<div class="fold-panel"><div class="fig-canvas"></div><p class="fold-panel-cap">${CAPS[i]}</p></div>`).join('')}</div><div class="fig-controls"></div>`);
  // the progress of part i (0 before, 1 after) at the current time
  const progress = i => {
    if (state.only) return i + 1 < state.only ? 1 : i + 1 > state.only ? 1 : ease(state.t / DUR);
    return ease((state.t - i * (DUR + GAP)) / DUR);
  };
  const figs = [...el.querySelectorAll('.fold-panel .fig-canvas')].map((box, i) => canvasIn(box, 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const bx = {l: 8, r: w - 8, t: 30, b: h - 8}, {X, Y} = axes(ctx, bx, VIEW), t = progress(i);
    const active = state.only === i + 1, lit = (state.lit === 'a' && i === 0) || (state.lit === 'b' && i === 1) || active;
    ctx.strokeStyle = active ? K[0] : LINE; ctx.lineWidth = active ? 1.8 : 1; ctx.strokeRect(bx.l, bx.t, bx.r - bx.l, bx.b - bx.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(X(0), bx.t); ctx.lineTo(X(0), bx.b); ctx.moveTo(bx.l, Y(0)); ctx.lineTo(bx.r, Y(0)); ctx.stroke();
    label(ctx, '0', X(0) - 5, Y(0) + 14, {align: 'right', size: 11}); label(ctx, '1', X(1), Y(0) + 14, {align: 'center', size: 11}); label(ctx, '1', bx.l + 9, Y(1) + 4, {size: 11});
    ctx.beginPath(); ctx.moveTo(X(1), Y(0) - 3); ctx.lineTo(X(1), Y(0) + 3); ctx.moveTo(bx.l, Y(1)); ctx.lineTo(bx.l + 5, Y(1)); ctx.stroke();
    if (i === 2) { ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(X(-.6), Y(-.6)); ctx.lineTo(X(1.43), Y(1.43)); ctx.stroke(); ctx.setLineDash([]); label(ctx, 'y = x', bx.r - 6, Y(1.15) + 14, {align: 'right', font: SERIF, size: 13}); }
    label(ctx, TITLES[i], 10, 19, {colour: lit ? K[1] : INK, size: 14, weight: 500});
    const path = (pts, f) => { ctx.beginPath(); pts.forEach(([x, y], n) => { const [u, v] = f(x, y); n ? ctx.lineTo(X(u), Y(v)) : ctx.moveTo(X(u), Y(v)); }); };
    // before: dashed
    const before = (x, y) => moved(x, y, i, 1);
    ctx.setLineDash([3, 3]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1; path(SHAPE.outline, before); ctx.closePath(); ctx.stroke(); ctx.setLineDash([]);
    // the shape as it moves
    const now = (x, y) => moved(x, y, i + 1, t);
    path(SHAPE.outline, now); ctx.closePath(); ctx.fillStyle = 'rgba(49, 94, 180, .16)'; ctx.fill();
    ctx.strokeStyle = 'rgba(49, 94, 180, .55)'; ctx.lineWidth = .8; for (const g of SHAPE.grid) { path(g, now); ctx.stroke(); }
    ctx.strokeStyle = K[0]; ctx.lineWidth = lit ? 2.2 : 1.4; path(SHAPE.outline, now); ctx.closePath(); ctx.stroke();
    ctx.lineWidth = 3; path(SHAPE.top, now); ctx.stroke();
    const [cx, cy] = now(...SHAPE.corner); ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(X(cx), Y(cy), 4, 0, 7); ctx.fill();
  }));
  const outs = readout(el, [['p0', 'Area: after the fold'], ['p1', 'after the squeeze'], ['p2', 'after the flip']]);
  const report = () => {
    for (let i = 0; i < 3; i++) {
      const r = areaRatio(i + 1, progress(i));
      outs[`p${i}`].textContent = `× ${Math.abs(r).toFixed(2)}${r < -1e-9 ? ', turned over' : ''}`;
    }
  };
  const total = () => state.only ? DUR : 3 * DUR + 2 * GAP;
  const anim = animate(el, dt => { state.t = Math.min(total(), state.t + dt); figs.forEach(f => f.redraw()); report(); return state.t < total(); });
  const play = only => { state.only = only; state.t = 0; figs.forEach(f => f.redraw()); report(); anim.start(); };

  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '▷ Play one pass'});
  again.addEventListener('click', () => play(0)); el.querySelector('.fig-controls').append(again);
  report();
  el.addEventListener('onscreen', () => { if (!state.t) anim.start(); });
  return {
    set(o) { play(o.part || 0); },
    highlight(key) { state.lit = key; figs.forEach(f => f.redraw()); }
  };
}
