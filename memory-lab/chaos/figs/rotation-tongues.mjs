// Arnold tongues: each step p/q of the staircase, drawn for every bend K from 0 (bottom) to 1 (top). At K = 0 a
// tongue is one point, the fraction; it widens as K grows. The edges come from the engine (stepEdges, exact to 1e-7)
// and are drawn one tongue at a time, the simplest fractions first. No controls.
import {canvasIn, animate, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {farey, tongue} from '../engine-rotation.mjs';

export function build(el, {qMax = 8, levels = 32} = {}) {
  const list = farey(qMax).sort((a, b) => a.q - b.q), done = [];
  const state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 50, r: w - 12, t: 20, b: h - 30}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: 1});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    for (const {p, q, edge} of done) {
      ctx.fillStyle = K[3]; ctx.globalAlpha = Math.max(.25, 1 - (q - 1) * .11) * (state.lit === 'q' ? 1 : .85);
      ctx.beginPath();
      edge.forEach((e, i) => i ? ctx.lineTo(X(e.left), Y(e.K)) : ctx.moveTo(X(e.left), Y(e.K)));
      for (let i = edge.length - 1; i >= 0; i--) ctx.lineTo(X(edge[i].right), Y(edge[i].K));
      ctx.closePath(); ctx.fill();
    }
    ctx.globalAlpha = 1; ctx.restore();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    // the levels K = 0.5 and K = 1 of the staircase figure
    for (const k of [.5, 1]) {
      ctx.setLineDash([5, 4]); ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'K' ? 2.2 : 1.2;
      ctx.beginPath(); ctx.moveTo(box.l, Y(k)); ctx.lineTo(box.r, Y(k)); ctx.stroke(); ctx.setLineDash([]);
    }
    label(ctx, 'K = 1', box.l - 6, Y(1) + 4, {align: 'right', colour: K[1], font: SERIF, size: 13});
    label(ctx, '0.5', box.l - 6, Y(.5) + 4, {align: 'right', colour: K[1], size: 11});
    for (const {p, q} of done) if (q <= (w < 560 ? 3 : 5) && p / q > 0 && p / q < 1) label(ctx, `${p}/${q}`, X(p / q), box.b + 15, {align: 'center', size: 11, colour: K[3]});
    label(ctx, '0', X(0), box.b + 15, {align: 'center', size: 11}); label(ctx, '1', X(1), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'step Ω →', box.r, h - 2, {align: 'right', size: 12, colour: K[1]});
    label(ctx, '0', box.l - 6, Y(0) + 4, {align: 'right', size: 11});
  });

  let next = 0;
  const run = animate(el, dt => {
    const end = performance.now() + (dt > 100 ? Infinity : 14);
    while (next < list.length && performance.now() < end) { const {p, q} = list[next++]; done.push({p, q, edge: tongue(p, q, levels)}); }
    fig.redraw();
    return next < list.length;
  });
  el.addEventListener('onscreen', () => run.start());
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
