// Arnold tongues: each step p/q of the staircase, drawn for every bend K from 0 (bottom) to 1 (top). At K = 0 a
// tongue is one point, the fraction; it widens as K grows. The edges come from the engine (stepEdges, exact to 1e-7)
// and are drawn one tongue at a time, the simplest fractions first. No controls.
import {canvasIn, animate, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {farey, tongue} from '../engine-rotation.mjs';

export function build(el, {qMax = 8, levels = 32} = {}) {
  const list = farey(qMax).sort((a, b) => a.q - b.q), done = [];
  const state = {lit: null, hover: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  let plot = null;

  // Find which tongue (if any) contains (omega, K) by linear interpolation between adjacent K levels.
  const hitTongue = (omega, k) => {
    for (const t of done) {
      const e = t.edge; if (!e.length) continue;
      const u = Math.max(0, Math.min(e.length - 1, k * (e.length - 1)));
      const i = Math.min(e.length - 2, Math.floor(u)), f = u - i;
      const lo = e[i].left + (e[i + 1].left - e[i].left) * f;
      const hi = e[i].right + (e[i + 1].right - e[i].right) * f;
      if (omega >= lo && omega <= hi) return {p: t.p, q: t.q, width: hi - lo};
    }
    return null;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 50, r: w - 12, t: 22, b: h - 34}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: 1});
    plot = {box, X, Y};
    const hit = state.hover ? hitTongue(state.hover.omega, state.hover.K) : null;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    for (const {p, q, edge} of done) {
      const active = hit && hit.p === p && hit.q === q;
      ctx.fillStyle = active ? K[1] : K[3];
      ctx.globalAlpha = active ? .72 : Math.max(.25, 1 - (q - 1) * .11) * (state.lit === 'q' ? 1 : .85);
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
    for (const {p, q} of done) if (q <= (w < 560 ? 3 : 5) && p / q > 0 && p / q < 1) label(ctx, `${p}/${q}`, X(p / q), box.b + 14, {align: 'center', size: 11, colour: K[3]});
    label(ctx, '0', X(0), box.b + 14, {align: 'center', size: 11}); label(ctx, '1', X(1), box.b + 14, {align: 'center', size: 11});
    label(ctx, 'step Ω →', box.r, h - 3, {align: 'right', size: 12, colour: K[1], weight: state.lit === 'Omega' ? '600' : ''});
    label(ctx, '0', box.l - 6, Y(0) + 4, {align: 'right', size: 11});
    if (state.hover) {
      const {omega, K: k} = state.hover, px = X(omega), py = Y(k);
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(px, py, 3.2, 0, 7); ctx.fill();
      const info = hit ? `tongue ${hit.p}/${hit.q} at K = ${k.toFixed(2)} (width ${hit.width.toFixed(3)})` : `Ω = ${omega.toFixed(3)}, K = ${k.toFixed(2)} (outside q ≤ ${qMax})`;
      label(ctx, info, box.r, box.t - 6, {align: 'right', size: 11.5, colour: hit ? K[1] : MUTED});
    }
  });

  const probe = e => {
    if (!plot) return;
    const rect = fig.canvas.getBoundingClientRect(), x = e.clientX - rect.left, y = e.clientY - rect.top;
    const {box} = plot;
    if (x < box.l || x > box.r || y < box.t || y > box.b) { state.hover = null; fig.redraw(); return; }
    state.hover = {omega: (x - box.l) / (box.r - box.l), K: (box.b - y) / (box.b - box.t)};
    fig.redraw();
  };
  fig.canvas.addEventListener('pointermove', probe);
  fig.canvas.addEventListener('pointerdown', probe);
  fig.canvas.addEventListener('pointerleave', () => { state.hover = null; fig.redraw(); });

  let next = 0;
  const run = animate(el, dt => {
    const end = performance.now() + (dt > 100 ? Infinity : 14);
    while (next < list.length && performance.now() < end) { const {p, q} = list[next++]; done.push({p, q, edge: tongue(p, q, levels)}); }
    fig.redraw();
    return next < list.length;
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
