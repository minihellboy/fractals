// Three slopes at the tip of a cusp, the region 0 ≤ y ≤ t^a. Left: the cusp, a grid of cells and the window around
// the tip. Right: the count for fine cells against the size of the window, on logarithmic axes. The points fall on a
// line with the slope 1 + a, the window slope. A full window would give the slope 2.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, FAINT} from '../../../../article.mjs';
import {cuspCount, cuspGrowth} from '../engine.mjs';

const COARSE = 5, FINE = 20;                 // the cells of the picture, and the cells of the counts
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', two = n => '2' + String(n).split('').map(c => SUP[c]).join('');

export function build(el, {a = 2, v = 2} = {}) {
  const state = {a, v, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  let cache = null;
  const counts = () => {
    if (!cache || cache.a !== state.a) cache = {a: state.a, points: [1, 2, 3, 4, 5].map(w => ({v: w, y: Math.log2(cuspCount(FINE, w, state.a).N)}))};
    return cache.points;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const compact = w < 520, S = Math.min(h - 8, w * .46), ox = 4, oy = 4, lo = -.12, span = 1.12;
    const X = x => ox + (x - lo) / span * S, Y = y => oy + S - (y - lo) / span * S, n = 2 ** COARSE, cell = 1 / n, R = 2 ** -state.v;
    // the picture: the occupied cells in the window, the grid, the cusp, the window, the tip
    ctx.save(); ctx.beginPath(); ctx.rect(ox, oy, S, S); ctx.clip();
    ctx.fillStyle = K[2]; ctx.globalAlpha = .32;
    for (let i = 0; i < n * R; i++) { const rows = Math.floor(((i + 1) * cell) ** state.a / cell - 1e-9) + 1; ctx.fillRect(X(i * cell), Y(rows * cell), X(cell) - X(0), Y(0) - Y(rows * cell)); }
    ctx.globalAlpha = 1;
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1; ctx.beginPath();
    for (let i = -4; i <= n; i++) { const p = Math.round(X(i * cell)) + .5, q = Math.round(Y(i * cell)) + .5; ctx.moveTo(p, oy); ctx.lineTo(p, oy + S); ctx.moveTo(ox, q); ctx.lineTo(ox + S, q); }
    ctx.stroke();
    ctx.fillStyle = INK; ctx.globalAlpha = .82; ctx.beginPath(); ctx.moveTo(X(0), Y(0));
    for (let i = 0; i <= 100; i++) ctx.lineTo(X(i / 100), Y((i / 100) ** state.a));
    ctx.lineTo(X(1), Y(0)); ctx.closePath(); ctx.fill(); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'window' ? 3.6 : 2.2; ctx.strokeRect(X(-R), Y(R), X(R) - X(-R), Y(-R) - Y(R));
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(0), Y(0), 5, 0, 7); ctx.fill();
    ctx.restore();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(ox + .5, oy + .5, S - 1, S - 1);
    // the plot: the count against the window
    const B = {l: ox + S + 50, r: w - 10, t: 14, b: h - 40}, pts = counts(), y1 = pts[0].y + 1, y0 = pts.at(-1).y - 1.5;
    const A = axes(ctx, B, {x0: -5.5, x1: -.5, y0, y1});
    ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (let x = -5; x <= -1; x += compact ? 2 : 1) label(ctx, '2⁻' + SUP[-x], A.X(x), B.b + 15, {align: 'center', size: 11});
    for (let y = Math.ceil(y0 / 4) * 4; y <= y1; y += 4) label(ctx, two(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, compact ? 'window R →' : 'larger window: R →', (B.l + B.r) / 2, B.b + 30, {align: 'center', size: 11.5});
    label(ctx, compact ? 'N' : 'cells in the window N', B.l + 6, B.t + 15, {size: 11.5});
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    const here = pts[state.v - 1];
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(A.X(-5.5), A.Y(here.y + 2 * (-5.5 + here.v))); ctx.lineTo(A.X(-.5), A.Y(here.y + 2 * (-.5 + here.v))); ctx.stroke(); ctx.setLineDash([]);
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'window' ? 3.6 : 2.2; ctx.beginPath();
    ctx.moveTo(A.X(-5.5), A.Y(here.y + (1 + state.a) * (-5.5 + here.v))); ctx.lineTo(A.X(-.5), A.Y(here.y + (1 + state.a) * (-.5 + here.v))); ctx.stroke();
    ctx.fillStyle = INK; for (const p of pts) { ctx.beginPath(); ctx.arc(A.X(-p.v), A.Y(p.y), 3, 0, 7); ctx.fill(); }
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(A.X(-here.v), A.Y(here.y), 5.5, 0, 7); ctx.fill();
    ctx.restore();
    if (!compact) label(ctx, 'dashed: slope 2, a full window', B.r - 8, B.b - 10, {align: 'right', size: 11});
    label(ctx, 'the cusp', X(.8), Y(.16), {align: 'center', colour: '#fffefa', size: 11.5});
    label(ctx, 'window', Math.max(X(-R), ox) + 6, Y(R) + 14, {colour: K[0], size: 11});
  });

  const outs = readout(el, [['factor', 'Twice the window: the count grows by the factor'], ['slope', 'Window slope ='], ['estimate', 'Estimate of dimension from the distances =']]);
  const report = () => {
    const g = cuspGrowth(FINE, state.v, state.a);
    outs.factor.textContent = (2 ** g).toFixed(2); outs.slope.textContent = g.toFixed(2); outs.estimate.textContent = cuspCount(FINE, state.v, state.a).estimate.toFixed(2);
  };
  const controls = el.querySelector('.fig-controls');
  const as = slider(controls, {label: 'Exponent of the cusp <i>a</i>', min: 1, max: 3, step: .25, value: state.a, format: v => String(v),
    oninput: v => { state.a = v; report(); fig.redraw(); }});
  const vs = slider(controls, {label: 'Window <i class="k1">R</i>', min: 1, max: 4, step: 1, value: 5 - state.v, format: v => `1/${2 ** (5 - v)}`,
    oninput: v => { state.v = 5 - v; report(); fig.redraw(); }});
  report();
  return {
    set(o) {
      if (o.a !== undefined) { state.a = o.a; as.setValue(o.a); }
      if (o.v !== undefined) { state.v = o.v; vs.setValue(5 - o.v); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
