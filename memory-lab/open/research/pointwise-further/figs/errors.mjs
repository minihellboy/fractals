// The exact least error of a window mean on the grid, for the cell sizes 2^-6, …, 2^-16, against the cell size on
// logarithmic axes. The points fall on a line whose slope is the exponent Λ of the crossing. The dashed lines show
// the slopes of the full plane and of one segment.
import {canvasIn, slider, choice, readout, axes, label, K, MUTED, LINE, PAPER} from '../../../../article.mjs';
import {SETS, crossing, classicalRate, lineRows, bestError, measuredRate} from '../engine.mjs';

const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', two = n => '2⁻' + String(n).split('').map(c => SUP[c]).join('');
const NAMES = [['lines1', 'Comb, heights 1/<i>n</i>'], ['lines2', 'Heights 1/<i>n</i>²'], ['segment', 'One segment'], ['plane', 'Full plane']];
const rowsOf = (key, u) => key === 'plane' ? 'plane' : key === 'segment' ? null : lineRows(u, SETS[key].p);

export function build(el, {set = 'lines2', alpha = 1.5} = {}) {
  const state = {set, alpha, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  let cache = null;
  const series = () => {
    const key = `${state.set}/${state.alpha}`;
    if (!cache || cache.key !== key) {
      const points = [];
      for (let u = 6; u <= 16; u++) points.push({u, y: -Math.log2(bestError(u, state.alpha, rowsOf(state.set, u)).error)});
      cache = {key, points, slope: measuredRate(state.set, state.alpha), rate: crossing(state.alpha, SETS[state.set].G).rate};
    }
    return cache;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {points, rate} = series(), compact = w < 480, B = {l: 46, r: w - 12, t: 14, b: h - 36};
    const first = points[0], last = points.at(-1), top = Math.max(last.y, first.y + 10 * classicalRate(2, state.alpha)) * 1.06 + .5;
    const A = axes(ctx, B, {x0: 5.4, x1: 16.6, y0: Math.min(0, first.y - 1), y1: top});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (let u = 6; u <= 16; u += 2) label(ctx, two(u), A.X(u), B.b + 15, {align: 'center', size: 11});
    const stepY = top > 24 ? 8 : top > 12 ? 4 : 2;
    for (let y = 0; y <= top; y += stepY) { label(ctx, y ? two(y) : '1', B.l - 6, A.Y(y) + 4, {align: 'right', size: 11}); ctx.beginPath(); ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); ctx.stroke(); }
    label(ctx, compact ? 'cell size r →' : 'smaller cells: cell size r →', B.r - 4, B.b + 30, {align: 'right', size: 11.5});
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    // the slopes of the full plane and of one segment, from the first point
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    const refs = [['the full plane', classicalRate(2, state.alpha)], ['one segment', classicalRate(1, state.alpha)]];
    for (const [, s] of refs) { ctx.beginPath(); ctx.moveTo(A.X(first.u), A.Y(first.y)); ctx.lineTo(A.X(16.6), A.Y(first.y + s * (16.6 - first.u))); ctx.stroke(); }
    ctx.setLineDash([]);
    // the line with the slope Λ through the last point, and the exact errors
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'rate' ? 3.8 : 2.2; ctx.beginPath();
    ctx.moveTo(A.X(5.4), A.Y(last.y - rate * (last.u - 5.4))); ctx.lineTo(A.X(16.6), A.Y(last.y + rate * (16.6 - last.u))); ctx.stroke();
    ctx.fillStyle = K[0]; for (const p of points) { ctx.beginPath(); ctx.arc(A.X(p.u), A.Y(p.y), 3.2, 0, 7); ctx.fill(); }
    ctx.restore();
    const title = compact ? 'least error' : 'least error of a window mean (smaller upward)';
    ctx.font = ` 11.5px Geist, system-ui, sans-serif`; ctx.fillStyle = PAPER; ctx.fillRect(B.l + 2, B.t + 3, ctx.measureText(title).width + 9, 18);
    label(ctx, title, B.l + 6, B.t + 16, {size: 11.5});
    if (!compact) {
      label(ctx, refs[0][0], A.X(15.6), A.Y(first.y + refs[0][1] * (15.6 - first.u)) - 7, {align: 'right', size: 11});
      label(ctx, refs[1][0], A.X(15.6), A.Y(first.y + refs[1][1] * (15.6 - first.u)) + 15, {align: 'right', size: 11});
    }
  });

  const outs = readout(el, [['slope', 'Slope of the exact errors, 2⁻¹² to 2⁻¹⁶ ='], ['rate', 'The crossing gives <i class="k3">Λ</i> =']]);
  const report = () => { const s = series(); outs.slope.textContent = s.slope.toFixed(3); outs.rate.textContent = s.rate.toFixed(3); };
  const controls = el.querySelector('.fig-controls');
  const sets = choice(controls, NAMES, state.set, v => { state.set = v; report(); fig.redraw(); }, 'The set');
  const as = slider(controls, {label: 'Smoothness <i>α</i>', min: .1, max: 3, step: .05, value: state.alpha, format: v => v.toFixed(2),
    oninput: v => { state.alpha = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) {
      if (o.set !== undefined) { state.set = o.set; sets.select(o.set); }
      if (o.alpha !== undefined) { state.alpha = o.alpha; as.setValue(o.alpha); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
