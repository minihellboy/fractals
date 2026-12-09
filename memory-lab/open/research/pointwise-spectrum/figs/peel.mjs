// Most points of the comb are ordinary. The count against the ratio R/r, on logarithmic axes, for the point on the
// bottom segment and for points on the lines at the heights 1/4, 1/16 and 1/64. A point on a line follows the bottom
// point for a while. When its window no longer reaches the bottom, the count falls behind; when the window holds one
// line only, the slope is 1.
import {canvasIn, slider, readout, axes, label, K, MUTED, LINE} from '../../../../article.mjs';
import {combSeries, combCount, combSpectrum} from '../engine.mjs';

const LINES = [4, 16, 64], SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', two = n => '2' + String(n).split('').map(c => SUP[c]).join('');
// the first cell size 2^-u from which the window about a point of the line 1/n0 holds this line only
const alone = (theta, n0) => { for (let u = 2; u <= 400; u++) if (combCount({theta, u, n0}).rows === 1) return u; return null; };

export function build(el, {theta = .25} = {}) {
  const state = {theta, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .52, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const B = {l: 46, r: w - 14, t: 30, b: h - 34}, compact = w < 520;
    const bottom = combSeries(state.theta), x1 = bottom.at(-1).x * 1.03, A = axes(ctx, B, {x0: 0, x1, y0: 0, y1: bottom.at(-1).y * 1.06});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    const stepX = x1 > 30 ? 10 : 5;
    for (let x = 0; x <= x1; x += stepX) label(ctx, two(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    for (let y = 0; y <= A.invY(B.t); y += 2 * stepX) label(ctx, two(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, compact ? 'R / r →' : 'window over cell, R / r →', B.r - 4, B.b - 8, {align: 'right', size: 11.5});
    label(ctx, compact ? 'N' : 'occupied cells N', B.l + 6, B.t + 15, {colour: MUTED, size: 11.5});
    const path = series => { ctx.beginPath(); series.forEach((p, i) => i ? ctx.lineTo(A.X(p.x), A.Y(p.y)) : ctx.moveTo(A.X(p.x), A.Y(p.y))); ctx.stroke(); };
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    LINES.forEach((n0, i) => {
      const series = combSeries(state.theta, {n0});
      ctx.strokeStyle = K[1]; ctx.globalAlpha = state.lit === 'line' ? 1 : .45 + .27 * i; ctx.lineWidth = state.lit === 'line' ? 3 : 2; path(series);
      const u = alone(state.theta, n0), p = u && series.find(q => q.u >= u);
      if (p) { ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(A.X(p.x), A.Y(p.y), 4.5, 0, 7); ctx.fill(); }
      ctx.globalAlpha = 1;

    });
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'bottom' ? 3.8 : 2.6; path(bottom);
    ctx.restore();
    label(ctx, compact ? 'bottom segment' : 'a point on the bottom segment', B.l + 2, 17, {colour: K[0], size: 12, weight: '500'});
    label(ctx, compact ? 'lines 1/4, 1/16, 1/64' : 'points on the lines 1/4, 1/16 and 1/64, from light to dark', B.r, 17, {align: 'right', colour: K[1], size: 12, weight: '500'});
  });

  const outs = readout(el, [['bottom', 'Slope on the bottom segment'], ['line', 'Slope on a line, in the end'], ['alone', 'A point of the line 1/16 sees one line from']]);
  const report = () => {
    outs.bottom.textContent = combSpectrum(state.theta).toFixed(2); outs.line.textContent = '1.00';
    const u = alone(state.theta, 16); outs.alone.innerHTML = u ? `<i>r</i> = 2<sup>−${u}</sup>` : 'smaller cells than these';
  };
  const ts = slider(el.querySelector('.fig-controls'), {label: '<i>θ</i>', min: .15, max: .45, step: .01, value: state.theta, format: v => v.toFixed(2), play: 10,
    oninput: v => { state.theta = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) { if (o.theta !== undefined) { state.theta = o.theta; ts.setValue(o.theta); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
