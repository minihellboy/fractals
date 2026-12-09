// Let the cells shrink. Left: the count N of the comb at the point x against the ratio R/r, on logarithmic axes,
// for the cells r = 2^-6, …, 2^-50 and one θ. The points fall on a line; its slope is the exponent. Right: the
// slope for every θ, which is the pointwise Assouad spectrum of the comb at x, with the measured slope as a dot.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../../../article.mjs';
import {combSeries, combSpectrum, fitSlope} from '../engine.mjs';

const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', two = n => '2' + String(n).split('').map(c => SUP[c]).join('');

export function build(el, {theta = .25} = {}) {
  const state = {theta, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  const measure = () => { const series = combSeries(state.theta, {step: 2}); return {series, fit: fitSlope(series.filter(p => p.u >= 30))}; };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .46, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {series, fit} = measure(), compact = w < 520, half = w * (compact ? .52 : .56);
    // left: the count against the ratio
    const L = {l: 46, r: half, t: 14, b: h - 34}, first = series[0], x1 = series.at(-1).x * 1.04;
    const A = axes(ctx, L, {x0: 0, x1, y0: 0, y1: first.y + 2 * (x1 - first.x)});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(L.l, L.t, L.r - L.l, L.b - L.t);
    const stepX = x1 > 30 ? 10 : x1 > 12 ? 5 : 2;
    for (let x = 0; x <= x1; x += stepX) label(ctx, two(x), A.X(x), L.b + 15, {align: 'center', size: 11});
    for (let y = 0; y <= A.invY(L.t); y += 2 * stepX) label(ctx, two(y), L.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, compact ? 'R / r →' : 'window over cell, R / r →', L.r - 4, L.b - 8, {align: 'right', size: 11.5});
    label(ctx, compact ? 'N' : 'occupied cells N', L.l + 6, L.t + 15, {size: 11.5});
    ctx.save(); ctx.beginPath(); ctx.rect(L.l, L.t, L.r - L.l, L.b - L.t); ctx.clip();
    // the two extreme slopes, from the first point
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    for (const s of [1, 2]) { ctx.beginPath(); ctx.moveTo(A.X(first.x), A.Y(first.y)); ctx.lineTo(A.X(x1), A.Y(first.y + s * (x1 - first.x))); ctx.stroke(); }
    ctx.setLineDash([]);
    // the fitted line and the counts
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 's' ? 3.6 : 2.2; ctx.beginPath(); ctx.moveTo(A.X(0), A.Y(fit.at(0))); ctx.lineTo(A.X(x1), A.Y(fit.at(x1))); ctx.stroke();
    ctx.fillStyle = K[0]; for (const p of series) { ctx.beginPath(); ctx.arc(A.X(p.x), A.Y(p.y), 2.6, 0, 7); ctx.fill(); }
    ctx.restore();
    const mid = first.x + (x1 - first.x) * .72;
    label(ctx, compact ? 'slope 2' : 'slope 2: a full window', A.X(mid) - 8, A.Y(first.y + 2 * (mid - first.x)) - 4, {align: 'right', size: 11});
    label(ctx, compact ? 'slope 1' : 'slope 1: one line', A.X(x1) - 6, A.Y(first.y + (x1 - first.x)) + 46, {align: 'right', size: 11});
    // right: the slope for every θ
    const B = {l: half + 46, r: w - 12, t: 14, b: h - 34}, C = axes(ctx, B, {x0: 0, x1: 1, y0: 1, y1: 2.12});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (const y of [1, 1.5, 2]) { label(ctx, y === 1.5 ? '1.5' : String(y), B.l - 6, C.Y(y) + 4, {align: 'right', size: 11}); if (y > 1) { ctx.beginPath(); ctx.moveTo(B.l, C.Y(y)); ctx.lineTo(B.r, C.Y(y)); ctx.stroke(); } }
    for (const x of [0, .5, 1]) label(ctx, String(x), C.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'θ', (B.l + B.r) / 2 + 30, B.b + 16, {align: 'center', colour: INK, font: SERIF, size: 15});
    label(ctx, compact ? 'slope' : 'the slope for every θ', B.l + 6, B.b - 8, {size: 11.5});
    ctx.strokeStyle = INK; ctx.lineWidth = 1.9; ctx.beginPath();
    for (let i = 1; i <= 196; i++) { const t = i / 200; i > 1 ? ctx.lineTo(C.X(t), C.Y(combSpectrum(t))) : ctx.moveTo(C.X(t), C.Y(combSpectrum(t))); }
    ctx.stroke();
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'theta' ? 2.4 : 1.2; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(C.X(state.theta), B.b); ctx.lineTo(C.X(state.theta), B.t); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(C.X(state.theta), C.Y(Math.min(2.1, fit.slope)), state.lit === 's' ? 7.5 : 5.5, 0, 7); ctx.fill();
  });

  const outs = readout(el, [['s', 'Measured slope <i class="k3">s</i> ='], ['f', 'The formula gives']]);
  const report = () => { outs.s.textContent = measure().fit.slope.toFixed(2); outs.f.textContent = combSpectrum(state.theta).toFixed(2); };
  const ts = slider(el.querySelector('.fig-controls'), {label: '<i>θ</i>', min: .05, max: .85, step: .01, value: state.theta, format: v => v.toFixed(2), play: 9,
    oninput: v => { state.theta = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) { if (o.theta !== undefined) { state.theta = o.theta; ts.setValue(o.theta); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
