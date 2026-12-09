// "Put a power law on trial": the opening small multiples, and the drawing helpers that the other figures of the
// chapter share. One panel draws the same three curves (a power law, an exponential and a broken power law) on one
// kind of axes: linear, semilog or log–log. Each kind of axes straightens a different curve.
import {canvasIn, label, K, INK, MUTED, LINE, FAINT, RED, SERIF, SANS} from '../../article.mjs';
import {value, CURVES} from '../engine-trial.mjs';

// The colours of the chapter: the power law and the sample (k1), the true exponent (k2), slopes and the
// maximum-likelihood estimate (k3), the break and the probe (k4). Red marks a curve or a line that misleads.
export const COLOUR = {power: K[0], exponential: RED, broken: K[3]};
export const NAME = {power: 'power law', exponential: 'exponential', broken: 'broken power law'};
export const KINDS = ['power', 'exponential', 'broken'];

// A number with a true minus sign.
export const fmt = (v, d = 2) => (Math.abs(v) < .5 * 10 ** -d ? 0 : v).toFixed(d).replace('-', '−');
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const pow10 = k => k === 0 ? '1' : k === 1 ? '10' : k === 2 ? '100' : k === 3 ? '1000' : '10' + [...String(k)].map(c => SUP[c]).join('');
export const groupDigits = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ',');

// Map between values and pixels, on a linear or a logarithmic scale. For a log scale, lo and hi are the values
// (not their logarithms).
export function scale(lo, hi, p0, p1, log) {
  const f = log ? Math.log10 : v => v, a = f(lo), b = f(hi);
  const to = v => p0 + (f(v) - a) / (b - a) * (p1 - p0);
  to.inv = p => { const t = a + (p - p0) / (p1 - p0) * (b - a); return log ? 10 ** t : t; };
  return to;
}

// A frame with grid lines: at each decade on a log scale, at the given ticks on a linear scale.
export function frame(ctx, box, X, Y, {xs, ys, xlabel = '', ylabel = '', xfmt = String, yfmt = String, small = false}) {
  const size = small ? 10.5 : 11.5;
  ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
  const xStep = xs.length > 7 ? Math.ceil(xs.length / 5) : 1;
  const yStep = ys.length > 8 ? Math.ceil(ys.length / 6) : 1;
  xs.forEach((v, i) => {
    const px = Math.round(X(v)) + .5; ctx.beginPath(); ctx.moveTo(px, box.t); ctx.lineTo(px, box.b); ctx.stroke();
    if (i % xStep === 0 || i === xs.length - 1) {
      ctx.font = `${size}px ${SANS}`; const half = ctx.measureText(xfmt(v)).width / 2;
      label(ctx, xfmt(v), Math.min(px, box.r + 8 - half), box.b + 14, {align: 'center', size});
    }
  });
  ys.forEach((v, i) => {
    const py = Math.round(Y(v)) + .5; ctx.beginPath(); ctx.moveTo(box.l, py); ctx.lineTo(box.r, py); ctx.stroke();
    if (i % yStep === 0 || i === ys.length - 1) label(ctx, yfmt(v), box.l - 5, py + 4, {align: 'right', size});
  });
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l + .5, box.t + .5, box.r - box.l, box.b - box.t);
  if (xlabel) label(ctx, xlabel, box.r, box.b + (small ? 27 : 30), {align: 'right', size, font: SERIF});
  if (ylabel) label(ctx, ylabel, box.l + 6, box.t + 15, {size: small ? 13 : 14, font: SERIF, colour: INK});
}
export const decades = (lo, hi) => { const out = []; for (let k = Math.ceil(Math.log10(lo) - 1e-9); k <= Math.floor(Math.log10(hi) + 1e-9); k++) out.push(10 ** k); return out; };
export const decadeLabel = v => pow10(Math.round(Math.log10(v)));

// Stroke a function over [a, b], sampled evenly in the pixel coordinate, clipped to the box.
export function curve(ctx, box, X, Y, f, a, b, {colour = INK, width = 1.8, dash = []} = {}) {
  ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath();
  const p0 = X(a), p1 = X(b), steps = Math.max(40, Math.ceil(Math.abs(p1 - p0)));
  let started = false;
  for (let i = 0; i <= steps; i++) {
    const x = X.inv(p0 + (p1 - p0) * i / steps), y = f(x), py = Y(y);
    if (!Number.isFinite(py)) { started = false; continue; }
    const cy = Math.max(box.t - 400, Math.min(box.b + 400, py));
    started ? ctx.lineTo(X(x), cy) : ctx.moveTo(X(x), cy); started = true;
  }
  ctx.stroke(); ctx.restore();
}

// The empirical complementary distribution of a sorted sample, as dots: the value of rank i from the top has
// P = i/n. A dot is drawn only where it moves at least `gap` pixels from the last one, so 100,000 values stay cheap.
export function ccdfDots(ctx, xs, X, Y, {colour = K[0], r = 1.7, gap = 1.6} = {}) {
  const n = xs.length; let lx = -1e9, ly = -1e9;
  ctx.fillStyle = colour;
  for (let j = n - 1; j >= 0; j--) {
    const px = X(xs[j]), py = Y((n - j) / n);
    if (Math.abs(px - lx) + Math.abs(py - ly) < gap) continue;
    lx = px; ly = py; ctx.beginPath(); ctx.arc(px, py, r, 0, 7); ctx.fill();
  }
}

const VIEWS = {
  // where each curve gets its name: [x, offset right, offset down]
  linear: {title: 'Linear axes', xlog: false, ylog: false, xs: [0, 50, 100], ys: [0, .5, 1], at: {power: [9, 6, -6], exponential: [9, 6, -6], broken: [9, 6, -6]}},
  semilog: {title: 'Semilog axes', xlog: false, ylog: true, xs: [0, 50, 100], ys: [1e-3, 1e-2, .1, 1], at: {power: [52, 4, -8], exponential: [40, 6, -8], broken: [60, -4, 18]}},
  loglog: {title: 'Log–log axes', xlog: true, ylog: true, xs: [1, 10, 100], ys: [1e-3, 1e-2, .1, 1], at: {power: [4.5, 6, -6], exponential: [20, 6, -10], broken: [4.5, 6, -6]}},
};

export function build(el, {axes = 'loglog'} = {}) {
  const view = VIEWS[axes], state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-head"><b>${view.title}</b></div><div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .8, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 10, t: 10, b: h - 34};
    const X = scale(view.xlog ? 1 : 0, 100, box.l, box.r, view.xlog), Y = scale(view.ylog ? 1e-3 : 0, view.ylog ? 1 : 1.05, box.b, box.t, view.ylog);
    frame(ctx, box, X, Y, {xs: view.xs, ys: view.ys, xlabel: 'x', small: true,
      xfmt: v => view.xlog ? decadeLabel(v) : String(v), yfmt: v => view.ylog ? decadeLabel(v) : String(v)});
    const straight = {linear: null, semilog: 'exponential', loglog: 'power'}[axes];
    for (const kind of KINDS) {
      const lit = state.lit === kind, dim = KINDS.includes(state.lit) && !lit;
      ctx.globalAlpha = dim ? .3 : 1;
      curve(ctx, box, X, Y, x => value(kind, x), 1, 100, {colour: COLOUR[kind], width: lit ? 3.2 : kind === straight ? 2.4 : 1.7});
      const [lx, dx, dy] = view.at[kind];
      label(ctx, NAME[kind].replace(' power law', ''), X(lx) + dx, Y(value(kind, lx)) + dy, {colour: COLOUR[kind], size: 11.5, align: dx < 0 ? 'right' : 'left'});
    }
    ctx.globalAlpha = 1;
    // the break of the broken power law
    const x0 = CURVES.broken.x0, big = state.lit === 'x0';
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(x0), Y(value('broken', x0)), big ? 5.5 : 3.6, 0, 7); ctx.fill();
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
