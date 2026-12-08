// "Symmetry under zoom", the profile f(x) = x^α P(log₃ x) with α = 1/2 and P(t) = 1 + 0.3 cos 2πt. Blue: f. Green
// dashed: the trend x^α. Ochre: the copy b^(−α) f(bx), the graph zoomed by b sideways and by b^α upward. Purple: the
// tops of the wiggles, at x = 3^k. On log–log axes the copy is f moved along the trend line; it fits when the move is
// a whole number of wiggles, that is when b is a power of 3.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {PROFILE, profile, profileCopy, profileMismatch, zoomOf, log3} from '../engine-symmetry.mjs';

const U_TOP = 2;
const bText = u => { const k = Math.round(u); return Math.abs(u - k) < 1e-9 ? String(3 ** k) : zoomOf(u).toFixed(3); };

export function build(el, {b = 2, axes = 'log'} = {}) {
  const state = {u: log3(b), axes, lit: null};
  const cap = el.querySelector('figcaption');
  const before = node => { cap ? cap.before(node) : el.append(node); return node; };
  const box = before(Object.assign(document.createElement('div'), {className: 'fig-canvas'}));

  const fig = canvasIn(box, .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const log = state.axes === 'log', b = zoomOf(state.u), a = PROFILE.alpha;
    const P = {l: 46, r: w - 12, t: 12, b: h - 30};
    // log–log: x from 3^−4 to 3, y from 3^−2.4 to 3^0.9 (base 3 logarithms); linear: x from 0 to 1, y from 0 to 1.4
    const xr = log ? [-4, 1] : [0, 1], yr = log ? [-2.3, .9] : [0, 1.4];
    const tx = x => log ? log3(x) : x, ty = y => log ? log3(y) : y;
    const X = x => P.l + (tx(x) - xr[0]) / (xr[1] - xr[0]) * (P.r - P.l), Y = y => P.b - (ty(y) - yr[0]) / (yr[1] - yr[0]) * (P.b - P.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(P.l, P.t, P.r - P.l, P.b - P.t);
    if (log) {
      for (let k = -4; k <= 1; k++) label(ctx, k === 0 ? '1' : k > 0 ? '3' : `1/${3 ** -k}`, X(3 ** k), P.b + 15, {align: 'center', size: 11});
      for (let k = -2; k <= 0; k++) label(ctx, k === 0 ? '1' : `1/${3 ** -k}`, P.l - 6, Y(3 ** k) + 4, {align: 'right', size: 11});
    } else {
      for (const x of [0, .5, 1]) label(ctx, String(x), X(x), P.b + 15, {align: 'center', size: 11});
      for (const y of [0, .5, 1]) label(ctx, String(y), P.l - 6, Y(y) + 4, {align: 'right', size: 11});
    }
    label(ctx, log ? 'x (log scale) →' : 'x →', P.r, h - 2, {align: 'right', size: 11});
    const lo = log ? 3 ** xr[0] : 1e-4, hi = log ? 3 ** xr[1] : 1, N = 900;
    const xs = Array.from({length: N + 1}, (_, i) => log ? lo * (hi / lo) ** (i / N) : lo + (hi - lo) * i / N);
    const path = (g, colour, width, dash = []) => {
      ctx.save(); ctx.beginPath(); ctx.rect(P.l, P.t, P.r - P.l, P.b - P.t); ctx.clip();
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.lineJoin = 'round'; ctx.beginPath();
      xs.forEach((x, i) => i ? ctx.lineTo(X(x), Y(g(x))) : ctx.moveTo(X(x), Y(g(x)))); ctx.stroke(); ctx.restore();
    };
    path(x => x ** a, K[2], state.lit === 'alpha' ? 2.6 : 1.4, [6, 5]);
    path(profile, K[0], state.lit === 'f' ? 4 : 2.6);
    path(x => profileCopy(x, b), K[1], state.lit === 'b' ? 2.8 : 1.6);
    // the tops of the wiggles, at x = 3^k
    ctx.fillStyle = K[3];
    for (let k = -4; k <= 1; k++) { const x = 3 ** k; if (x > hi + 1e-9 || (!log && k < -2)) continue; ctx.beginPath(); ctx.arc(X(x), Y(profile(x)), state.lit === 'lambda' ? 5.5 : 4, 0, 7); ctx.fill(); }
    label(ctx, 'f', P.l + 10, P.t + 16, {colour: K[0], font: SERIF, size: 16});
    label(ctx, 'copy', P.l + 24, P.t + 16, {colour: K[1], size: 12});
    label(ctx, 'trend', P.l + 62, P.t + 16, {colour: K[2], size: 12});
  });

  const controls = before(Object.assign(document.createElement('div'), {className: 'fig-controls'}));
  const us = slider(controls, {label: 'zoom <i class="k2">b</i>', min: 0, max: U_TOP, step: 'any', value: state.u, format: v => `b = ${bText(v)}`, play: 10,
    oninput: v => { state.u = v; report(); fig.redraw(); }});
  const picks = choice(controls, [['log', 'log–log axes'], ['linear', 'linear axes']], state.axes, v => { state.axes = v; fig.redraw(); }, 'Axes');
  const outs = readout(el, [['s', 'shift log<sub>3</sub> <i class="k2">b</i> ='], ['d', 'mismatch |sin π log<sub>3</sub> <i class="k2">b</i>| =']]);
  before(el.querySelector('.fig-readout'));
  const report = () => { outs.s.textContent = state.u.toFixed(3); const d = profileMismatch(zoomOf(state.u)); outs.d.textContent = (d < 5e-10 ? 0 : d).toFixed(3); };
  report();
  return {
    set(o) {
      if (o.b !== undefined) { state.u = log3(o.b); us.setValue(state.u); }
      if (o.axes) { state.axes = o.axes; picks.select(o.axes); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
