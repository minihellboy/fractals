// Why blood vessels use Δ = 3 (Murray 1926). The cost per unit length of a vessel of diameter d that carries the
// flow Q: pumping, ∝ Q²/d⁴ (Poiseuille), plus keeping the blood, ∝ d². Their sum has one minimum, at d*. As Q
// changes the minimum moves along the purple curve, and Q/d*³ stays the same: the flow is proportional to d*³.
// Units: Murray's cost 8ηQ²/(πr⁴) + bπr² with r = d/2, b = 1 and η = π²/1024, so that d* = Q^(1/3).
import {canvasIn, animate, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {murrayCost, murrayRadius} from '../engine-branch.mjs';

export const ETA = Math.PI ** 2 / 1024, BLOOD = 1;
export const pumping = (d, Q) => 8 * ETA * Q * Q / (Math.PI * (d / 2) ** 4);
export const keeping = d => BLOOD * Math.PI * (d / 2) ** 2;
export const best = Q => 2 * murrayRadius(Q, ETA, BLOOD);
const cost = (d, Q) => murrayCost(d / 2, Q, ETA, BLOOD);
const D1 = 2.2, C1 = 3.2;

export function build(el, {Q = 1} = {}) {
  const state = {Q, target: Q, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 14, t: 14, b: h - 34}, {X, Y} = axes(ctx, box, {x0: 0, x1: D1, y0: 0, y1: C1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const c of [1, 2, 3]) { ctx.beginPath(); ctx.moveTo(box.l, Y(c)); ctx.lineTo(box.r, Y(c)); ctx.stroke(); label(ctx, String(c), box.l - 6, Y(c) + 4, {align: 'right'}); }
    ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const d of [0, .5, 1, 1.5, 2]) label(ctx, String(d), X(d), box.b + 15, {align: 'center'});
    label(ctx, 'diameter d →', box.r, h - 4, {align: 'right', colour: K[0]});
    label(ctx, 'cost per unit length', box.l + 6, box.t + 14, {colour: MUTED});

    const Q = state.Q, ds = best(Q);
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    const curve = (f, colour, width, dash) => {
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath();
      for (let i = 0; i <= 300; i++) { const d = .05 + (D1 - .05) * i / 300, y = Math.min(C1 * 2, f(d)); i ? ctx.lineTo(X(d), Y(y)) : ctx.moveTo(X(d), Y(y)); }
      ctx.stroke(); ctx.setLineDash([]);
    };
    // the path of the minimum as Q changes
    ctx.strokeStyle = K[3]; ctx.globalAlpha = .6; ctx.lineWidth = 1.4; ctx.setLineDash([2, 3]); ctx.beginPath();
    for (let i = 0; i <= 100; i++) { const q = .02 + 4 * i / 100, d = best(q); i ? ctx.lineTo(X(d), Y(cost(d, q))) : ctx.moveTo(X(d), Y(cost(d, q))); }
    ctx.stroke(); ctx.setLineDash([]); ctx.globalAlpha = 1;
    curve(d => pumping(d, Q), K[1], state.lit === 'Q' ? 2.6 : 1.6, [6, 4]);
    curve(keeping, INK, 1.6, [2, 3]);
    curve(d => cost(d, Q), K[2], state.lit === 'cost' ? 4 : 2.8, []);
    ctx.restore();

    // the minimum
    const cy = Y(cost(ds, Q));
    ctx.strokeStyle = K[3]; ctx.lineWidth = 1; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(X(ds), cy); ctx.lineTo(X(ds), box.b); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(ds), cy, state.lit === 'dstar' ? 7.5 : 5.5, 0, 7); ctx.fill();
    label(ctx, 'd*', X(ds) + 6, box.b - 6, {colour: K[3], font: SERIF, size: 16});

    // names on the curves (solve d on the pumping curve at clamped yp so the label never crosses it)
    const yp = Math.min(2.3, pumping(Math.max(.3, .62 * ds), Q));
    const dp = Math.pow(8 * ETA * Q * Q / (Math.PI * yp), .25) * 2;
    const leftPump = dp > .85;
    label(ctx, 'pumping ∝ Q²/d⁴', leftPump ? X(dp) - 8 : X(dp) + 8, Y(yp) + 4, {align: leftPump ? 'right' : 'left', colour: K[1]});
    label(ctx, 'keeping ∝ d²', X(1.45) + 10, Y(keeping(1.45)) + 16, {colour: INK});
    const dsum = Math.min(D1 - .45, ds + .45);
    if (cost(dsum, Q) < C1 - .1) label(ctx, 'sum', X(dsum) - 10, Y(cost(dsum, Q)) - 8, {align: 'right', colour: K[2], weight: 600});
    if (w > 520) label(ctx, 'minimum for each Q', X(best(3.6)) - 4, Y(cost(best(3.6), 3.6)) + 4, {align: 'right', colour: K[3], size: 11.5});
  });

  const outs = readout(el, [['dstar', 'best diameter <i class="k4">d*</i>'], ['ratio', '<i class="k2">Q</i> / <i class="k4">d*</i>³'], ['half', 'pumping ÷ keeping at <i class="k4">d*</i>']]);
  const report = () => {
    const ds = best(state.Q);
    outs.dstar.textContent = ds.toFixed(3);
    outs.ratio.textContent = (state.Q / ds ** 3).toFixed(3);
    outs.half.textContent = (pumping(ds, state.Q) / keeping(ds)).toFixed(3);
  };
  const qs = slider(el.querySelector('.fig-controls'), {label: 'flow <i class="k2">Q</i>', min: .2, max: 3, step: .01, value: state.Q, format: v => v.toFixed(2), play: 8,
    oninput: v => { state.Q = state.target = v; report(); fig.redraw(); }});
  // a value from the text moves the minimum there smoothly
  const glide = animate(el, dt => {
    const gap = state.target - state.Q;
    state.Q = Math.abs(gap) < 1e-3 || dt > 1 ? state.target : state.Q + gap * Math.min(1, dt * 5);
    report(); fig.redraw();
    return state.Q !== state.target;
  });
  report();
  const cap = el.querySelector(':scope > figcaption'); if (cap) el.append(cap);
  return {
    set(o) { if (o.Q !== undefined) { state.target = o.Q; qs.setValue(o.Q); glide.start(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
