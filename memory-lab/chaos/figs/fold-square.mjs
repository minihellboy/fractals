// "Stretch and fold": the square of start states after n passes. Top: the plane, with the attractor in grey behind,
// the square where it started (dashed) and its image (blue). Bottom: on a logarithmic scale, the area of the image
// (exactly bⁿ, from the determinant) and the length of its outline (measured on the drawn outline) after each pass.
import {canvasIn, animate, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {HENON, squareImage, polygonLength, orbitPoints} from '../engine-fold.mjs';
import {SQUARE} from './fold-parts.mjs';

export const MAX = 10;
const VIEW = {x0: -1.5, x1: 1.5, y0: -.5, y1: .5};
const LOG = {y0: -6, y1: 2.3};
const minus = s => String(s).replace(/-/g, '−');
const SUP = n => String(n).replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).replace('-', '⁻');
const START_LENGTH = 4 * SQUARE.side;

// The outline after n whole passes; the tolerance is about one pixel of the top panel.
const TOL = .004;
const outlines = [];
export const outlineAfter = n => outlines[n] ||= squareImage('henon', HENON, 3 * n, SQUARE, {tol: TOL});
export const lengthRatio = n => polygonLength(outlineAfter(n)) / START_LENGTH;

export function build(el, {n = 6} = {}) {
  const state = {n: 0, goal: n, t: 0, lit: null, user: false};
  const lengths = [];
  const cloud = orbitPoints('henon', HENON, [0, 0], 40000, 100);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? 1.1 : .7, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const narrow = w < 520;
    const top = {l: 40, r: w - 10, t: 10, b: Math.round(h * (narrow ? .4 : .5))}, P = axes(ctx, top, VIEW);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(top.l, top.t, top.r - top.l, top.b - top.t);
    ctx.beginPath(); ctx.moveTo(P.X(0), top.t); ctx.lineTo(P.X(0), top.b); ctx.moveTo(top.l, P.Y(0)); ctx.lineTo(top.r, P.Y(0)); ctx.stroke();
    for (const v of [-1, 0, 1]) label(ctx, minus(v), P.X(v), top.b + 16, {align: 'center'});
    for (const v of [-.4, 0, .4]) label(ctx, minus(v), top.l - 6, P.Y(v) + 4, {align: 'right'});
    ctx.fillStyle = 'rgba(85, 96, 106, .28)';
    for (let i = 0; i < cloud.count; i++) ctx.fillRect(P.X(cloud.xs[i]) - .5, P.Y(cloud.ys[i]) - .5, 1, 1);
    // where the square started
    const hs = SQUARE.side / 2;
    ctx.setLineDash([3, 3]); ctx.strokeStyle = INK; ctx.strokeRect(P.X(SQUARE.cx - hs), P.Y(SQUARE.cy + hs), P.X(SQUARE.cx + hs) - P.X(SQUARE.cx - hs), P.Y(SQUARE.cy - hs) - P.Y(SQUARE.cy + hs)); ctx.setLineDash([]);
    // its image after n passes
    const o = outlineAfter(state.n);
    ctx.save(); ctx.beginPath(); ctx.rect(top.l, top.t, top.r - top.l, top.b - top.t); ctx.clip();
    ctx.beginPath(); for (let i = 0; i < o.count; i++) i ? ctx.lineTo(P.X(o.xs[i]), P.Y(o.ys[i])) : ctx.moveTo(P.X(o.xs[i]), P.Y(o.ys[i]));
    ctx.closePath(); ctx.fillStyle = 'rgba(49, 94, 180, .25)'; ctx.fill();
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'L' ? 2 : 1.1; ctx.lineJoin = 'round'; ctx.stroke(); ctx.restore();
    label(ctx, state.n ? `the square after ${state.n} pass${state.n > 1 ? 'es' : ''}` : 'the square of start states', top.l + 8, top.t + 16, {colour: K[0]});

    // the plot of area and length against n
    const B = {l: 40, r: w - 10, t: top.b + 34, b: h - 24}, Q = axes(ctx, B, {x0: -.3, x1: MAX + .3, y0: LOG.y0, y1: LOG.y1});
    ctx.strokeStyle = LINE; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.beginPath(); ctx.moveTo(B.l, Q.Y(0)); ctx.lineTo(B.r, Q.Y(0)); ctx.stroke();
    for (const e of [2, 0, -2, -4, -6]) label(ctx, e ? `10${SUP(e)}` : '1', B.l - 6, Q.Y(e) + 4, {align: 'right', size: 11});
    for (let k = 0; k <= MAX; k += 2) label(ctx, String(k), Q.X(k), B.b + 15, {align: 'center', size: 11});
    ctx.fillStyle = 'rgba(32, 38, 42, .06)'; ctx.fillRect(Q.X(state.n) - 7, B.t, 14, B.b - B.t);
    // area: bⁿ, a straight line
    const litB = state.lit === 'b' || state.lit === 'area';
    ctx.strokeStyle = K[2]; ctx.lineWidth = litB ? 2.6 : 1.5; ctx.beginPath(); ctx.moveTo(Q.X(0), Q.Y(0)); ctx.lineTo(Q.X(MAX), Q.Y(MAX * Math.log10(HENON.b))); ctx.stroke();
    for (let k = 0; k <= state.n; k++) { ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(Q.X(k), Q.Y(k * Math.log10(HENON.b)), k === state.n ? 5 : 3, 0, 7); ctx.fill(); }
    // length: measured — connect all computed points with a blue curve and draw dots up to n
    const litL = state.lit === 'L';
    ctx.strokeStyle = K[0]; ctx.lineWidth = litL ? 2.6 : 1.5; ctx.beginPath(); let pen = false;
    for (let k = 0; k <= MAX; k++) {
      if (lengths[k] === undefined) { pen = false; continue; }
      const xk = Q.X(k), yk = Q.Y(Math.log10(lengths[k]));
      pen ? ctx.lineTo(xk, yk) : ctx.moveTo(xk, yk); pen = true;
    }
    ctx.stroke();
    for (let k = 0; k <= state.n; k++) {
      if (lengths[k] === undefined) continue;
      ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(Q.X(k), Q.Y(Math.log10(lengths[k])), k === state.n ? (litL ? 6 : 5) : (litL ? 4 : 3), 0, 7); ctx.fill();
    }
    label(ctx, 'length of the outline ÷ start', B.l + 8, B.t + 15, {colour: K[0], size: 12, weight: litL ? '600' : ''});
    label(ctx, `area ÷ start = ${HENON.b}ⁿ`, B.l + 8, Q.Y(-4.2), {colour: K[2], size: 12});
  });

  const outs = readout(el, [['area', 'Area ÷ start'], ['len', 'Length ÷ start']]);
  const report = () => {
    const area = HENON.b ** state.n;
    outs.area.textContent = state.n ? `0.3${SUP(state.n)} = ${area < 1e-3 ? area.toExponential(1).replace(/e-(\d+)/, (_, d) => ` × 10${SUP('-' + d)}`) : String(+area.toPrecision(3))}` : '1';
    lengths[state.n] ??= lengthRatio(state.n);
    outs.len.textContent = lengths[state.n].toFixed(1);
  };
  // Measure every pass 0..MAX (scanning for missing entries instead of using lengths.length, which skips gaps!)
  const measure = () => {
    let k = 0; while (k <= MAX && lengths[k] !== undefined) k++;
    if (k > MAX) return;
    lengths[k] = lengthRatio(k); fig.redraw();
    requestAnimationFrame(measure);
  };
  const show = k => { state.n = k; ns.setValue(k); report(); fig.redraw(); };
  const ns = slider(el.querySelector('.fig-controls'), {label: 'Passes <i>n</i>', min: 0, max: MAX, step: 1, value: 0, play: 6, format: v => String(v), oninput: v => { state.user = true; show(v); }});
  const anim = animate(el, dt => {
    if (state.user) return false;
    state.t += dt;
    const k = Math.min(state.goal, Math.floor(state.t * 1.6));
    // Under reduced motion (dt > 100), fill 0..goal so the length curve is complete immediately.
    if (dt > 100) for (let j = 0; j <= k; j++) lengths[j] ??= lengthRatio(j);
    if (k !== state.n) show(k);
    return k < state.goal;
  });
  report();
  el.addEventListener('onscreen', () => { if (!state.started) { state.started = true; anim.start(); requestAnimationFrame(measure); } });
  return {
    set(o) { if (o.n !== undefined) { state.user = true; show(o.n); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
