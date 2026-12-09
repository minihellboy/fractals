// "A curve rough at every scale", figure 1: the loop that adds the waves. Left: the program, with the pass it is in.
// Right, top: the wave of this pass, aⁿ cos(bⁿπx), at the same height scale as the first wave. Right, bottom: the sum
// W, which takes the new wave in. Buttons choose how many waves N the loop adds.
// This module also exports plotRange, which the other figures of the chapter use to draw a curve with more detail
// than pixels: one stroke per column of pixels, from the lowest to the highest value in that column.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE} from '../../article.mjs';
import {term, partialSum, columnRange} from '../engine-rough.mjs';

// Draw f over [x0, x1] between the pixel columns l and r; Y maps a value to a pixel row.
export function plotRange(ctx, f, x0, x1, l, r, Y, {colour = K[0], width = 1.5, alpha = 1, sub = 12} = {}) {
  const cols = Math.max(2, Math.round(r - l)), {lo, hi} = columnRange(f, x0, x1, cols, sub), dx = (r - l) / cols;
  ctx.save(); ctx.globalAlpha = alpha; ctx.strokeStyle = colour; ctx.fillStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round';
  ctx.beginPath();
  for (let i = 0; i < cols; i++) { const x = l + (i + .5) * dx; i ? ctx.lineTo(x, Y(hi[i])) : ctx.moveTo(x, Y(hi[i])); }
  for (let i = cols - 1; i >= 0; i--) ctx.lineTo(l + (i + .5) * dx, Y(lo[i]));
  ctx.closePath(); ctx.fill(); ctx.stroke(); ctx.restore();
}

const A = .7, B = 3, RATE = 1.1;          // the waves of this figure; passes per second
const f3 = v => v < .01 ? v.toExponential(1) : v.toFixed(3);

export function build(el, {N = 8} = {}) {
  const state = {N, p: 1, lit: null, started: false};
  el.innerHTML = `<div class="rough-loop">
      <pre class="rough-code" aria-label="The program"></pre>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>
    <figcaption>Top right: the wave that this pass adds (grey), at the scale of the first wave. Bottom right: the sum <i class="k1">W</i> (blue) and the sum before this pass (pale).</figcaption>`;
  const code = el.querySelector('.rough-code'), controls = el.querySelector('.fig-controls');

  // the wave of the current pass and how far it has been added
  const now = () => { const n = Math.min(state.N - 1, Math.floor(state.p)); return {n, t: state.p >= state.N ? 1 : state.p - n}; };

  const writeCode = () => {
    const {n} = now(), lit = k => state.lit === k ? ' lit' : '';
    const a = `<span class="k2${lit('a')}">a</span>`, b = `<span class="k2${lit('b')}">b</span>`, W = `<span class="k1${lit('W')}">W</span>`;
    code.innerHTML = `${a} = <span class="k2">${A}</span>; ${b} = <span class="k2">${B}</span>
${W}(x) = 0
<b>for</b> n <b>in</b> 0 … ${state.N - 1}:
    ${W}(x) += ${a}**n * cos(${b}**n * π * x)

<span class="rough-trace">pass n = ${n}
  ${a}**n = ${f3(A ** n)}   <span class="muted">height</span>
  ${b}**n = ${B ** n}${' '.repeat(Math.max(1, 7 - String(B ** n).length))}<span class="muted">speed</span></span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .74, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {n, t} = now(), l = 34, r = w - 10;
    // top: the wave of this pass
    const T = {t: 22, b: h * .34}, ty = v => (T.t + T.b) / 2 - v / 1.08 * (T.b - T.t) / 2;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, T.t, r - l, T.b - T.t);
    ctx.beginPath(); ctx.moveTo(l, ty(0)); ctx.lineTo(r, ty(0)); ctx.stroke();
    const appear = Math.min(1, t / .3);
    plotRange(ctx, x => term(A, B, n, x), -1, 1, l, r, ty, {colour: MUTED, width: 1.3, alpha: .25 + .75 * appear});
    label(ctx, `wave n = ${n}:  ${f3(A ** n)} · cos(${B ** n}πx)`, l + 6, T.t - 7, {colour: INK});
    for (const v of [-1, 1]) label(ctx, v < 0 ? `−${-v}` : String(v), l - 6, ty(v) + 4, {align: 'right', size: 11});
    if (state.lit === 'a') {             // the height of this wave
      ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(r - 14, ty(0)); ctx.lineTo(r - 14, ty(A ** n)); ctx.stroke();
      label(ctx, `aⁿ = ${f3(A ** n)}`, r - 20, ty(A ** n) - 4, {align: 'right', colour: K[1]});
    }
    if (state.lit === 'b') {             // one period of this wave, 2/bⁿ
      const p = 2 / B ** n, X = x => l + (x + 1) / 2 * (r - l), xStart = p > 1 ? -1 : 0, xEnd = Math.min(1, xStart + p);
      ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(X(xStart), T.b - 6); ctx.lineTo(X(xEnd), T.b - 6); ctx.stroke();
      label(ctx, `one period = 2/bⁿ = ${f3(p)}`, Math.min(r - 145, X(xStart) + 4), T.b - 10, {colour: K[1]});
    }
    if (state.lit === 'slope') {         // the steepest tangent of this wave, at x = 1/(2bⁿ)
      const x1 = 1 / (2 * B ** n), s = Math.PI * (A * B) ** n, X = x => l + (x + 1) / 2 * (r - l), dx = .9 / s;
      ctx.strokeStyle = K[2]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(X(x1 - dx), ty(s * dx)); ctx.lineTo(X(x1 + dx), ty(-s * dx)); ctx.stroke();
      const flip = X(x1) + 165 > r;
      label(ctx, `steepest slope π(ab)ⁿ = ${s.toFixed(1)}`, flip ? X(x1) - 10 : X(x1) + 10, T.t + 14, {align: flip ? 'right' : 'left', colour: K[2]});
    }
    // bottom: the sum
    const S = {t: h * .43, b: h - 24}, top = 1 / (1 - A) * 1.05, sy = v => (S.t + S.b) / 2 - v / top * (S.b - S.t) / 2;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, S.t, r - l, S.b - S.t);
    ctx.beginPath(); ctx.moveTo(l, sy(0)); ctx.lineTo(r, sy(0)); ctx.stroke();
    if (n > 0 || t < 1) plotRange(ctx, x => partialSum(A, B, n, x), -1, 1, l, r, sy, {colour: '#9fb4dc', width: 1.2, alpha: n ? .8 : 0});
    const mix = Math.max(0, (t - .3) / .7), lit = state.lit === 'W';
    plotRange(ctx, x => partialSum(A, B, n, x) + mix * term(A, B, n, x), -1, 1, l, r, sy, {colour: K[0], width: lit ? 2.4 : 1.5});
    const count = mix > 0 ? n + 1 : n;
    label(ctx, `W = sum of ${count} wave${count === 1 ? '' : 's'}`, l + 6, S.t - 7, {colour: K[0]});
    for (const v of [-3, 0, 3]) label(ctx, v < 0 ? `−${-v}` : String(v), l - 6, sy(v) + 4, {align: 'right', size: 11});
    for (const v of [-1, 0, 1]) label(ctx, v < 0 ? `−${-v}` : String(v), l + (v + 1) / 2 * (r - l), h - 8, {align: 'center', size: 11});
  });

  const outs = readout(el, [['N', 'Waves added'], ['h', 'Height of the last, <i class="k2">a</i><sup><i>n</i></sup>'], ['s', 'Its steepest slope, <i class="k3">π(<i>ab</i>)<sup><i>n</i></sup></i>']]);
  const report = () => {
    const {n, t} = now(), done = t >= 1 ? n + 1 : n + (t > .3 ? 1 : 0);
    outs.N.textContent = String(Math.max(1, done));
    const m = Math.max(0, done - 1);
    outs.h.textContent = (A ** m).toFixed(3); outs.s.textContent = (Math.PI * (A * B) ** m).toFixed(1);
  };
  let shown = -1;
  const run = animate(el, dt => {
    state.p = Math.min(state.N, state.p + dt * RATE);
    const n = now().n; if (n !== shown) { shown = n; writeCode(); }
    report(); fig.redraw();
    return state.p < state.N;
  });
  const restart = () => { state.p = 0; shown = -1; writeCode(); report(); fig.redraw(); run.start(); };

  const picks = choice(controls, [[1, 'N = 1'], [2, '2'], [4, '4'], [8, '8'], [12, '12']], state.N, v => { state.N = Number(v); restart(); }, 'Number of waves N');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  state.p = Math.min(1, state.N); writeCode(); report(); fig.redraw();     // the first view: the first wave, whole
  el.addEventListener('onscreen', () => { if (!state.started) { state.started = true; restart(); } });

  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);     // the caption under the controls
  return {
    set(o) { state.started = true; if (o.N) { state.N = o.N; picks.select(o.N); } restart(); },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
