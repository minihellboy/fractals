// "Pink noise from many clocks", figure 1: one clock, x ← a·x + √(1 − a²)·g. Top: 512 steps of the state x, with
// a bar τ steps long. Bottom: its spectrum on log–log axes, measured from 131,072 steps (blue dots), the exact
// spectrum of the filter (green) and the corner f_c = 1/(2πτ) (purple).
// The module also holds the drawing helpers that the other figures of the chapter share.
import {canvasIn, animate, slider, readout, label, K, INK, MUTED, LINE, FAINT, PAPER, SERIF} from '../../article.mjs';
import {coefficient, cornerFrequency, clockSpectrum, createClockSum, measureProgram, ONE} from '../engine-clocks.mjs';

// A number with a true minus sign.
export const fmt = (v, d = 2) => (Math.abs(v) < .5 * 10 ** -d ? 0 : v).toFixed(d).replace('-', '−');
export const groupDigits = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const pow10 = k => k === 0 ? '1' : k === 1 ? '10' : '10' + [...String(k)].map(c => SUP[c]).join('');

// Log–log axes with a grid line at each decade. Returns the maps X(f), Y(S) and their inverses.
export function logPlot(ctx, box, {f0, f1, s0, s1, xlabel = 'frequency f, cycles per step', ylabel = '', small = false, ylin = false}) {
  const lx0 = Math.log10(f0), lx1 = Math.log10(f1), ly0 = ylin ? s0 : Math.log10(s0), ly1 = ylin ? s1 : Math.log10(s1);
  const X = f => box.l + (Math.log10(f) - lx0) / (lx1 - lx0) * (box.r - box.l);
  const Y = s => box.b - ((ylin ? s : Math.log10(s)) - ly0) / (ly1 - ly0) * (box.b - box.t);
  X.inv = px => 10 ** (lx0 + (px - box.l) / (box.r - box.l) * (lx1 - lx0));
  const size = small ? 10.5 : 11.5;
  ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
  for (let k = Math.ceil(lx0 - 1e-9); k <= Math.floor(lx1 + 1e-9); k++) {
    const px = Math.round(X(10 ** k)) + .5; ctx.beginPath(); ctx.moveTo(px, box.t); ctx.lineTo(px, box.b); ctx.stroke();
    const align = px - box.l < 14 ? 'left' : box.r - px < 14 ? 'right' : 'center';
    label(ctx, pow10(k), align === 'left' ? box.l : align === 'right' ? box.r : px, box.b + 14, {align, size});
  }
  if (ylin) {
    for (const v of ylin) { const py = Math.round(Y(v)) + .5; ctx.beginPath(); ctx.moveTo(box.l, py); ctx.lineTo(box.r, py); ctx.stroke(); label(ctx, String(v), box.l - 5, py + 4, {align: 'right', size}); }
  } else {
    const every = ly1 - ly0 > 5 ? 2 : 1;
    for (let k = Math.ceil(ly0 - 1e-9); k <= Math.floor(ly1 + 1e-9); k++) {
      const py = Math.round(Y(10 ** k)) + .5; ctx.beginPath(); ctx.moveTo(box.l, py); ctx.lineTo(box.r, py); ctx.stroke();
      if ((k - Math.ceil(ly0 - 1e-9)) % every === 0) label(ctx, pow10(k), box.l - 5, py + 4, {align: 'right', size});
    }
  }
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l + .5, box.t + .5, box.r - box.l, box.b - box.t);
  if (xlabel) label(ctx, xlabel, box.r, box.b + (small ? 27 : 30), {align: 'right', size});
  if (ylabel) label(ctx, ylabel, box.l + 7, box.t + 16, {size: small ? 13 : 14, font: SERIF, colour: INK});
  return {X, Y};
}

// Stroke S(f) between f0 and f1, sampled once per pixel, clipped to the box.
export function curve(ctx, box, X, Y, S, f0, f1, {colour = K[2], width = 2, dash = [], alpha = 1} = {}) {
  ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.globalAlpha = alpha; ctx.beginPath();
  const p0 = X(f0), p1 = X(f1), n = Math.max(40, Math.ceil(p1 - p0));
  for (let i = 0; i <= n; i++) {
    const f = X.inv(p0 + (p1 - p0) * i / n), py = Math.max(box.t - 300, Math.min(box.b + 300, Y(S(f))));
    i ? ctx.lineTo(X(f), py) : ctx.moveTo(X(f), py);
  }
  ctx.stroke(); ctx.restore();
}

// The measured spectrum: dots joined by a thin line, in blue.
export function measured(ctx, box, X, Y, m, {width = 1.2, r = 2.6} = {}) {
  if (!m) return;
  ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
  ctx.strokeStyle = K[0]; ctx.fillStyle = K[0]; ctx.lineWidth = width; ctx.globalAlpha = .55; ctx.beginPath();
  m.f.forEach((f, i) => i ? ctx.lineTo(X(f), Y(m.p[i])) : ctx.moveTo(X(f), Y(m.p[i]))); ctx.stroke();
  ctx.globalAlpha = 1;
  m.f.forEach((f, i) => { ctx.beginPath(); ctx.arc(X(f), Y(m.p[i]), r, 0, 7); ctx.fill(); });
  ctx.restore();
}

// A shaded frequency band.
export function band(ctx, box, X, [lo, hi], colour = FAINT) {
  ctx.fillStyle = colour; ctx.fillRect(X(lo), box.t + 1, X(hi) - X(lo), box.b - box.t - 1);
}

// Work that runs a little in each frame while the figure is on the screen (all at once under reduced motion).
// run(generator, done): steps the generator, calls draw() after each frame, done(value) at the end.
export function runner(el, draw) {
  let it = null, finish = null;
  const anim = animate(el, dt => {
    if (!it) return false;
    const until = performance.now() + (dt > 1 ? 1e9 : 7);
    let r; do r = it.next(); while (!r.done && performance.now() < until);
    if (r.done) { it = null; finish?.(r.value); }
    draw();
    return !r.done;
  });
  return {run(gen, done) { it = gen; finish = done; anim.start(); }, get busy() { return it !== null; }};
}

// A button in the controls band.
export function stepButton(parent, text, onclick) {
  const b = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: text});
  b.addEventListener('click', onclick); parent.append(b); return b;
}

const TRACE = 512;

export function build(el, {tau = 32, seed = 1} = {}) {
  const state = {tau, seed, lit: null, m: null, trace: null, count: 0};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .84, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {tau, lit} = state, fc = cornerFrequency(tau), S = f => clockSpectrum(tau, f);
    // the trace
    const T = {l: 44, r: w - 12, t: 10, b: Math.round(h * .3)};
    ctx.strokeStyle = LINE; ctx.strokeRect(T.l + .5, T.t + .5, T.r - T.l, T.b - T.t);
    const ty = v => (T.t + T.b) / 2 - v / 3.4 * (T.b - T.t) / 2;
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(T.l, ty(0)); ctx.lineTo(T.r, ty(0)); ctx.stroke();
    for (const v of [-2, 0, 2]) label(ctx, fmt(v, 0), T.l - 5, ty(v) + 4, {align: 'right', size: 11});
    if (state.trace) {
      ctx.save(); ctx.beginPath(); ctx.rect(T.l, T.t, T.r - T.l, T.b - T.t); ctx.clip();
      ctx.strokeStyle = K[0]; ctx.lineWidth = lit === 'x' ? 2.2 : 1.2; ctx.beginPath();
      state.trace.forEach((v, i) => { const px = T.l + i / (TRACE - 1) * (T.r - T.l); i ? ctx.lineTo(px, ty(v)) : ctx.moveTo(px, ty(v)); });
      ctx.stroke(); ctx.restore();
    }
    ctx.fillStyle = PAPER; ctx.fillRect(T.l + 2, T.t + 2, 16, 18);
    label(ctx, 'x', T.l + 7, T.t + 15, {font: SERIF, size: 15, colour: K[0]});
    label(ctx, `step →  (${TRACE} steps)`, T.r - 6, T.b + 14, {align: 'right', size: 11});
    // the bar of τ steps
    const bw = Math.min(T.r - T.l - 20, tau / (TRACE - 1) * (T.r - T.l)), bx = T.l + 22;
    ctx.fillStyle = K[1]; ctx.fillRect(bx, T.b - (lit === 'tau' ? 12 : 9), bw, lit === 'tau' ? 6 : 4);
    label(ctx, `τ = ${groupDigits(Math.round(tau))} steps`, bx + bw + 6, T.b - 6, {colour: K[1], size: 11.5});

    // the spectrum
    const B = {l: 44, r: w - 12, t: T.b + 30, b: h - 32};
    const {X, Y} = logPlot(ctx, B, {f0: 1 / ONE.segment, f1: .5, s0: 1e-3, s1: 3e3, ylabel: 'S(f)'});
    const corner = lit === 'fc';
    ctx.strokeStyle = K[3]; ctx.lineWidth = corner ? 2.4 : 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(X(fc), B.t); ctx.lineTo(X(fc), B.b); ctx.stroke(); ctx.setLineDash([]);
    measured(ctx, B, X, Y, state.m);
    curve(ctx, B, X, Y, S, 1 / ONE.segment, .5, {width: lit === 'S' ? 3.4 : 2});
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(fc), Y(S(fc)), corner ? 6 : 4.5, 0, 7); ctx.fill();
    const flipC = X(fc) + 96 > B.r;
    label(ctx, 'corner 1/(2πτ)', flipC ? X(fc) - 7 : X(fc) + 7, B.b - 8, {align: flipC ? 'right' : 'left', colour: K[3], size: 12});
    // the two regimes
    const fl = Math.max(1 / ONE.segment * 1.6, fc / 30);
    if (fc > 4 / ONE.segment) label(ctx, 'flat', X(Math.sqrt(fl * fc)), Y(S(fl)) - 10, {align: 'center', colour: K[2], size: 11.5});
    const fh = Math.min(.2, fc * 12);
    if (fh > fc * 3) {
      const flipS = X(fh) + 56 > B.r;
      label(ctx, 'slope −2', flipS ? X(fh) - 6 : X(fh) + 6, Y(S(fh)) - 8, {align: flipS ? 'right' : 'left', colour: K[2], size: 11.5});
    }
    if (state.count < ONE.count) label(ctx, `measuring … ${state.count} of ${ONE.count} pieces`, B.r - 8, B.t + 16, {align: 'right', colour: MUTED, size: 11.5});
  });

  const outs = readout(el, [['a', '<i class="k2">a</i> = e<sup>−1/<i>τ</i></sup>'], ['fc', 'Corner <i class="k4">f</i><sub>c</sub>'], ['half', '<i class="k3">S</i>(<i class="k4">f</i><sub>c</sub>) / <i class="k3">S</i>(0)']]);
  const report = () => {
    const {tau} = state, fc = cornerFrequency(tau);
    outs.a.textContent = coefficient(tau).toFixed(4);
    outs.fc.textContent = fc.toPrecision(3);
    outs.half.textContent = (clockSpectrum(tau, fc) / clockSpectrum(tau, 0)).toFixed(3);
    el.dataset.tau = tau; el.dataset.seed = state.seed;
  };

  const work = runner(el, () => fig.redraw());
  const measure = () => {
    state.m = null; state.trace = null; state.count = 0; delete el.dataset.measured;
    const gen = (function* () {
      const g = measureProgram(createClockSum([state.tau], state.seed).fill, ONE.segment, ONE.count);
      let r;
      while (!(r = g.next()).done) {
        if (!state.trace) state.trace = r.value.part.slice(0, TRACE);
        if (r.value.done) { state.count = r.value.avg.count; state.m = r.value.avg.result(); } yield;
      }
      return r.value;
    })();
    report(); fig.redraw();
    work.run(gen, m => { state.m = m; el.dataset.measured = `${state.tau},${state.seed}`; });
  };

  const controls = el.querySelector('.fig-controls');
  const ts = slider(controls, {label: 'Time constant <i class="k2">τ</i>', min: 1, max: 8, step: .25, value: Math.log2(state.tau),
    format: v => `${groupDigits(Math.round(2 ** v))} steps`, oninput: v => { state.tau = 2 ** v; measure(); }});
  stepButton(controls, '↻ New sample', () => { state.seed++; measure(); });
  measure();

  return {
    set(o) { if (o.tau !== undefined) { state.tau = o.tau; ts.setValue(Math.log2(o.tau)); } if (o.seed !== undefined) state.seed = o.seed; measure(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
