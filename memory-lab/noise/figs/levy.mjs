// "Rare large jumps": three running means side by side, and the drawing helpers that the other figures of the
// chapter share. Each panel runs one program: draw a sample, add it to a sum, divide by the count. n grows on a log
// scale while the figure is on the screen. The green band holds the middle half of the law of the mean at each n.
import {canvasIn, animate, readout, label, K, INK, LINE, FAINT, SERIF} from '../../article.mjs';
import {LAWS, NAME, ALPHA, LAST, runner, meanQuartiles} from '../engine-levy.mjs';

// ——— Shared helpers ———
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const pow10 = k => k === 0 ? '1' : k === 1 ? '10' : k === 2 ? '100' : '10' + [...String(k)].map(c => SUP[c]).join('');
export const groupDigits = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
export const minus = s => String(s).replace(/-/g, '−');
// A number in at most 3 significant digits, with a true minus sign; large numbers as a × 10^k.
export function num(v, digits = 3) {
  if (!Number.isFinite(v)) return '—';
  const a = Math.abs(v);
  if (a >= 1e5) { const k = Math.floor(Math.log10(a)); return minus(`${(v / 10 ** k).toFixed(2)} × ${pow10(k)}`); }
  if (a >= 1000) return minus(groupDigits(Math.round(v)));
  if (a < 1e-3 && a > 0) { const k = Math.floor(Math.log10(a)); return minus(`${(v / 10 ** k).toFixed(2)} × ${pow10(k)}`); }
  return minus(v.toPrecision(digits));
}
export const ALPHA_TEXT = {2: '2', 1: '1', .5: '½'};

// Map values to pixels on a linear or a log scale; .inv maps back.
export function scale(lo, hi, p0, p1, log) {
  const f = log ? Math.log10 : v => v, a = f(lo), b = f(hi);
  const to = v => p0 + (f(v) - a) / (b - a) * (p1 - p0);
  to.inv = p => { const t = a + (p - p0) / (p1 - p0) * (b - a); return log ? 10 ** t : t; };
  return to;
}
// A frame with grid lines at the given ticks.
export function frame(ctx, box, X, Y, {xs = [], ys = [], xfmt = String, yfmt = String, xlabel = '', size = 11} = {}) {
  ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
  for (const v of xs) {
    const px = Math.round(X(v)) + .5, align = box.r - px < 14 ? 'right' : 'center';
    ctx.beginPath(); ctx.moveTo(px, box.t); ctx.lineTo(px, box.b); ctx.stroke();
    label(ctx, xfmt(v), align === 'right' ? box.r : px, box.b + 14, {align, size});
  }
  for (const v of ys) { const py = Math.round(Y(v)) + .5; ctx.beginPath(); ctx.moveTo(box.l, py); ctx.lineTo(box.r, py); ctx.stroke(); label(ctx, yfmt(v), box.l - 5, py + 4, {align: 'right', size}); }
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l + .5, box.t + .5, box.r - box.l, box.b - box.t);
  if (xlabel) label(ctx, xlabel, box.r, box.b + 28, {align: 'right', size, font: SERIF});
}
export const clip = (ctx, box) => { ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip(); };
export const decades = (a, b) => Array.from({length: b - a + 1}, (_, k) => 10 ** (a + k));
export const decadeLabel = v => pow10(Math.round(Math.log10(v)));
export const button = (parent, text, onclick) => {
  const b = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: text});
  b.addEventListener('click', onclick); parent.append(b); return b;
};

// ——— The running means ———
// The y range of each panel: linear for the two symmetric laws, logarithmic for the positive Lévy law.
const VIEW = {
  gauss: {lo: -2, hi: 2, log: false, ys: [-2, -1, 0, 1, 2]},
  cauchy: {lo: -6, hi: 6, log: false, ys: [-6, -3, 0, 3, 6]},
  levy: {lo: .1, hi: 1e8, log: true, ys: decades(-1, 8).filter((_, k) => k % 2 === 1)},
};
const SECONDS = 6;                      // n runs from 1 to 10⁶ in this time, one decade per second
const nAt = t => Math.min(LAST, Math.round(10 ** (6 * Math.min(1, t / SECONDS))));

export function build(el, {seed = 1, n = LAST} = {}) {
  const state = {seed, t: 0, shown: 1, target: n, lit: null, runs: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-head"><span>The running mean after <b class="levy-n"></b> samples</span></div>
    <div class="levy-panels">${LAWS.map(l => `<div class="fig-canvas" data-panel="${l}"></div>`).join('')}</div>
    <div class="fig-controls"></div>`);
  const head = el.querySelector('.levy-n');
  const reset = () => { state.runs = Object.fromEntries(LAWS.map(l => [l, runner(l, state.seed)])); state.t = 0; state.shown = 1; for (const l of LAWS) state.runs[l].step(1); };
  reset();

  const panels = LAWS.map(law => canvasIn(el.querySelector(`[data-panel=${law}]`), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const v = VIEW[law], box = {l: v.log ? 40 : 30, r: w - 10, t: 26, b: h - 34};
    const X = scale(1, LAST, box.l, box.r, true), Y = scale(v.lo, v.hi, box.b, box.t, v.log);
    frame(ctx, box, X, Y, {xs: [1, 100, 1e4, 1e6], ys: v.ys, xfmt: decadeLabel, yfmt: v.log ? decadeLabel : y => minus(y), xlabel: 'n'});
    label(ctx, `${NAME[law]}, α = ${ALPHA_TEXT[ALPHA[law]]}`, box.l, 16, {colour: state.lit === 'alpha' ? K[1] : INK, size: 12.5, weight: state.lit === 'alpha' ? 700 : 500});
    clip(ctx, box);
    // the middle half of the law of the mean of n samples
    const steps = 120, band = [];
    for (let i = 0; i <= steps; i++) { const m = 10 ** (6 * i / steps); band.push([m, ...meanQuartiles(law, m)]); }
    ctx.fillStyle = K[2]; ctx.globalAlpha = state.lit === 'band' ? .24 : .13; ctx.beginPath();
    band.forEach(([m, , q3], i) => i ? ctx.lineTo(X(m), Y(q3)) : ctx.moveTo(X(m), Y(q3)));
    for (let i = steps; i >= 0; i--) ctx.lineTo(X(band[i][0]), Y(band[i][1]));
    ctx.closePath(); ctx.fill(); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'band' ? 2.4 : 1.2;
    for (const q of [1, 2]) { ctx.beginPath(); band.forEach((b, i) => i ? ctx.lineTo(X(b[0]), Y(b[q])) : ctx.moveTo(X(b[0]), Y(b[q]))); ctx.stroke(); }
    if (!v.log) { ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke(); }
    // the running mean up to the shown n; values beyond the frame are clamped to its edge
    const {ns, means} = state.runs[law], clamp = y => Math.max(box.t - 3, Math.min(box.b + 3, Y(y)));
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'mean' ? 2.6 : 1.5; ctx.beginPath();
    let last = 0;
    for (let i = 0; i < ns.length && ns[i] <= state.shown; i++) { const px = X(ns[i]), py = clamp(means[i]); i ? ctx.lineTo(px, py) : ctx.moveTo(px, py); last = i; }
    ctx.stroke(); ctx.restore();
    const py = clamp(means[last]);
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(ns[last]), Math.max(box.t, Math.min(box.b, py)), 4, 0, 7); ctx.fill();
    if (Y(means[last]) < box.t || Y(means[last]) > box.b) label(ctx, Y(means[last]) < box.t ? '▲ off the scale' : '▼ off the scale', box.r - 4, Y(means[last]) < box.t ? box.t + 13 : box.b - 6, {align: 'right', colour: K[0], size: 11});
  }));

  const outs = readout(el, LAWS.map(l => [l, `${NAME[l]}`]));
  const report = () => {
    head.textContent = `n = ${groupDigits(state.shown)}`;
    for (const l of LAWS) outs[l].textContent = num(state.runs[l].at(state.shown).mean);
    el.dataset.n = state.shown; el.dataset.seed = state.seed;
  };
  const redraw = () => { report(); panels.forEach(p => p.redraw()); };

  // each frame: advance the three programs to the next n, a few thousand samples at a time
  const run = animate(el, dt => {
    state.t += dt;
    const goal = Math.min(state.target, dt > 1e3 ? state.target : nAt(state.t));
    const until = performance.now() + (dt > 1e3 ? 1e9 : 8);
    while (state.runs.levy.n < goal && performance.now() < until) for (const l of LAWS) state.runs[l].step(Math.min(20000, goal - state.runs[l].n));
    state.shown = Math.min(state.target, state.runs.levy.n);
    redraw();
    return state.shown < state.target;
  });
  const restart = () => { reset(); redraw(); run.start(); };
  const controls = el.querySelector('.fig-controls');
  button(controls, '▷ Run again', () => { state.target = LAST; restart(); });
  button(controls, '↻ New sample', () => { state.seed += 1; state.target = LAST; restart(); });
  redraw();

  return {
    // show the programs after n samples (computed at once), or with a new seed
    set(o) {
      if (o.seed !== undefined && o.seed !== state.seed) { state.seed = o.seed; reset(); }
      if (o.n !== undefined) {
        run.stop(); state.target = o.n;
        for (const l of LAWS) if (state.runs[l].n < o.n) state.runs[l].step(o.n - state.runs[l].n);
        state.shown = o.n; state.t = SECONDS * Math.log10(o.n) / 6;
      }
      redraw();
    },
    highlight(key) { state.lit = key; panels.forEach(p => p.redraw()); }
  };
}
