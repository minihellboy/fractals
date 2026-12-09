// "Zoom into a random path": estimate H from one sample. Top: the sample path (blue). Bottom: its mean square
// difference V(d) at the lags d = 1, 2, 4, …, 256 on log–log axes (blue dots), the least-squares line through them
// (green, slope 2Ĥ) and the exact law V(d) = d^2H (ochre, dashed).
import {canvasIn, slider, readout, label, K, INK, MUTED, FAINT, SERIF} from '../../article.mjs';
import {fractionalPath, estimateHurst, LAGS} from '../engine-hurst.mjs';
import {drawPath, range, box, newSample} from './hurst.mjs';

const n = 4096;

export function build(el, {H = .7, seed = 1} = {}) {
  const state = {H, seed, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas" data-panel="path"></div><div class="fig-canvas" data-panel="fit"></div><div class="fig-controls"></div>`);
  const compute = () => { state.path = fractionalPath(n, state.H, state.seed); state.est = estimateHurst(state.path); };
  compute();

  const strip = canvasIn(el.querySelector('[data-panel=path]'), .2, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 8, r: w - 8, t: 6, b: h - 6}, [lo, hi] = range(state.path);
    box(ctx, b);
    drawPath(ctx, state.path, i => b.l + i / n * (b.r - b.l), v => b.b - 4 - (v - lo) / (hi - lo) * (b.b - b.t - 8), {width: state.lit === 'B' ? 2 : 1.1});
    label(ctx, `the sample: ${n} steps, seed ${state.seed}`, b.l + 6, b.t + 14, {colour: K[0], size: 11.5});
  });

  const fit = canvasIn(el.querySelector('[data-panel=fit]'), .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 52, r: w - 14, t: 14, b: h - 36}, e = state.est;
    const lx = Math.log2, x0 = -.4, x1 = lx(LAGS.at(-1)) + .4;
    const ys = [...e.ms, ...LAGS.map(d => d ** (2 * state.H))].map(Math.log10), y0 = Math.min(...ys) - .3, y1 = Math.max(...ys) + .3;
    const X = d => b.l + (lx(d) - x0) / (x1 - x0) * (b.r - b.l), Y = v => b.b - (Math.log10(v) - y0) / (y1 - y0) * (b.b - b.t);
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (const d of LAGS) { const px = Math.round(X(d)) + .5; ctx.beginPath(); ctx.moveTo(px, b.t); ctx.lineTo(px, b.b); ctx.stroke(); label(ctx, String(d), px, b.b + 15, {align: 'center', size: 11}); }
    for (let k = Math.ceil(y0); k <= Math.floor(y1); k++) { const py = Math.round(Y(10 ** k)) + .5; ctx.beginPath(); ctx.moveTo(b.l, py); ctx.lineTo(b.r, py); ctx.stroke(); label(ctx, k === 0 ? '1' : k === 1 ? '10' : `10${String(k).replace(/./g, c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c] || '⁻')}`, b.l - 6, py + 4, {align: 'right', size: 11}); }
    box(ctx, b);
    label(ctx, 'lag d  (log scale)', b.r, h - 4, {align: 'right', font: SERIF, size: 13});
    label(ctx, 'V(d)', b.l + 8, b.t + 16, {font: SERIF, size: 14, colour: INK});
    ctx.save(); ctx.beginPath(); ctx.rect(b.l, b.t, b.r - b.l, b.b - b.t); ctx.clip();
    // exact law, ochre dashed
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'H' ? 3 : 1.8; ctx.setLineDash([6, 5]); ctx.beginPath();
    ctx.moveTo(X(.7), Y(.7 ** (2 * state.H))); ctx.lineTo(X(370), Y(370 ** (2 * state.H))); ctx.stroke(); ctx.setLineDash([]);
    // the fitted line, green
    const at = d => Math.exp(e.intercept + e.slope * Math.log(d));
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'slope' ? 3.4 : 2.2; ctx.beginPath();
    ctx.moveTo(X(.7), Y(at(.7))); ctx.lineTo(X(370), Y(at(370))); ctx.stroke();
    ctx.restore();
    ctx.fillStyle = K[0]; ctx.strokeStyle = '#fffefa';
    e.ms.forEach((v, i) => { ctx.beginPath(); ctx.arc(X(LAGS[i]), Y(v), state.lit === 'B' ? 5.5 : 4.2, 0, 7); ctx.fill(); ctx.stroke(); });
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['H', 'True <i class="k2">H</i>'], ['slope', 'Slope 2<i class="k3">Ĥ</i>'], ['est', 'Estimate <i class="k3">Ĥ</i>']]);
  const report = () => {
    outs.H.textContent = state.H.toFixed(2);
    outs.slope.textContent = state.est.slope.toFixed(3);
    outs.est.textContent = state.est.H.toFixed(3);
    el.dataset.seed = state.seed;
  };
  const update = () => { compute(); report(); strip.redraw(); fit.redraw(); };
  const hSlider = slider(controls, {label: 'True <i class="k2">H</i>', min: .1, max: .9, step: .05, value: state.H, format: v => v.toFixed(2),
    oninput: v => { state.H = Math.round(v * 100) / 100; update(); }});
  newSample(controls, () => { state.seed += 1; update(); });
  report();

  return {
    set(o) { if (o.H !== undefined) { state.H = o.H; hSlider.setValue(o.H); } if (o.seed !== undefined) state.seed = o.seed; update(); },
    highlight(key) { state.lit = key; strip.redraw(); fit.redraw(); }
  };
}
