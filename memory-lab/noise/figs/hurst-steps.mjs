// "Zoom into a random path": the generator, stage by stage. Top: the weights √λ_k, the square roots of the
// eigenvalues of the circulant matrix (green, log–log against the frequency index k). Middle: the n steps X_k that one
// FFT makes from weighted white noise (blue). Bottom: their running sum, the path B. The readings compare the
// correlation of adjacent steps in this sample with the exact γ(1).
import {canvasIn, slider, readout, label, K, MUTED, FAINT, SANS} from '../../article.mjs';
import {circulantEigenvalues, fractionalNoise, sampleCovariance, stepCovariance} from '../engine-hurst.mjs';
import {drawPath, range, box, newSample, fmt} from './hurst.mjs';

const n = 4096;

export function build(el, {H = .75, seed = 1} = {}) {
  const state = {H, seed, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const compute = () => {
    state.lambda = circulantEigenvalues(n, state.H);
    state.x = fractionalNoise(n, state.H, state.seed);
    state.path = new Float64Array(n + 1);
    for (let i = 0; i < n; i++) state.path[i + 1] = state.path[i] + state.x[i];
  };
  compute();

  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const gap = 36, top = 22, ph = (h - top - 2 * gap - 18) / 3;
    const panels = [0, 1, 2].map(i => ({l: 12, r: w - 10, t: top + i * (ph + gap), b: top + i * (ph + gap) + ph}));
    // 1. the weights √λ_k on log–log axes, k = 1 … n
    {
      const b = panels[0], ws = []; for (let k = 1; k <= n; k++) ws.push(Math.sqrt(Math.max(1e-12, state.lambda[k])));
      const lo = Math.log10(Math.min(...ws)), hi = Math.log10(Math.max(...ws)), pad = Math.max(.15, (hi - lo) * .12);
      const X = k => b.l + Math.log2(k) / Math.log2(n) * (b.r - b.l), Y = v => b.b - (Math.log10(v) - (lo - pad)) / (hi - lo + 2 * pad) * (b.b - b.t);
      box(ctx, b);
      ctx.strokeStyle = FAINT;
      for (const k of [1, 16, 256, 4096]) { const px = Math.round(X(k)) + .5; ctx.beginPath(); ctx.moveTo(px, b.t); ctx.lineTo(px, b.b); ctx.stroke(); label(ctx, String(k), px, b.b + 13, {align: k === n ? 'right' : k === 1 ? 'left' : 'center', size: 10.5}); }
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'lambda' ? 3 : 1.8; ctx.beginPath();
      ws.forEach((v, i) => i ? ctx.lineTo(X(i + 1), Y(v)) : ctx.moveTo(X(i + 1), Y(v))); ctx.stroke();
      label(ctx, '1. weights √λₖ  (log–log, frequency k)', b.l, b.t - 6, {colour: K[2], weight: 500});
    }
    // 2. the steps and 3. the path
    for (const [i, ys, name] of [[1, state.x, '2. steps Xₖ = real part of one FFT'], [2, state.path, '3. path B = running sum of the steps']]) {
      const b = panels[i], [lo, hi] = range(ys), pad = (hi - lo) * .08;
      const X = j => b.l + j / (ys.length - 1) * (b.r - b.l), Y = v => b.b - (v - lo + pad) / (hi - lo + 2 * pad) * (b.b - b.t);
      box(ctx, b);
      if (lo < 0 && hi > 0) { ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(b.l, Y(0)); ctx.lineTo(b.r, Y(0)); ctx.stroke(); }
      const lit = (i === 1 && (state.lit === 'X' || state.lit === 'rho')) || (i === 2 && state.lit === 'B');
      drawPath(ctx, ys, X, Y, {width: lit ? 2 : i === 1 ? .8 : 1.2});
      label(ctx, name, b.l, b.t - 6, {colour: K[0], weight: 500});
      if (i === 1) label(ctx, `γ(1) = ${fmt(stepCovariance(1, state.H), 2)}`, b.r, b.t - 6, {align: 'right', colour: K[2], weight: state.lit === 'rho' ? 700 : 500});
    }
    label(ctx, `n = ${n} steps · a circulant matrix of size 2n = ${2 * n}`, w - 10, h - 4, {align: 'right', size: 11, colour: MUTED, font: SANS});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['exact', 'Exact <i class="k3">γ</i>(1)'], ['measured', 'This sample'], ['min', 'Smallest λ<sub><i>k</i></sub>']]);
  const report = () => {
    outs.exact.textContent = fmt(stepCovariance(1, state.H), 3);
    outs.measured.textContent = fmt(sampleCovariance(state.x, 1), 3);
    let m = Infinity; for (const v of state.lambda) m = Math.min(m, v);
    outs.min.textContent = m.toFixed(4);
    el.dataset.seed = state.seed;
  };
  const update = () => { compute(); report(); fig.redraw(); };
  const hSlider = slider(controls, {label: 'Hurst exponent <i class="k2">H</i>', min: .1, max: .9, step: .05, value: state.H, format: v => v.toFixed(2),
    oninput: v => { state.H = Math.round(v * 100) / 100; update(); }});
  newSample(controls, () => { state.seed += 1; update(); });
  report();

  return {
    set(o) { if (o.H !== undefined) { state.H = o.H; hSlider.setValue(o.H); } if (o.seed !== undefined) state.seed = o.seed; update(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
