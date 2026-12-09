// One sample, three estimates of its exponent. Top: the program that draws the sample and computes the
// maximum-likelihood estimate, with the current values written into it. Left: the histogram with logarithmic bins on
// log–log axes, and the straight line fitted to it by least squares (red). Right: the complementary distribution
// P(x) = fraction of values ≥ x, and the line fitted to it (dark). Both panels show the true law (dashed, ochre) and
// the law with the maximum-likelihood exponent α̂ (green).
import {canvasIn, slider, readout, label, K, INK, MUTED, PAPER, RED, SERIF} from '../../article.mjs';
import {paretoSample, mle, histogramFit, complementaryFit, density, survival} from '../engine-trial.mjs';
import {fmt, scale, frame, curve, decades, decadeLabel, ccdfDots, groupDigits} from './trial.mjs';

export const NS = [100, 200, 500, 1000, 2000, 5000, 10000, 20000, 50000, 100000];

export function build(el, {n = 1000, alpha = 2.5, seed = 1} = {}) {
  const state = {n, alpha, seed, lit: null, xs: null, est: null};
  el.insertAdjacentHTML('afterbegin', `<pre class="trial-code" aria-label="The program"></pre>
    <div class="trial-panels"><div class="fig-canvas" data-panel="histogram"></div><div class="fig-canvas" data-panel="complementary"></div></div>
    <div class="fig-controls"></div>`);
  const code = el.querySelector('.trial-code');

  const compute = () => {
    const xs = paretoSample(state.n, state.alpha, state.seed);
    state.xs = xs; state.est = {mle: mle(xs), histogram: histogramFit(xs), complementary: complementaryFit(xs)};
  };
  compute();
  const writeCode = () => {
    const A = `<span class="k2">alpha</span>`, H = `<span class="k3">alpha_hat</span>`, X = `<span class="k1">x</span>`;
    code.innerHTML = `${A}, n, seed, x_min = <span class="k2">${state.alpha.toFixed(1)}</span>, <b>${state.n}</b>, <b>${state.seed}</b>, 1
rng = Random(seed)                     <span class="trial-note"># a seeded generator: the same seed, the same sample</span>
xs = [x_min * (1 - rng.random()) ** (-1 / (${A} - 1)) for i in range(n)]
${H} = 1 + n / sum(log(${X} / x_min) for ${X} in xs)   <span class="trial-note"># → <span class="k3">${state.est.mle.alpha.toFixed(3)}</span></span>`;
  };

  // shared ranges of both panels: x from x_min = 1 to the next decade above the largest value
  const xTop = () => 10 ** Math.max(1, Math.ceil(Math.log10(state.xs[state.xs.length - 1]) + 1e-9));
  const box = (w, h) => ({l: 44, r: w - 10, t: 10, b: h - 32});
  const width = key => state.lit === key ? 3.4 : 2;

  const hist = canvasIn(el.querySelector('[data-panel=histogram]'), .82, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = box(w, h), {bins, fit} = state.est.histogram, a = state.alpha, ah = state.est.mle.alpha, top = xTop();
    const full = bins.filter(q => q.count), lo = 10 ** Math.floor(Math.log10(Math.min(...full.map(q => q.density))) - .3);
    const X = scale(1, top, b.l, b.r, true), Y = scale(lo, 10, b.b, b.t, true);
    frame(ctx, b, X, Y, {xs: decades(1, top), ys: decades(lo, 10), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'x', ylabel: ''});
    label(ctx, 'histogram, log bins', b.l + 8, b.t + 15, {colour: MUTED});
    curve(ctx, b, X, Y, x => density(a, x), 1, top, {colour: K[1], width: width('alpha'), dash: [6, 5]});
    if (fit) curve(ctx, b, X, Y, x => Math.exp(fit.intercept) * x ** fit.slope, 1, top, {colour: RED, width: width('hist')});
    curve(ctx, b, X, Y, x => density(ah, x), 1, top, {colour: K[2], width: width('mle')});
    ctx.fillStyle = K[0]; ctx.strokeStyle = PAPER; ctx.lineWidth = 1;
    for (const q of full) { ctx.beginPath(); ctx.arc(X(q.mid), Y(q.density), state.lit === 'x' ? 4.8 : 3.8, 0, 7); ctx.fill(); ctx.stroke(); }
  });
  const comp = canvasIn(el.querySelector('[data-panel=complementary]'), .82, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = box(w, h), {fit} = state.est.complementary, a = state.alpha, ah = state.est.mle.alpha, top = xTop(), lo = 10 ** (Math.floor(Math.log10(1 / state.n) + 1e-9) - .25);
    const X = scale(1, top, b.l, b.r, true), Y = scale(lo, 2, b.b, b.t, true);
    frame(ctx, b, X, Y, {xs: decades(1, top), ys: decades(lo, 1), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'x', ylabel: ''});
    label(ctx, 'complementary distribution P(x)', b.l + 8, b.t + 15, {colour: MUTED});
    curve(ctx, b, X, Y, x => survival(a, x), 1, top, {colour: K[1], width: width('alpha'), dash: [6, 5]});
    if (fit) curve(ctx, b, X, Y, x => Math.exp(fit.intercept) * x ** fit.slope, 1, top, {colour: INK, width: width('ccdf')});
    curve(ctx, b, X, Y, x => survival(ah, x), 1, top, {colour: K[2], width: width('mle')});
    ccdfDots(ctx, state.xs, X, Y, {r: state.lit === 'x' ? 2.8 : 2.1, gap: 3});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['histogram', '<span class="trial-swatch" style="--c: var(--trial-red)"></span>Line through the histogram'], ['complementary', '<span class="trial-swatch" style="--c: var(--ink)"></span>Line through <i>P</i>(<i>x</i>)'], ['mle', '<span class="trial-swatch" style="--c: var(--k3)"></span>Maximum likelihood <i class="k3">α̂</i>']]);
  const report = () => {
    outs.histogram.textContent = state.est.histogram.alpha.toFixed(2);
    outs.complementary.textContent = state.est.complementary.alpha.toFixed(2);
    outs.mle.textContent = `${state.est.mle.alpha.toFixed(3)} ± ${state.est.mle.sigma.toFixed(3)}`;
  };
  const update = () => { compute(); writeCode(); report(); hist.redraw(); comp.redraw(); };
  const index = v => { let k = 0; NS.forEach((m, i) => { if (Math.abs(Math.log(m / v)) < Math.abs(Math.log(NS[k] / v))) k = i; }); return k; };
  const nSlider = slider(controls, {label: 'Sample size <i>n</i>', min: 0, max: NS.length - 1, step: 1, value: index(state.n), play: 6,
    format: v => groupDigits(NS[v]), oninput: v => { state.n = NS[v]; update(); }});
  const aSlider = slider(controls, {label: 'True exponent <i class="k2">α</i>', min: 1.5, max: 3.5, step: .1, value: state.alpha,
    format: v => v.toFixed(1), oninput: v => { state.alpha = Math.round(v * 10) / 10; update(); }});
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New seed'});
  again.addEventListener('click', () => { state.seed += 1; update(); });
  controls.append(again);
  update();

  return {
    set(o) {
      if (o.n !== undefined) { state.n = o.n; nSlider.setValue(index(o.n)); }
      if (o.alpha !== undefined) { state.alpha = o.alpha; aSlider.setValue(o.alpha); }
      if (o.seed !== undefined) state.seed = o.seed;
      update();
    },
    highlight(key) { state.lit = key; hist.redraw(); comp.redraw(); }
  };
}
