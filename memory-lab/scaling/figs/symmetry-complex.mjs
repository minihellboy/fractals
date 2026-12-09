// "Symmetry under zoom", complex exponents. The curve f(x) = x^α (1 + A cos(2π ln x / ln λ)) on log–log axes, with the
// trend x^α (green dashed) and the tops of the wiggles at x = λ^k (purple). The slider sets λ. The wiggles come once
// per factor λ, so the imaginary part ω = 2π / ln λ of the exponents α ± iω says how fast the curve oscillates in ln x.
import {canvasIn, slider, readout, label, K, LINE, SERIF} from '../../article.mjs';
import {PROFILE, logPeriodic, complexExponents} from '../engine-symmetry.mjs';

const LO = 1e-4, HI = 1;

export function build(el, {lambda = 3} = {}) {
  const state = {lambda, lit: null};
  const cap = el.querySelector('figcaption');
  const before = node => { cap ? cap.before(node) : el.append(node); return node; };
  const box = before(Object.assign(document.createElement('div'), {className: 'fig-canvas'}));

  const fig = canvasIn(box, .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const p = {alpha: PROFILE.alpha, amp: PROFILE.amp, lambda: state.lambda};
    const P = {l: 42, r: w - 10, t: 10, b: h - 28}, lx = Math.log10, y0 = -2.35, y1 = .25;
    const X = x => P.l + (lx(x) - lx(LO)) / (lx(HI) - lx(LO)) * (P.r - P.l), Y = y => P.b - (lx(y) - y0) / (y1 - y0) * (P.b - P.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(P.l, P.t, P.r - P.l, P.b - P.t);
    for (let e = -4; e <= 0; e++) label(ctx, e === 0 ? '1' : `10${'⁻'}${'⁰¹²³⁴'[-e]}`, X(10 ** e), P.b + 15, {align: 'center', size: 11});
    for (let e = -2; e <= 0; e++) label(ctx, e === 0 ? '1' : `10⁻${'⁰¹²'[-e]}`, P.l - 5, Y(10 ** e) + 4, {align: 'right', size: 11});
    label(ctx, 'x (log scale) →', P.r, h - 1, {align: 'right', size: 11});
    const N = 900, xs = Array.from({length: N + 1}, (_, i) => LO * (HI / LO) ** (i / N));
    const path = (g, colour, width, dash = []) => { ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath(); xs.forEach((x, i) => i ? ctx.lineTo(X(x), Y(g(x))) : ctx.moveTo(X(x), Y(g(x)))); ctx.stroke(); ctx.setLineDash([]); };
    path(x => x ** p.alpha, K[2], state.lit === 'alpha' ? 2.6 : 1.4, [6, 5]);
    path(x => logPeriodic(x, p), K[0], state.lit === 'f' ? 3.2 : 2.2);
    ctx.fillStyle = K[3];
    for (let k = 0; state.lambda ** -k >= LO; k++) { const x = state.lambda ** -k; ctx.beginPath(); ctx.arc(X(x), Y(logPeriodic(x, p)), state.lit === 'lambda' ? 5 : 3.6, 0, 7); ctx.fill(); }
    label(ctx, 'f', P.l + 10, P.t + 16, {colour: K[0], font: SERIF, size: 16});
  });

  const controls = before(Object.assign(document.createElement('div'), {className: 'fig-controls'}));
  const ls = slider(controls, {label: 'zoom factor <i class="k4">λ</i>', min: Math.log(1.5), max: Math.log(12), step: 'any', value: Math.log(state.lambda), format: v => `λ = ${Math.exp(v).toFixed(2)}`,
    oninput: v => { state.lambda = Math.exp(v); report(); fig.redraw(); }});
  const outs = readout(el, [['exp', 'exponents <i class="k3">α</i> ± <i>iω</i> ='], ['per', 'wiggles per factor 10 =']]);
  before(el.querySelector('.fig-readout'));
  const report = () => {
    const im = complexExponents(PROFILE.alpha, state.lambda, 1)[2].im;
    outs.exp.textContent = `0.5 ± ${im.toFixed(2)}i`;
    outs.per.textContent = (Math.log(10) / Math.log(state.lambda)).toFixed(2);
  };
  report();
  return {
    set(o) { if (o.lambda) { state.lambda = o.lambda; ls.setValue(Math.log(o.lambda)); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
