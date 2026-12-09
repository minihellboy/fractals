// A straight line is not proof. Two samples on log–log axes, as complementary distributions: one from a power law
// (blue), one from the tail of a log-normal distribution (red). Each has the straight line fitted by least squares
// (dashed). Both lines fit with r² above 0.99, and the maximum-likelihood formula returns a plausible α̂ for both,
// while Clauset, Shalizi & Newman's Vuong likelihood-ratio test (R, z, p) separates them once the sample is large enough.
import {canvasIn, choice, readout, label, K, MUTED, RED} from '../../article.mjs';
import {paretoSample, logNormalTail, complementaryFit, mle, vuongLogNormal, truncatedLogNormalSurvival} from '../engine-trial.mjs';
import {scale, frame, decades, decadeLabel, ccdfDots, groupDigits, fmt} from './trial.mjs';

const SAMPLES = [['power', K[0], n => paretoSample(n, 2.5, 1)], ['lognormal', RED, n => logNormalTail(n)]];
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
const fmtP = p => {
  if (p >= .01) return p.toFixed(2);
  if (p >= 1e-4) return p.toFixed(4);
  const k = Math.floor(Math.log10(Math.max(p, 1e-300)));
  return `< 10${[...String(k + 1)].map(c => SUP[c] || c).join('')}`;
};
const fmtVuong = v => Math.abs(v.R) < 1e-6 ? 'R = 0.0 (p = 1.00)' : `R = ${fmt(v.R, 1)}, z = ${fmt(v.z, 2)} (p ${v.p < 1e-4 ? fmtP(v.p) : '= ' + fmtP(v.p)})`;

export function build(el, {n = 1000} = {}) {
  const state = {n, data: null, lit: null};
  const compute = () => {
    state.data = SAMPLES.map(([key, colour, draw]) => {
      const xs = draw(state.n), c = complementaryFit(xs), v = vuongLogNormal(xs);
      return {key, colour, xs, fit: c.fit, r2: c.r2, alpha: mle(xs).alpha, vuong: v};
    });
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 12, t: 10, b: h - 32};
    const top = 10 ** Math.ceil(Math.max(...state.data.map(d => Math.log10(d.xs.at(-1)))) + 1e-9), lo = 10 ** (Math.floor(Math.log10(1 / state.n) + 1e-9) - .25);
    const X = scale(1, top, box.l, box.r, true), Y = scale(lo, 2, box.b, box.t, true);
    frame(ctx, box, X, Y, {xs: decades(1, top), ys: decades(lo, 1), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'x'});
    label(ctx, `fraction of values ≥ x, n = ${groupDigits(state.n)} each`, box.l + 8, box.t + 15, {colour: MUTED});
    for (const d of state.data) {
      const lit = state.lit === d.key;
      ccdfDots(ctx, d.xs, X, Y, {colour: d.colour, r: lit ? 2.6 : 1.8});
      ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
      ctx.strokeStyle = d.colour; ctx.lineWidth = lit ? 2.6 : 1.5; ctx.setLineDash([6, 5]); ctx.beginPath();
      const end = d.xs.at(-1) * 3, y = x => Math.exp(d.fit.intercept) * x ** d.fit.slope;
      ctx.moveTo(X(1), Y(y(1))); ctx.lineTo(X(end), Y(y(end))); ctx.stroke(); ctx.setLineDash([]);
      // fitted truncated log-normal alternative curve (especially prominent when hovering the Vuong test)
      if (d.key === 'lognormal' && Number.isFinite(d.vuong.mu)) {
        ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'vuong' ? 3 : 1.5; ctx.globalAlpha = state.lit === 'vuong' ? 1 : .7;
        ctx.beginPath();
        for (let i = 0; i <= 140; i++) {
          const xv = 10 ** (Math.log10(top) * i / 140), sv = truncatedLogNormalSurvival(xv, d.vuong.mu, d.vuong.sigma);
          if (!(sv >= lo * .5)) break;
          i ? ctx.lineTo(X(xv), Y(sv)) : ctx.moveTo(X(xv), Y(sv));
        }
        ctx.stroke(); ctx.globalAlpha = 1;
      }
      ctx.restore();
    }
  });

  const outs = readout(el, [
    ['power', '<span class="trial-swatch" style="--c: var(--k1)"></span>Power law: <i class="k3">α̂</i> and <i>r</i>²'],
    ['lognormal', '<span class="trial-swatch" style="--c: var(--trial-red)"></span>Log-normal: <i class="k3">α̂</i> and <i>r</i>²'],
    ['vPower', '<span class="trial-swatch" style="--c: var(--k1)"></span>Vuong vs log-normal'],
    ['vLog', '<span class="trial-swatch" style="--c: var(--trial-red)"></span>Vuong vs log-normal'],
  ]);
  const report = () => {
    for (const d of state.data) outs[d.key].textContent = `${d.alpha.toFixed(2)}, ${d.r2.toFixed(4)}`;
    outs.vPower.textContent = fmtVuong(state.data[0].vuong);
    outs.vLog.textContent = fmtVuong(state.data[1].vuong);
  };
  const picks = choice(el.querySelector('.fig-controls'), [[1000, 'n = 1,000'], [10000, '10,000'], [100000, '100,000']], state.n, v => { state.n = Number(v); compute(); report(); fig.redraw(); }, 'Sample size');
  report();
  return {
    set(o) { if (o.n !== undefined) { state.n = o.n; picks.select(o.n); compute(); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
