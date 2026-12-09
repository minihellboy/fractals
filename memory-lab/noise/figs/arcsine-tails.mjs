// "How unfair a fair game looks", last figure: the probability that one player (either one) is ahead for at least
// the fraction a of the game. The stems are the exact law of a game of 2n tosses (strong in the two tails that count),
// the green curve is the arcsine density, and the purple lines are the thresholds 1 − a and a.
import {canvasIn, slider, choice, readout, axes, label, K, LINE} from '../../article.mjs';
import {leadLaw, leaderAtLeast, leaderAtLeastLimit} from '../engine-arcsine.mjs';
import {fractionAxis, densityCurve, pct, fill} from './arcsine.mjs';
import {stems, TOP} from './arcsine-exact.mjs';

export function build(el, {a = .9, n = 100} = {}) {
  const state = {a, n, p: leadLaw(n), lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');
  const inTail = k => Math.max(k, state.n - k) >= state.a * state.n - 1e-9;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 30, r: w - 14, t: 16, b: h - 38}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: TOP});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let v = 2; v <= TOP; v += 2) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, String(v), box.l - 5, Y(v) + 4, {align: 'right', size: 11}); }
    // the two tails, shaded
    const lo = 1 - state.a, hi = state.a, litA = state.lit === 'a';
    ctx.fillStyle = fill(K[3], litA ? .16 : .08);
    ctx.fillRect(box.l, box.t, X(lo) - box.l, box.b - box.t); ctx.fillRect(X(hi), box.t, box.r - X(hi), box.b - box.t);
    fractionAxis(ctx, box, X, {title: 'fraction of the game blue is ahead'});
    densityCurve(ctx, box, X, Y, {width: state.lit === 'density' ? 3.2 : 2});
    stems(ctx, X, Y, state.p, {lit: state.lit === 'law', strong: inTail});
    ctx.strokeStyle = K[3]; ctx.lineWidth = litA ? 3 : 1.8;
    for (const v of [lo, hi]) { ctx.beginPath(); ctx.moveTo(X(v), box.t); ctx.lineTo(X(v), box.b); ctx.stroke(); }
    if (Math.abs(hi - lo) < 1e-6) {
      label(ctx, `a = 1 − a = ${hi.toFixed(2)}`, X(.5), box.t + 14, {align: 'center', colour: K[3], weight: 500, size: 12});
    } else if (X(hi) - X(lo) < 150) {
      label(ctx, `1 − a = ${lo.toFixed(2)}`, Math.max(box.l + 4, X(lo) - 5), box.t + 14, {align: 'right', colour: K[3], weight: 500, size: 12});
      label(ctx, `a = ${hi.toFixed(2)}`, Math.min(box.r - 4, X(hi) + 5), box.t + 14, {colour: K[3], weight: 500, size: 12});
    } else {
      label(ctx, `1 − a = ${lo.toFixed(2)}`, X(lo) + 5, box.t + 14, {colour: K[3], weight: 500, size: 12});
      label(ctx, `a = ${hi.toFixed(2)}`, X(hi) - 5, box.t + 14, {align: 'right', colour: K[3], weight: 500, size: 12});
    }
  });

  const outs = readout(el, [['exact', ''], ['limit', 'Arcsine limit']]);
  const head = outs.exact.parentElement, lbl = document.createElement('span');
  head.prepend(lbl);
  const report = () => {
    lbl.innerHTML = `Exact, 2<i>n</i> = ${(2 * state.n).toLocaleString('en')} `;
    outs.exact.textContent = pct(leaderAtLeast(state.n, state.a));
    outs.limit.textContent = pct(leaderAtLeastLimit(state.a));
    el.dataset.a = state.a.toFixed(2); el.dataset.n = state.n;
  };
  const update = () => { report(); fig.redraw(); };
  const aSlider = slider(controls, {label: 'Threshold <i class="k4">a</i>', min: .5, max: 1, step: .01, value: state.a,
    format: v => `${Math.round(v * 100)} %`, oninput: v => { state.a = Math.round(v * 100) / 100; update(); }});
  const picks = choice(controls, [[10, '2n = 20'], [100, '200'], [1000, '2,000']], state.n, v => { state.n = Number(v); state.p = leadLaw(state.n); update(); }, 'Length of the game');
  report();

  return {
    set(o) {
      if (o.a !== undefined) { state.a = o.a; aSlider.setValue(o.a); }
      if (o.n !== undefined) { state.n = o.n; state.p = leadLaw(o.n); picks.select(o.n); }
      update();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
