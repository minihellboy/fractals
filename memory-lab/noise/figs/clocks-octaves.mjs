// "Pink noise from many clocks", small multiples: the spectrum of the dice sum for one number of rows K, measured from
// 131,072 steps (blue), with a line of slope −1 (green) over the band from 2/2^(K−1) to 1/8 (shaded). No controls.
import {canvasIn, label, K as KC, MUTED} from '../../article.mjs';
import {diceProgram, diceSpectrum, diceBand, measureProgram, bandSlope, DICE} from '../engine-clocks.mjs';
import {logPlot, curve, measured, band, runner, fmt} from './clocks.mjs';

export function build(el, {K = 8, seed = 1} = {}) {
  const state = {m: null, slope: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 38, r: w - 8, t: 8, b: h - 30}, f0 = 1 / DICE.segment;
    const {X, Y} = logPlot(ctx, box, {f0, f1: .5, s0: 1, s1: 3e4, xlabel: 'f', small: true});
    const mid = diceBand(K);
    if (mid) band(ctx, box, X, mid);
    measured(ctx, box, X, Y, state.m, {r: 2, width: 1});
    if (mid) {
      const fm = Math.sqrt(mid[0] * mid[1]), c = fm * diceSpectrum(K, fm);
      curve(ctx, box, X, Y, f => c / f, mid[0], mid[1], {width: state.lit === 'slope' ? 3.4 : 2.2});
    }
    label(ctx, `K = ${K}`, box.r - 6, box.t + 15, {align: 'right', colour: KC[1], size: 12.5, weight: 500});
    label(ctx, state.m ? (mid ? `slope ${fmt(state.slope)}` : 'no 1/f band') : 'measuring …', box.r - 6, box.t + 31, {align: 'right', colour: mid ? KC[2] : MUTED, size: 11.5});
  });
  const work = runner(el, () => fig.redraw());
  work.run((function* () {
    const g = measureProgram(diceProgram(K, seed).fill, DICE.segment, DICE.count);
    let r; while (!(r = g.next()).done) yield;
    return r.value;
  })(), m => {
    state.m = m; const mid = diceBand(K);
    state.slope = mid ? bandSlope(m, ...mid) : null;
    el.dataset.slope = state.slope === null ? 'none' : state.slope.toFixed(3);
  });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
