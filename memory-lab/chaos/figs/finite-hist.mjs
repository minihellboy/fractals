// "Chaos on a computer": where a long run of the rounded logistic map at r = 4 spends its time. Blue bars: the share
// of 10,000 passes that fall into each of 40 bins of [0, 1]. Green curve: the share that a true run follows, from the
// density 1 / (π √(x(1 − x))). A small figure without controls; the bars fill as the passes run.
import {canvasIn, animate, label, K, INK, MUTED, LINE} from '../../article.mjs';
import {runHistogram, arcsineShare, logisticStep, startState, findCycle} from '../engine-finite.mjs';

const BINS = 40, TOP = .16;

export function build(el, {bits = 30, x0 = .3, passes = 10000} = {}) {
  const state = {done: 0, lit: null};
  const {tail, period} = findCycle(logisticStep(bits), startState('logistic', x0, bits));
  const marks = [1000, 2500, 5000, passes].map(n => runHistogram(bits, x0, n, BINS)), sizes = [1000, 2500, 5000, passes];
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const i = Math.min(3, Math.floor(state.done)), counts = marks[i], n = sizes[i];
    const box = {l: 12, r: w - 8, t: 24, b: h - 22}, bw = (box.r - box.l) / BINS, Y = v => box.b - Math.min(TOP, v) / TOP * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (let j = 0; j < BINS; j++) {
      const v = counts[j] / n; ctx.fillStyle = K[0]; ctx.globalAlpha = state.lit === 'x' ? 1 : .8;
      ctx.fillRect(box.l + j * bw + .5, Y(v), bw - 1, box.b - Y(v));
      if (v > TOP) {
        const right = j < BINS / 2;
        label(ctx, `↑ ${Math.round(v * 100)}%`, right ? box.l + (j + 1) * bw + 4 : box.l + j * bw - 4, box.t + 14, {align: right ? 'left' : 'right', colour: K[0], size: 12, weight: 500});
      }
    }
    ctx.globalAlpha = 1;
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'rho' ? 3 : 1.8; ctx.beginPath();
    for (let j = 0; j < BINS; j++) { const y = Y(arcsineShare(j / BINS, (j + 1) / BINS)); ctx.lineTo(box.l + j * bw, y); ctx.lineTo(box.l + (j + 1) * bw, y); }
    ctx.stroke();
    label(ctx, '0', box.l, box.b + 15, {align: 'center', size: 11}); label(ctx, '1', box.r, box.b + 15, {align: 'center', size: 11}); label(ctx, 'x', (box.l + box.r) / 2, box.b + 15, {align: 'center', colour: K[0], size: 13});
    label(ctx, `${n.toLocaleString('en-US')} passes`, box.r, 15, {align: 'right', size: 11.5});
    label(ctx, `loop ${period.toLocaleString('en-US')}`, box.l, 15, {colour: K[3], size: 11.5, weight: 500});
  });
  const anim = animate(el, dt => { state.done += dt * 1.6; fig.redraw(); return state.done < 3; });
  el.dataset.tail = tail; el.dataset.period = period;
  el.addEventListener('onscreen', () => { if (!state.done) anim.start(); });
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
