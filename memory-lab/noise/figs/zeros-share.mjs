// The share of the run taken by the longest gap, over 1,000 walks of 4,096 steps (seeds 1 … 1,000). Purple bars: a
// histogram of the shares in 20 bins. Green: the mean share. Ticks 1, 2, 3: the three walks drawn above. The walks
// run 50 per frame, so the histogram grows while the reader watches.
import {canvasIn, animate, readout, label, K, INK, LINE} from '../../article.mjs';
import {longestShare, shareSummary, SHARE} from '../engine-zeros.mjs';
import {pct, thousands} from './zeros.mjs';

const BINS = 20;

export function build(el) {
  const {L, runs} = SHARE, xs = new Float64Array(runs), state = {done: 0, lit: null};
  const marks = [1, 2, 3].map(seed => [seed, longestShare(L, seed)]);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 26, t: 30, b: h - 42}, top = 160;
    const X = v => box.l + v * (box.r - box.l), Y = c => box.b - c / top * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke();
    for (const c of [0, 50, 100, 150]) label(ctx, String(c), box.l - 6, Y(c) + 4, {align: 'right', size: 11});
    for (const v of [0, .25, .5, .75, 1]) label(ctx, pct(v), X(v), box.b + 14, {align: 'center', size: 11});
    label(ctx, 'share of the run taken by the longest gap →', w - 14, 14, {align: 'right', size: 11});
    label(ctx, 'walks', box.l + 6, 14, {size: 11});
    const counts = new Array(BINS).fill(0);
    for (let i = 0; i < state.done; i++) counts[Math.min(BINS - 1, Math.floor(xs[i] * BINS))]++;
    ctx.fillStyle = K[3]; ctx.globalAlpha = state.lit === 'gap' ? .95 : .7;
    counts.forEach((c, i) => { const x0 = X(i / BINS) + 1, x1 = X((i + 1) / BINS) - 1; ctx.fillRect(x0, Y(c), x1 - x0, box.b - Y(c)); });
    ctx.globalAlpha = 1;
    if (state.done) {
      const m = shareSummary(xs.subarray(0, state.done)).mean;
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'mean' ? 3 : 2; ctx.beginPath(); ctx.moveTo(X(m), box.t); ctx.lineTo(X(m), box.b); ctx.stroke();
      label(ctx, `mean ${pct(m)}`, X(m) - 6, box.t + 10, {align: 'right', colour: K[2], size: 12, weight: 500});
    }
    for (const [seed, v] of marks) {
      const mx = X(v);
      ctx.strokeStyle = INK; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(mx, box.b + 19); ctx.lineTo(mx, box.b + 26); ctx.stroke();
      label(ctx, String(seed), mx, box.b + 37, {align: 'center', size: 10.5, colour: INK, weight: 500});
    }
  });
  const outs = readout(el, [['run', 'Walks'], ['mean', 'Mean share'], ['half', 'Walks with a gap over half the run']]);
  const report = () => {
    const s = state.done ? shareSummary(xs.subarray(0, state.done)) : null;
    outs.run.textContent = thousands(state.done);
    outs.mean.textContent = s ? s.mean.toFixed(3) : '…';
    outs.half.textContent = s ? pct(s.aboveHalf) : '…';
    if (state.done === runs) el.dataset.done = 'true';
  };
  const run = animate(el, dt => {
    const n = dt > 1 ? runs : 50;
    for (let i = 0; i < n && state.done < runs; i++) { xs[state.done] = longestShare(L, state.done + 1); state.done++; }
    report(); fig.redraw();
    return state.done < runs;
  });
  el.addEventListener('onscreen', () => { if (state.done < runs) run.start(); });
  report();
  return {highlight(key) { state.lit = key; fig.redraw(); }};
}
