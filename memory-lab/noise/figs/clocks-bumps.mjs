// "Pink noise from many clocks", figure 3: why log spacing gives 1/f. Each clock's Lorentzian times f,
// f·S(f) = sech(ln(2πfτ))/(2π), is one bump of the same shape, centred on the corner 1/(2πτ) of the log axis.
// Thin green: the bumps of ten clocks. Thick green: their sum. Dashed: the level 1/(2 ln 2). Purple: the peaks.
import {canvasIn, choice, readout, label, K, INK, MUTED} from '../../article.mjs';
import {spacing, bump, bumpSum, bumpSpread, cornerFrequency, plateau, middleBand} from '../engine-clocks.mjs';
import {logPlot, curve, band} from './clocks.mjs';

const COUNT = 10, F0 = 1e-5, F1 = .5;

export function build(el, {mode = 'log'} = {}) {
  const state = {mode, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);
  const sum = bumpSum;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const ts = spacing(COUNT, state.mode), lit = state.lit;
    const box = {l: 42, r: w - 12, t: 10, b: h - 34};
    const {X, Y} = logPlot(ctx, box, {f0: F0, f1: F1, s0: 0, s1: 1.25, ylin: [0, .5, 1], ylabel: 'f · S(f)'});
    band(ctx, box, X, middleBand(spacing(COUNT, 'log')));
    for (const t of ts) curve(ctx, box, X, Y, f => bump(t, f), F0, F1, {width: lit === 'bump' ? 2 : 1.1, alpha: .6});
    curve(ctx, box, X, Y, f => sum(ts, f), F0, F1, {width: lit === 'S' ? 3.6 : 2.4});
    ctx.strokeStyle = INK; ctx.lineWidth = lit === 'plateau' ? 2.2 : 1.1; ctx.setLineDash([6, 5]);
    ctx.beginPath(); ctx.moveTo(box.l, Y(plateau(2))); ctx.lineTo(box.r, Y(plateau(2))); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, '1/(2 ln 2) ≈ 0.72', box.l + 8, Y(plateau(2)) - 7, {colour: INK, size: 11.5});
    ctx.fillStyle = K[3];
    for (const t of ts) { const fc = cornerFrequency(t); ctx.beginPath(); ctx.arc(X(fc), Y(bump(t, fc)), lit === 'fc' ? 4.5 : 3, 0, 7); ctx.fill(); }
    label(ctx, `${COUNT} clocks, ${state.mode} spacing`, box.r - 8, box.t + 16, {align: 'right', colour: K[1], size: 12});
    label(ctx, 'height of each bump 1/(2π) ≈ 0.16', box.r - 8, box.t + 33, {align: 'right', colour: MUTED, size: 11.5});
  });

  const outs = readout(el, [['mid', '<span class="k3">Sum</span> at the middle of the band'], ['spread', 'Highest ÷ lowest in the band']]);
  const report = () => {
    const ts = spacing(COUNT, state.mode), [lo, hi] = middleBand(spacing(COUNT, 'log'));
    outs.mid.textContent = sum(ts, Math.sqrt(lo * hi)).toFixed(3);
    outs.spread.textContent = bumpSpread(ts, [lo, hi]).toFixed(2);
    el.dataset.mode = state.mode;
  };
  const picks = choice(el.querySelector('.fig-controls'), [['log', 'Log spacing'], ['linear', 'Linear spacing']], state.mode, v => { state.mode = v; report(); fig.redraw(); }, 'Spacing of the time constants');
  report();
  return {
    set(o) { if (o.mode) { state.mode = o.mode; picks.select(o.mode); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
