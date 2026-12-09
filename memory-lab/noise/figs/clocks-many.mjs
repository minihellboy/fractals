// "Pink noise from many clocks", figure 2: the sum of K clocks with the time constants τ_j = 2, 4, 8, … (log spacing)
// or the same ends with equal steps (linear spacing). Thin green: the exact spectrum of each clock. Thick green: their
// sum. Blue: the spectrum measured from 262,144 steps of the summed signal. Purple: the corner of each clock.
// Shaded: the middle band, where the slope is fitted.
import {canvasIn, slider, choice, readout, label, K, MUTED, FAINT} from '../../article.mjs';
import {spacing, clockSpectrum, sumSpectrum, cornerFrequency, middleBand, createClockSum, measureProgram, bandSlope, theorySlope, MANY} from '../engine-clocks.mjs';
import {logPlot, curve, measured, band, runner, stepButton, fmt, groupDigits} from './clocks.mjs';

export function build(el, {K: count = 10, mode = 'log', seed = 1} = {}) {
  const state = {K: count, mode, seed, lit: null, m: null, pieces: 0};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);
  const taus = () => spacing(state.K, state.mode);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const ts = taus(), lit = state.lit, f0 = 1 / MANY.segment;
    const box = {l: 46, r: w - 12, t: 10, b: h - 34};
    const {X, Y} = logPlot(ctx, box, {f0, f1: .5, s0: 1e-2, s1: 3e4, ylabel: 'S(f)'});
    const mid = middleBand(ts);
    if (mid) { band(ctx, box, X, mid, lit === 'band' ? '#e3e0d2' : FAINT); }
    // each clock and its corner
    for (const t of ts) curve(ctx, box, X, Y, f => clockSpectrum(t, f), f0, .5, {width: lit === 'K' ? 1.8 : 1, alpha: lit === 'K' ? .75 : .45});
    measured(ctx, box, X, Y, state.m);
    curve(ctx, box, X, Y, f => sumSpectrum(ts, f), f0, .5, {width: lit === 'S' ? 3.6 : 2.4});
    ctx.fillStyle = K[3];
    for (const t of ts) {
      const fc = cornerFrequency(t);
      ctx.beginPath(); ctx.arc(X(fc), Y(clockSpectrum(t, fc)), lit === 'fc' ? 4.5 : 3, 0, 7); ctx.fill();
      ctx.beginPath(); ctx.moveTo(X(fc), box.b); ctx.lineTo(X(fc) - 4, box.b - 8); ctx.lineTo(X(fc) + 4, box.b - 8); ctx.fill();
    }
    if (mid) label(ctx, 'band of the fit', X(Math.sqrt(mid[0] * mid[1])), box.t + 16, {align: 'center', colour: MUTED, size: 11.5});
    label(ctx, `${state.K} clock${state.K > 1 ? 's' : ''}, ${state.mode} spacing`, box.r - 8, box.t + 16, {align: 'right', colour: K[1], size: lit === 'K' ? 13.5 : 12, weight: lit === 'K' ? 600 : ''});
    if (state.pieces < MANY.count) label(ctx, `measuring … ${state.pieces} of ${MANY.count} pieces`, box.r - 8, box.t + 33, {align: 'right', colour: MUTED, size: 11.5});
  });

  const outs = readout(el, [['slope', 'Fitted slope, measured'], ['theory', 'Slope of the <span class="k3">sum</span>'], ['taus', 'Time constants <i class="k2">τ</i>']]);
  const report = () => {
    const ts = taus(), mid = middleBand(ts);
    outs.theory.textContent = mid ? fmt(theorySlope(f => sumSpectrum(ts, f), ...mid)) : 'no band';
    outs.slope.textContent = !mid ? 'no band: K ≥ 4' : state.pieces < MANY.count ? '…' : fmt(bandSlope(state.m, ...mid));
    const show = ts.map(t => groupDigits(Math.round(t)));
    outs.taus.textContent = show.length > 5 ? `${show.slice(0, 3).join(', ')}, …, ${show.at(-1)}` : show.join(', ');
    el.dataset.state = `${state.K},${state.mode},${state.seed}`;
  };

  const work = runner(el, () => { report(); fig.redraw(); });
  const measure = () => {
    state.m = null; state.pieces = 0; delete el.dataset.measured;
    const gen = (function* () {
      const g = measureProgram(createClockSum(taus(), state.seed).fill, MANY.segment, MANY.count);
      let r;
      while (!(r = g.next()).done) { if (r.value.done) { state.pieces = r.value.avg.count; state.m = r.value.avg.result(); } yield; }
      return r.value;
    })();
    report(); fig.redraw();
    work.run(gen, m => { state.m = m; report(); el.dataset.measured = `${state.K},${state.mode},${state.seed}`; });
  };

  const controls = el.querySelector('.fig-controls');
  const ks = slider(controls, {label: 'Clocks <i class="k2">K</i>', min: 1, max: 10, step: 1, value: state.K, oninput: v => { state.K = v; measure(); }});
  const picks = choice(controls, [['log', 'Log spacing'], ['linear', 'Linear spacing']], state.mode, v => { state.mode = v; measure(); }, 'Spacing of the time constants');
  stepButton(controls, '↻ New sample', () => { state.seed++; measure(); });
  measure();

  return {
    set(o) {
      if (o.K !== undefined) { state.K = o.K; ks.setValue(o.K); }
      if (o.mode) { state.mode = o.mode; picks.select(o.mode); }
      measure();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
