// How wide is the mean of n samples? For each law and each n, 400 means of n samples and the interquartile range
// of those 400 numbers, on log–log axes. Green: the exact width IQR(1) · n^(1/α − 1). The chosen law is drawn in
// colour, the other two in grey. The work runs a little in each frame while the figure is on the screen.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, PAPER} from '../../article.mjs';
import {LAWS, NAME, ALPHA, SIZES, widthStudy, widthSlope, widthExponent, theoryIQR} from '../engine-levy.mjs';
import {scale, frame, clip, decades, decadeLabel, button, num, minus, ALPHA_TEXT} from './levy.mjs';

const done = new Map();          // `${law}:${seed}` → the finished rows, shared by every copy of the figure
const GREY = '#b9bcbf', SLOPE = {gauss: 'slope −½', cauchy: 'slope 0', levy: 'slope 1'};

export function build(el, {law = 'cauchy', seed = 1} = {}) {
  const state = {law, seed, rows: {}, it: null, busy: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 92, t: 14, b: h - 34};
    const X = scale(.7, 1.4e4, box.l, box.r, true), Y = scale(10 ** -2.4, 10 ** 5.4, box.b, box.t, true);
    frame(ctx, box, X, Y, {xs: decades(0, 4), ys: decades(-2, 5), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'samples per mean, n'});
    label(ctx, 'IQR of the mean', box.l + 8, box.t + 15, {colour: MUTED});
    const order = LAWS.filter(l => l !== state.law).concat(state.law);
    for (const l of order) {
      const on = l === state.law, litS = state.lit === 'slope' || state.lit === 'alpha';
      // the exact width: a straight line of slope 1/α − 1
      clip(ctx, box);
      ctx.strokeStyle = on ? K[2] : GREY; ctx.lineWidth = on ? (litS ? 3.6 : 2.2) : 1.2;
      ctx.beginPath(); ctx.moveTo(X(.7), Y(theoryIQR(l, .7))); ctx.lineTo(X(1.4e4), Y(theoryIQR(l, 1.4e4))); ctx.stroke();
      // the measured widths
      for (const r of state.rows[l] || []) {
        ctx.fillStyle = on ? K[0] : GREY; ctx.strokeStyle = PAPER; ctx.lineWidth = 1;
        ctx.beginPath(); ctx.arc(X(r.n), Y(r.iqr), on ? (state.lit === 'iqr' ? 6 : 4.6) : 3.2, 0, 7); ctx.fill(); ctx.stroke();
      }
      ctx.restore();
      const y = Y(theoryIQR(l, 1e4));
      label(ctx, NAME[l], box.r + 6, y - 2, {colour: on ? INK : MUTED, size: 12, weight: on ? 500 : ''});
      label(ctx, SLOPE[l], box.r + 6, y + 13, {colour: on ? (state.lit === 'alpha' ? K[1] : K[2]) : MUTED, size: 11.5, weight: on && state.lit === 'alpha' ? 700 : ''});
    }
    if (!done.has(`${state.law}:${state.seed}`)) label(ctx, 'computing …', box.r - 6, box.b - 10, {align: 'right', colour: MUTED});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, LAWS.map(l => [l, `${NAME[l]}, α = ${ALPHA_TEXT[ALPHA[l]]}`]), state.law, v => { state.law = v; report(); fig.redraw(); run.start(); }, 'Law');
  button(controls, '↻ New sample', () => { state.seed += 1; start(); });
  const outs = readout(el, [['fit', 'Measured slope'], ['theory', 'Exact <i class="k3">1/α − 1</i>'], ['last', 'IQR at <i>n</i> = 10,000']]);
  const report = () => {
    const rows = state.rows[state.law] || [], full = rows.length === SIZES.length;
    outs.fit.textContent = rows.length > 2 ? minus(widthSlope(rows).toFixed(3)) : '…';
    outs.theory.textContent = minus(widthExponent(ALPHA[state.law]).toFixed(1));
    outs.last.textContent = full ? num(rows.at(-1).iqr) : '…';
    el.dataset.law = state.law; el.dataset.seed = state.seed;
    if (LAWS.every(l => done.has(`${l}:${state.seed}`))) el.dataset.studied = String(state.seed); else delete el.dataset.studied;
  };

  // the chosen law first, then the other two
  const next = () => {
    for (const l of [state.law, ...LAWS]) {
      const key = `${l}:${state.seed}`;
      if (done.has(key)) { state.rows[l] = done.get(key); continue; }
      return {law: l, key, it: widthStudy(l, state.seed)};
    }
    return null;
  };
  const run = animate(el, dt => {
    const until = performance.now() + (dt > 1e3 ? 1e9 : 9);
    while (performance.now() < until) {
      if (!state.busy) state.busy = next();
      if (!state.busy) break;
      const step = state.busy.it.next();
      state.rows[state.busy.law] = step.value.slice();
      if (step.done) { done.set(state.busy.key, step.value); state.busy = null; }
    }
    report(); fig.redraw();
    return state.busy !== null || next() !== null;
  });
  const start = () => { state.rows = {}; state.busy = null; next(); report(); fig.redraw(); run.start(); };
  next(); report();

  return {
    set(o) {
      if (o.law) { state.law = o.law; picks.select(o.law); }
      if (o.seed !== undefined && o.seed !== state.seed) { state.seed = o.seed; start(); }
      report(); fig.redraw(); run.start();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
