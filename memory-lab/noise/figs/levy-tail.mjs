// Heavy tails: for 100,000 numbers of each law, the fraction whose size is above r, on log–log axes. Blue: the
// samples. Green, dashed: the exact tails. A power-law tail is a straight line; the Gaussian tail falls off a cliff.
import {canvasIn, readout, label, K, INK, MUTED, SANS} from '../../article.mjs';
import {LAWS, NAME, TAIL, TAIL_N, sizes, above, tailSlope} from '../engine-levy.mjs';
import {scale, frame, clip, decades, decadeLabel, button, minus, groupDigits} from './levy.mjs';

const R0 = .1, R1 = 1e6, P0 = 1e-5;
// where each curve gets its name: at r, to the right of the curve or below and to the left of it
const AT = {gauss: [2.6, 'right'], cauchy: [1000, 'left'], levy: [1e5, 'left']};
const SLOPE = {gauss: '', cauchy: ': slope −1', levy: ': slope −½'};

export function build(el, {seed = 1} = {}) {
  const state = {seed, data: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const compute = () => { state.data = Object.fromEntries(LAWS.map(l => [l, sizes(l, TAIL_N, state.seed)])); };
  compute();

  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 46, r: w - 12, t: 12, b: h - 34};
    const X = scale(R0, R1, box.l, box.r, true), Y = scale(P0 * .6, 1.6, box.b, box.t, true);
    frame(ctx, box, X, Y, {xs: decades(-1, 6), ys: decades(-5, 0), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'size r'});
    label(ctx, 'fraction of sizes above r', box.l + 8, box.b - 8, {colour: MUTED});
    clip(ctx, box);
    for (const l of LAWS) {
      // the sample: the value of rank i from the top has the fraction i/n above it (thinned to one dot per 2 px)
      const s = state.data[l], n = s.length; let lx = -1e9, ly = -1e9;
      ctx.fillStyle = K[0];
      for (let j = n - 1; j >= 0; j--) {
        if (s[j] <= R0) break;
        const px = X(s[j]), py = Y((n - j) / n);
        if (Math.abs(px - lx) + Math.abs(py - ly) < 2) continue;
        lx = px; ly = py; ctx.beginPath(); ctx.arc(px, py, state.lit === 'x' ? 2.6 : 1.9, 0, 7); ctx.fill();
      }
      // the exact tail
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'tail' ? 3.2 : 1.8; ctx.setLineDash([6, 4]); ctx.beginPath();
      let started = false;
      for (let i = 0; i <= 400; i++) {
        const r = R0 * (R1 / R0) ** (i / 400), p = TAIL[l](r);
        if (!(p > P0 * .3)) break;
        started ? ctx.lineTo(X(r), Y(p)) : ctx.moveTo(X(r), Y(p)); started = true;
      }
      ctx.stroke(); ctx.setLineDash([]);
    }
    // the window of the fitted slope
    ctx.fillStyle = K[2]; ctx.globalAlpha = state.lit === 'slope' || state.lit === 'alpha' ? .14 : .06; ctx.fillRect(X(10), box.t, X(1000) - X(10), box.b - box.t); ctx.globalAlpha = 1;
    ctx.restore();
    for (const l of LAWS) {
      const [r, side] = AT[l], text = NAME[l] + SLOPE[l];
      ctx.font = `500 12px ${SANS}`; const tw = ctx.measureText(text).width;
      const x = side === 'right' ? X(r) + 8 : X(r) - 6 - tw, y = Y(TAIL[l](r)) + (side === 'right' ? 4 : 15);
      const litA = state.lit === 'alpha' && l !== 'gauss';
      label(ctx, text, Math.max(box.l + 4, x), y, {colour: litA ? K[1] : INK, size: 12, weight: litA ? 700 : 500});
    }
  });

  const controls = el.querySelector('.fig-controls');
  button(controls, '↻ New sample', () => { state.seed += 1; update(); });
  const outs = readout(el, [['cauchy', 'Cauchy slope'], ['levy', 'Lévy slope'], ['three', 'Sizes above 3: Gaussian · Cauchy']]);
  const report = () => {
    for (const l of ['cauchy', 'levy']) outs[l].textContent = minus(tailSlope(state.data[l]).toFixed(3));
    outs.three.textContent = LAWS.slice(0, 2).map(l => groupDigits(Math.round(above(state.data[l], 3) * TAIL_N))).join(' · ');
    el.dataset.seed = state.seed;
  };
  const update = () => { compute(); report(); fig.redraw(); };
  report();

  return {
    set(o) { if (o.seed !== undefined) { state.seed = o.seed; update(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
