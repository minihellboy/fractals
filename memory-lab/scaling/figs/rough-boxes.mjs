// "A curve rough at every scale", figure 4: box counting. Left: the graph of W over [0, 1], scaled by (1 − a)/2.2 so
// that it fits in a unit square, and the boxes of side δ = 3^(−k) that it meets. Right: ln(count) against ln(1/δ)
// for k = 1, …, 5; the green line is fitted to k = 2, …, 5 and its slope estimates the dimension. The dashed line has
// the slope of the formula 2 + ln a / ln b. Controls: a, and the box side δ.
import {canvasIn, animate, slider, readout, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {partialSum, boxColumns, boxEstimate, dimension, regime} from '../engine-rough.mjs';
import {plotRange} from './rough.mjs';

const B = 3, N = 16, K_MAX = 5;

export function build(el, {a = .7, k = 3} = {}) {
  const state = {a, k, fill: 1, lit: null, est: null, cols: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const compute = () => { state.est = boxEstimate(state.a, B, {N, K: K_MAX}); state.cols = boxColumns(state.a, B, N, B ** state.k, 16, state.est.scale, .5); };
  compute();

  // side by side on a wide figure; on a narrow one the plot goes under the square
  const stacked = el.clientWidth < 560;
  const fig = canvasIn(el.querySelector('.fig-canvas'), stacked ? 1.65 : .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {a, k, est, cols} = state, side = stacked ? w - 42 : Math.min(h - 40, w * .52), l = stacked ? 32 : 30, t = 20, r = l + side, bt = t + side;
    const X = x => l + x * side, Y = v => bt - v * side;          // the curve, moved up by ½, lies in 0 … 1
    // the boxes it meets, filled up to the current column
    const d = 1 / B ** k, shownCols = Math.ceil(state.fill * cols.length);
    ctx.fillStyle = 'rgba(161, 76, 35, .22)'; ctx.strokeStyle = 'rgba(161, 76, 35, .75)'; ctx.lineWidth = state.lit === 'delta' ? 1.4 : .8;
    for (let i = 0; i < shownCols; i++) {
      const [lo, hi] = cols[i];
      for (let j = lo; j <= hi; j++) { const x0 = X(i * d), y0 = Y((j + 1) * d), s = d * side; ctx.fillRect(x0, y0, s, s); if (s >= 5) ctx.strokeRect(x0, y0, s, s); }
    }
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, t, side, side);
    plotRange(ctx, x => .5 + est.scale * partialSum(a, B, N, x), 0, 1, l, r, Y, {colour: K[0], width: state.lit === 'W' ? 2 : 1.1});
    label(ctx, `boxes of side δ = 1/${B ** k}`, l, t - 7, {colour: K[1]});
    label(ctx, '0', l, bt + 15, {align: 'center', size: 11}); label(ctx, '1', r, bt + 15, {align: 'center', size: 11});

    // right: ln count against ln(1/δ)
    const P = stacked ? {l: 52, r: w - 12, t: bt + 34, b: h - 34} : {l: r + 64, r: w - 12, t: t, b: bt}, lx = est.ks.map(q => q * Math.log(B)), ly = est.counts.map(Math.log);
    const x0 = 0, x1 = (K_MAX + .4) * Math.log(B), y0 = 0, y1 = Math.max(2 * x1 * .95, ly[ly.length - 1] + .5);
    const PX = v => P.l + (v - x0) / (x1 - x0) * (P.r - P.l), PY = v => P.b - (v - y0) / (y1 - y0) * (P.b - P.t);
    ctx.strokeStyle = LINE; ctx.strokeRect(P.l, P.t, P.r - P.l, P.b - P.t);
    for (let q = 1; q <= K_MAX; q++) label(ctx, `1/${B ** q}`, PX(q * Math.log(B)), P.b + 15, {align: 'center', size: 11});
    label(ctx, 'box side δ', P.r, P.b + 30, {align: 'right', size: 11});
    for (const c of [10, 100, 1000, 10000]) if (Math.log(c) < y1) { label(ctx, c.toLocaleString('en'), P.l - 6, PY(Math.log(c)) + 4, {align: 'right', size: 11}); ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(P.l, PY(Math.log(c))); ctx.lineTo(P.r, PY(Math.log(c))); ctx.stroke(); }
    label(ctx, 'boxes', P.l + 6, P.t + 14, {colour: MUTED});
    // the fitted line through the dots k ≥ 2 and the line of the formula through the same middle point
    const use = est.ks.map((q, i) => i).filter(i => est.ks[i] >= 2), mx = use.reduce((s, i) => s + lx[i], 0) / use.length, my = use.reduce((s, i) => s + ly[i], 0) / use.length;
    const line = (slope, dash, width) => { ctx.setLineDash(dash); ctx.strokeStyle = K[2]; ctx.lineWidth = width; ctx.beginPath(); ctx.moveTo(PX(lx[0] - .3), PY(my + slope * (lx[0] - .3 - mx))); ctx.lineTo(PX(x1), PY(my + slope * (x1 - mx))); ctx.stroke(); ctx.setLineDash([]); };
    const D = dimension(a, B), lit = state.lit === 'D';
    line(D, [5, 4], lit ? 2.2 : 1.2); line(est.slope, [], lit ? 2.6 : 1.6);
    est.ks.forEach((q, i) => { ctx.fillStyle = q === k ? K[1] : INK; ctx.beginPath(); ctx.arc(PX(lx[i]), PY(ly[i]), q === k ? 5.5 : 3.5, 0, 7); ctx.fill(); });
    label(ctx, `slope ${est.slope.toFixed(2)}`, PX(lx[K_MAX - 1]) - 8, PY(ly[K_MAX - 1]) - 12, {align: 'right', colour: K[2], weight: 600});
    label(ctx, `dashed: slope ${D.toFixed(2)}`, P.r - 6, P.b - 10, {align: 'right', colour: K[2]});
  });

  const outs = readout(el, [['n', 'Boxes at this <i class="k2">δ</i>'], ['est', 'Slope of the dots'], ['D', '<i class="k3">D</i> = 2 + ln <i class="k2">a</i> / ln <i class="k2">b</i>']]);
  const report = () => {
    outs.n.textContent = state.est.counts[state.k - 1].toLocaleString('en');
    outs.est.textContent = state.est.slope.toFixed(2);
    outs.D.textContent = regime(state.a, B) === 'rough' ? dimension(state.a, B).toFixed(3) : `1 (ab ≤ 1)`;
  };
  const fillIn = animate(el, dt => { state.fill = Math.min(1, state.fill + dt * .9); fig.redraw(); return state.fill < 1; });
  const controls = el.querySelector('.fig-controls');
  const as = slider(controls, {label: '<i class="k2">a</i> (<i class="k2">b</i> = 3)', min: .2, max: .95, step: .01, value: state.a, format: v => v.toFixed(2),
    oninput: v => { state.a = v; compute(); state.fill = 1; report(); fig.redraw(); }});
  const ks = slider(controls, {label: 'Box side <i class="k2">δ</i>', min: 1, max: K_MAX, step: 1, value: state.k, format: v => `1/${B ** v}`,
    oninput: v => { state.k = v; compute(); state.fill = 0; report(); fig.redraw(); fillIn.start(); }});
  report();
  el.addEventListener('onscreen', () => { if (!state.opened) { state.opened = true; state.fill = 0; fillIn.start(); } });

  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);     // the caption under the controls
  return {
    set(o) {
      if (o.a !== undefined) { state.a = o.a; as.setValue(o.a); }
      if (o.k !== undefined) { state.k = o.k; ks.setValue(o.k); }
      compute(); state.fill = 1; report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
