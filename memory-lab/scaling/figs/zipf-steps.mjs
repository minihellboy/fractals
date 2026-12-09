// "Why a staircase, and why a line": the exact probabilities of the monkey's words, without randomness. Words of n
// letters share one step at height p(n); the step ends at the rank R(n) = M + … + M^n (purple). From one corner to the
// next the rank grows about M times (run) and the probability falls by the factor (1 − q)/M (fall), both in ochre.
// The green curve C (r + B)^(−a) through the corners has a slope close to −a = −fall/run.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED} from '../../article.mjs';
import {Q_MIN, Q_MAX, envelope, wordProbability, lastRank} from '../engine-zipf.mjs';
import {logAxes, minus, arrow, symbol} from './zipf-plot.mjs';

const LENGTHS = 4;

export function build(el, {M = 3, q = .2} = {}) {
  const caption = el.querySelector('figcaption');
  const state = {M, q, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {M, q} = state, e = envelope(M, q), lit = state.lit, p = n => wordProbability(M, q, n), R = n => lastRank(M, n);
    const x1 = Math.log10(R(LENGTHS)) + .35, y1 = Math.log10(p(1)) + .45, y0 = Math.log10(p(LENGTHS)) - .5;
    const box = {l: 58, r: w - 14, t: 10, b: h - 38};
    const {X, Y} = logAxes(ctx, box, {x0: 0, x1, y0, y1, yName: 'probability of one word', litX: lit === 'r'});
    // the green curve through the corners (clipped inside the plot frame)
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'a' ? 3.4 : 2; ctx.beginPath();
    for (let i = 0; i <= 160; i++) { const r = 10 ** (x1 * i / 160); i ? ctx.lineTo(X(r), Y(e.at(r))) : ctx.moveTo(X(r), Y(e.at(r))); }
    ctx.stroke();
    // the steps: words of n letters have the ranks R(n − 1) + 1 … R(n)
    ctx.strokeStyle = INK; ctx.lineWidth = lit === 'p' ? 4 : 2.6; ctx.lineCap = 'round';
    for (let n = 1; n <= LENGTHS; n++) {
      ctx.beginPath(); ctx.moveTo(X(R(n - 1) + 1), Y(p(n))); ctx.lineTo(X(R(n)), Y(p(n))); ctx.stroke();
      label(ctx, `n = ${n}`, (X(R(n - 1) + 1) + X(R(n))) / 2, Y(p(n)) - 8, {align: 'center', size: 12, colour: INK});
    }
    ctx.restore();
    // run and fall between the corners of n = 2 and n = 3
    const a = 2, ax0 = X(R(a)), ax1 = X(R(a + 1)), ay0 = Y(p(a)), ay1 = Y(p(a + 1));
    ctx.setLineDash([3, 3]); ctx.strokeStyle = K[1]; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(ax0, ay0); ctx.lineTo(ax1, ay0); ctx.lineTo(ax1, ay1); ctx.stroke(); ctx.setLineDash([]);
    arrow(ctx, ax0, ay0 - 10, ax1, ay0 - 10, K[1], lit === 'M' ? 3 : 1.6);
    label(ctx, `rank × ${(R(a + 1) / R(a)).toFixed(2)} ≈ M`, (ax0 + ax1) / 2, ay0 - 18, {align: 'center', colour: K[1], weight: lit === 'M' ? 600 : ''});
    arrow(ctx, ax1 + 12, ay0, ax1 + 12, ay1, K[1], lit === 'q' ? 3 : 1.6);
    const fallText = `× (1 − q)/M = ${((1 - q) / M).toPrecision(2)}`;
    const flipFall = ax1 + 20 + fallText.length * 6.8 > box.r - 4;
    label(ctx, fallText, flipFall ? ax1 - 6 : ax1 + 20, (ay0 + ay1) / 2 + 4, {align: flipFall ? 'right' : 'left', colour: K[1], weight: lit === 'q' ? 600 : ''});
    // the corners
    ctx.fillStyle = K[3];
    for (let n = 1; n <= LENGTHS; n++) { ctx.beginPath(); ctx.arc(X(R(n)), Y(p(n)), lit === 'R' ? 6 : 4.5, 0, 7); ctx.fill(); }
    symbol(ctx, `slope ≈ −a = ${minus((-e.a).toFixed(3))}`, box.r - 10, box.t + 18, K[2], {align: 'right', size: 14});
  });

  const outs = readout(el, [['run', 'Run ln <i class="k2">M</i>'], ['fall', 'Fall ln <i class="k2">M</i> − ln(1 − <i class="k2">q</i>)'], ['a', '<i class="k3">a</i> = fall / run']]);
  const report = () => {
    const run = Math.log(state.M), fall = Math.log(state.M) - Math.log(1 - state.q);
    outs.run.textContent = run.toFixed(3); outs.fall.textContent = fall.toFixed(3); outs.a.textContent = (fall / run).toFixed(3);
    fig.redraw();
  };
  const controls = el.querySelector('.fig-controls');
  const qs = slider(controls, {label: 'Space, <i class="k2">q</i>', min: Q_MIN, max: Q_MAX, step: .01, value: state.q, format: v => v.toFixed(2), play: 8, oninput: v => { state.q = v; report(); }});
  const picks = choice(controls, [[2, '<i>M</i> = 2'], [3, '3'], [5, '5']], state.M, v => { state.M = Number(v); report(); }, 'Number of letters M');
  report();
  if (caption) el.append(caption);
  return {
    set(o) { if (o.M !== undefined) { state.M = o.M; picks.select(o.M); } if (o.q !== undefined) { state.q = o.q; qs.setValue(o.q); } report(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
