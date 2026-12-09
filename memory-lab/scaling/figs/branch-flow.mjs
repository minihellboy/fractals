// What Δ does generation by generation, for an equal split. Bars: the total cross-section of all branches of
// generation n, as a multiple of the trunk: σⁿ with σ = 2^(1 − 2/Δ). Dots: the mean speed of the flow there, σ⁻ⁿ,
// because the total flow is the same in every generation. Logarithmic scale; the dashed line is 1.
import {canvasIn, animate, slider, readout, label, K, INK, LINE, SERIF} from '../../article.mjs';
import {generation, areaFactor} from '../engine-branch.mjs';

const N = 10, LO = Math.log2(1 / 40), HI = Math.log2(40);

export function build(el, {delta = 3, p = .5} = {}) {
  const state = {delta, shown: delta, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .56, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 12, t: 14, b: h - 32};
    const X = n => box.l + (n + .5) / (N + 1) * (box.r - box.l), Y = v => box.b - (Math.log2(v) - LO) / (HI - LO) * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const [v, t] of [[1 / 32, '1/32'], [1 / 4, '1/4'], [1, '1'], [4, '4'], [32, '32']]) {
      ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke();
      label(ctx, t, box.l - 6, Y(v) + 4, {align: 'right'});
    }
    ctx.strokeStyle = INK; ctx.setLineDash([5, 4]); ctx.beginPath(); ctx.moveTo(box.l, Y(1)); ctx.lineTo(box.r, Y(1)); ctx.stroke(); ctx.setLineDash([]);
    for (let n = 0; n <= N; n += 2) label(ctx, String(n), X(n), box.b + 15, {align: 'center'});
    label(ctx, 'generation n →', box.r, h - 4, {align: 'right'});

    const bw = (box.r - box.l) / (N + 1) * .5;
    ctx.fillStyle = K[0]; ctx.globalAlpha = state.lit === 'area' ? 1 : .8;
    for (let n = 0; n <= N; n++) {
      const a = generation(state.shown, 2, p, n).area, top = Y(a), base = Y(1);
      ctx.fillRect(X(n) - bw / 2, Math.min(top, base), bw, Math.max(1.5, Math.abs(base - top)));
    }
    ctx.globalAlpha = 1;
    ctx.strokeStyle = K[2]; ctx.fillStyle = K[2]; ctx.lineWidth = state.lit === 'u' ? 3.2 : 2; ctx.beginPath();
    for (let n = 0; n <= N; n++) { const y = Y(generation(state.shown, 2, p, n).speed); n ? ctx.lineTo(X(n), y) : ctx.moveTo(X(n), y); }
    ctx.stroke();
    for (let n = 0; n <= N; n++) { ctx.beginPath(); ctx.arc(X(n), Y(generation(state.shown, 2, p, n).speed), state.lit === 'u' ? 5 : 4, 0, 7); ctx.fill(); }
    label(ctx, 'bars: total cross-section', box.l + 8, box.t + 16, {colour: K[0], weight: 500});
    label(ctx, 'dots: mean speed of the flow', box.l + 8, box.t + 33, {colour: K[2], weight: 500});
    label(ctx, `Δ = ${state.shown.toFixed(2)}`, box.r - 8, box.t + 18, {align: 'right', colour: K[1], font: SERIF, size: state.lit === 'delta' ? 18 : 15, weight: state.lit === 'delta' ? 600 : ''});
  });

  const outs = readout(el, [['sigma', 'factor per fork, σ'], ['area', 'cross-section in generation 10'], ['speed', 'speed in generation 10']]);
  const report = () => {
    const g = generation(state.delta, 2, p, N);
    outs.sigma.textContent = areaFactor(state.delta, p).toFixed(3);
    const x = v => `× ${v < .1 ? v.toFixed(3) : v.toFixed(2)}`;
    outs.area.textContent = x(g.area); outs.speed.textContent = x(g.speed);
  };
  const ds = slider(el.querySelector('.fig-controls'), {label: 'branching exponent <i class="k2">Δ</i>', min: 1.5, max: 4, step: .01, value: state.delta, format: v => v.toFixed(2), play: 8,
    oninput: v => { state.delta = state.shown = v; report(); fig.redraw(); }});
  const glide = animate(el, dt => {
    const gap = state.delta - state.shown;
    state.shown = Math.abs(gap) < 1e-3 || dt > 1 ? state.delta : state.shown + gap * Math.min(1, dt * 5);
    fig.redraw();
    return state.shown !== state.delta;
  });
  report();
  const cap = el.querySelector(':scope > figcaption'); if (cap) el.append(cap);
  return {
    set(o) { if (o.delta !== undefined) { state.delta = o.delta; ds.setValue(o.delta); report(); glide.start(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
