// "Chaos on a computer", first figure: the rounded logistic map x ← round(2^b · 4x(1 − x)) / 2^b on a toy computer
// with b bits after the binary point. Top: the state after each pass; the tail in blue, the first time round the
// loop in purple, the repeats in grey. Bottom: the same run drawn to scale as the letter ρ, with a marker that walks
// along it. Controls: the bits b and the start x0. Readings: the number of states, the tail t and the loop p.
import {canvasIn, animate, slider, readout, label, K, INK, MUTED, LINE, PAPER, SERIF} from '../../article.mjs';
import {logisticStep, startState, findCycle, cycleEntry, orbit} from '../engine-finite.mjs';

const GREY = '#b9b7ae', fmt = n => n.toLocaleString('en-US');

export function build(el, {bits = 8, x0 = .3} = {}) {
  const state = {bits, x0, t: 0, lit: null};
  let run = null;
  const compute = () => {
    const f = logisticStep(state.bits), k0 = startState('logistic', state.x0, state.bits), {tail, period} = findCycle(f, k0);
    const shown = Math.max(24, Math.min(1500, tail + 2 * period));
    run = {f, k0, tail, period, shown, ks: orbit(f, k0, shown), N: 2 ** state.bits, end: cycleEntry(f, k0, tail)};
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .9 : .64, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {tail, period, shown, ks, N} = run, now = Math.min(shown - 1, Math.floor(state.t));
    // top: the state after each pass
    const A = {l: 34, r: w - 12, t: 26, b: h * .54}, px = n => A.l + 4 + n / (shown - 1) * (A.r - A.l - 8), py = k => A.b - 4 - k / N * (A.b - A.t - 8);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(A.l, A.t, A.r - A.l, A.b - A.t);
    label(ctx, '1', A.l - 6, A.t + 9, {align: 'right'}); label(ctx, '0', A.l - 6, A.b, {align: 'right'});
    label(ctx, 'x', A.l + 6, A.t + 15, {colour: K[0], font: SERIF, size: 15});
    label(ctx, 'pass n →', A.r, A.b + 16, {align: 'right'});
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED;
    for (const n of [tail, tail + period]) if (n > 0 && n < shown) { ctx.beginPath(); ctx.moveTo(px(n), A.t); ctx.lineTo(px(n), A.b); ctx.stroke(); }
    ctx.setLineDash([]);
    if (tail + period < shown) label(ctx, `pass ${fmt(tail + period)}: the first repeat`, Math.min(A.r - 4, px(tail + period) + 6), A.t - 8, {align: px(tail + period) > A.r - 160 ? 'right' : 'left', colour: INK});
    const big = shown <= 120 ? 3.2 : shown <= 400 ? 2.2 : 1.4;
    for (let n = 0; n <= now; n++) {
      const inTail = n < tail, inLoop = !inTail && n < tail + period;
      ctx.fillStyle = inTail ? K[0] : inLoop ? K[3] : GREY;
      let s = big; if ((state.lit === 't' && inTail) || (state.lit === 'p' && inLoop) || state.lit === 'x') s *= 1.5;
      ctx.beginPath(); ctx.arc(px(n), py(ks[n]), s, 0, 7); ctx.fill();
    }

    // bottom: the letter ρ to scale; one unit of length per pass
    const top = A.b + 34, bottom = h - 24, width = w - 80, height = bottom - top;
    const u = Math.min(36, width / (tail + period / Math.PI + .01), height / (period / Math.PI + .01)), R = Math.max(8, u * period / (2 * Math.PI));
    const total = u * tail + 2 * R, left = w / 2 - total / 2, cy = (top + bottom) / 2, ex = left + u * tail, cx = ex + R;
    const at = n => n < tail ? [left + u * n, cy] : (a => [cx + R * Math.cos(a), cy + R * Math.sin(a)])(Math.PI + 2 * Math.PI * ((n - tail) % period) / Math.max(1, period));
    ctx.lineWidth = state.lit === 'p' ? 4 : 2.6; ctx.strokeStyle = K[3]; ctx.beginPath(); ctx.arc(cx, cy, R, 0, 7); ctx.stroke();
    if (tail) { ctx.lineWidth = state.lit === 't' ? 4 : 2.6; ctx.strokeStyle = K[0]; ctx.beginPath(); ctx.moveTo(left, cy); ctx.lineTo(ex, cy); ctx.stroke(); }
    if (u >= 5 && tail + period <= 300) {
      for (let n = 0; n < tail; n++) { ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(left + u * n, cy, 3, 0, 7); ctx.fill(); }
      if (period > 1) for (let j = 0; j < period; j++) { const [x, y] = at(tail + j); ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(x, y, 3, 0, 7); ctx.fill(); }
    }
    ctx.lineWidth = 2; ctx.strokeStyle = INK; ctx.fillStyle = PAPER; ctx.beginPath(); ctx.arc(left, cy, 6, 0, 7); ctx.fill(); ctx.stroke();
    // the marker: where the run is now
    const [mx, my] = at(now); ctx.fillStyle = now < tail ? K[0] : K[3]; ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(mx, my, 6.5, 0, 7); ctx.fill(); ctx.stroke();
    const tl = tail ? `tail t = ${fmt(tail)}` : 'no tail', pl = period === 1 ? `loop p = 1: the state ${run.end === 0 ? '0' : run.end === N ? '1' : `${fmt(run.end)}/2^${state.bits}`}` : `loop p = ${fmt(period)}`;
    label(ctx, tl, Math.max(36, Math.min(w - 36, left + u * tail / 2)), Math.min(h - 6, cy + Math.max(22, R + 20)), {align: 'center', colour: K[0]});
    ctx.font = `12px Geist, system-ui, sans-serif`;
    const halfPl = ctx.measureText(pl).width / 2 + 8;
    const plY = Math.max(top - 6, cy - R - 10);
    label(ctx, pl, Math.max(halfPl, Math.min(w - halfPl, cx)), plY, {align: 'center', colour: K[3]});
    const startClash = Math.abs(left - cx) < halfPl + 24 && Math.abs((cy - 12) - plY) < 16;
    label(ctx, 'start', startClash ? left - 12 : left, startClash ? cy + 4 : cy - 12, {align: startClash ? 'right' : 'center'});
  });

  const outs = readout(el, [['N', 'States 2<sup><i class="k2">b</i></sup> + 1'], ['t', 'Tail <i class="k1">t</i>'], ['p', 'Loop <i class="k4">p</i>']]);
  const report = () => { outs.N.textContent = fmt(run.N + 1); outs.t.textContent = fmt(run.tail); outs.p.textContent = fmt(run.period); };
  const anim = animate(el, dt => { state.t += dt * Math.max(10, run.shown / 3.5); fig.redraw(); return state.t < run.shown - 1; });
  const restart = () => { compute(); report(); state.t = 0; fig.redraw(); anim.start(); };
  const controls = el.querySelector('.fig-controls');
  const bs = slider(controls, {label: 'Bits <i class="k2">b</i>', min: 4, max: 16, step: 1, value: state.bits, format: v => `b = ${v}`, play: 6, oninput: v => { state.bits = v; restart(); }});
  const xs = slider(controls, {label: 'Start <i class="k1">x</i>₀', min: .01, max: .99, step: .01, value: state.x0, format: v => v.toFixed(2), oninput: v => { state.x0 = v; restart(); }});
  report();
  el.addEventListener('onscreen', () => { if (!state.t) anim.start(); });
  return {
    set(o) { if (o.bits !== undefined) { state.bits = o.bits; bs.setValue(o.bits); } if (o.x0 !== undefined) { state.x0 = o.x0; xs.setValue(o.x0); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
