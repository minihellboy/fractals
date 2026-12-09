// The best error at a point. Over the parameter θ: the exponent of the count G(θ) = (1 − θ) φ(θ) of the chosen set
// (it cannot go up), and the line 2αθ (it goes up). They cross once. The height of the crossing is the exponent Λ of
// the best error, and the place of the crossing is the best window.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../../../article.mjs';
import {SETS, crossing, classicalRate} from '../engine.mjs';

const NAMES = [['lines1', 'Comb, heights 1/<i>n</i>'], ['lines2', 'Heights 1/<i>n</i>²'], ['segment', 'One segment'], ['plane', 'Full plane']];

export function build(el, {set = 'lines2', alpha = 1.5} = {}) {
  const state = {set, alpha, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const compact = w < 480, B = {l: 40, r: w - 12, t: 14, b: h - 36}, A = axes(ctx, B, {x0: 0, x1: 1, y0: 0, y1: 2.1});
    const G = SETS[state.set].G, c = crossing(state.alpha, G);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (const y of [0, .5, 1, 1.5, 2]) {
      label(ctx, String(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
      if (y > 0) { ctx.beginPath(); ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); ctx.stroke(); }
    }
    for (const x of [0, .25, .5, .75, 1]) label(ctx, String(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'θ', B.r - 8, B.b + 30, {align: 'right', colour: INK, font: SERIF, size: 15});
    label(ctx, compact ? 'large window' : '← large window', B.l, B.b + 30, {size: 11});
    if (!compact) label(ctx, 'small window →', B.r - 26, B.b + 30, {align: 'right', size: 11});
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    // for comparison: the full plane and one segment
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    for (const key of ['plane', 'segment']) if (key !== state.set) { ctx.beginPath(); ctx.moveTo(A.X(0), A.Y(SETS[key].G(0))); ctx.lineTo(A.X(1), A.Y(0)); ctx.stroke(); }
    ctx.setLineDash([]);
    // the exponent of the count of the chosen set
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'G' ? 4 : 2.6; ctx.beginPath();
    for (let i = 0; i <= 200; i++) { const t = i / 200; i ? ctx.lineTo(A.X(t), A.Y(G(t))) : ctx.moveTo(A.X(t), A.Y(G(t))); }
    ctx.stroke();
    // the line 2αθ
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'line' ? 4 : 2.6; ctx.beginPath(); ctx.moveTo(A.X(0), A.Y(0)); ctx.lineTo(A.X(1), A.Y(2 * state.alpha)); ctx.stroke();
    // the crossing
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'rate' ? 2.4 : 1.3; ctx.setLineDash([3, 3]);
    ctx.beginPath(); ctx.moveTo(B.l, A.Y(c.rate)); ctx.lineTo(A.X(c.theta), A.Y(c.rate)); ctx.lineTo(A.X(c.theta), B.b); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(A.X(c.theta), A.Y(c.rate), state.lit === 'rate' ? 7.5 : 5.5, 0, 7); ctx.fill();
    ctx.restore();
    if (!compact) {
      label(ctx, 'the full plane', A.X(.05) + 4, A.Y(SETS.plane.G(.05)) - 7, {size: 11});
      if (state.set !== 'segment') label(ctx, 'one segment', A.X(.72), A.Y(SETS.segment.G(.72)) + 17, {align: 'right', size: 11});
    }
    const lx = Math.min(.93, Math.max(.3, 1.72 / (2 * state.alpha)));
    label(ctx, '2αθ', A.X(lx) - 8, A.Y(Math.min(1.95, 2 * state.alpha * lx)) - 6, {align: 'right', colour: K[0], font: SERIF, size: 15});
    label(ctx, 'G(θ)', A.X(.9), A.Y(G(.9)) - 9, {align: 'center', colour: K[1], font: SERIF, size: 15});
    label(ctx, 'Λ', B.l + 6, A.Y(c.rate) - 6, {colour: K[2], font: SERIF, size: 15});
  });

  const outs = readout(el, [['rate', 'Best error: <i>r</i> to the power <i class="k3">Λ</i> ='], ['theta', 'Best window: <i>θ</i> ='],
    ['dim', 'Dimension that counts, φ<sub><i>x</i></sub>(<i>θ</i>) ='], ['plane', 'Λ in the full plane']]);
  const report = () => {
    const c = crossing(state.alpha, SETS[state.set].G);
    outs.rate.textContent = c.rate.toFixed(3); outs.theta.textContent = c.theta.toFixed(3); outs.dim.textContent = c.dim.toFixed(2);
    outs.plane.textContent = classicalRate(2, state.alpha).toFixed(3);
  };
  const controls = el.querySelector('.fig-controls');
  const sets = choice(controls, NAMES, state.set, v => { state.set = v; report(); fig.redraw(); }, 'The set');
  const as = slider(controls, {label: 'Smoothness <i>α</i>', min: .1, max: 3, step: .05, value: state.alpha, format: v => v.toFixed(2), play: 8,
    oninput: v => { state.alpha = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) {
      if (o.set !== undefined) { state.set = o.set; sets.select(o.set); }
      if (o.alpha !== undefined) { state.alpha = o.alpha; as.setValue(o.alpha); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
