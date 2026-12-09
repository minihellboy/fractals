// The construction. Each family of grids has one parameter a and gives one curve: the least function that obeys the
// two rules and has the value φ(a) at a. The set with the first n families has the largest of these curves as its
// spectrum at 0. With more families this envelope comes close to the target φ everywhere. Pictures use d = 2.
import {canvasIn, slider, choice, readout, axes, label, K, INK, LINE, SERIF} from '../../../../article.mjs';
import {EXAMPLES, dyadic, lowerEnvelope, familiesSpectrum} from '../engine.mjs';

const D = 2, TARGETS = ['wave', 'comb', 'line', 'flat'];

export function build(el, {n = 3, target = 'wave'} = {}) {
  const state = {n, target, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  const phi = () => EXAMPLES[state.target].phi(D);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const B = {l: 40, r: w - 14, t: 30, b: h - 34}, A = axes(ctx, B, {x0: 0, x1: 1, y0: 0, y1: 2.14}), f = phi(), compact = w < 480;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.beginPath(); for (const y of [1, 2]) { ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); } ctx.stroke();
    for (const y of [0, 1, 2]) label(ctx, y === 2 ? '2 = d' : String(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    for (const x of [0, .25, .5, .75, 1]) label(ctx, String(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'θ', B.r - 4, B.b - 8, {align: 'right', font: SERIF, size: 15, colour: INK});
    const ts = []; for (let i = 4; i <= 396; i++) ts.push(i / 400);
    const path = g => { ctx.beginPath(); ts.forEach((t, i) => i ? ctx.lineTo(A.X(t), A.Y(g(t))) : ctx.moveTo(A.X(t), A.Y(g(t)))); ctx.stroke(); };
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    // one curve for each family
    ctx.strokeStyle = K[0]; ctx.lineWidth = 1; ctx.globalAlpha = state.n > 12 ? .22 : .4;
    for (let k = 0; k < state.n; k++) { const a = dyadic(k), v = f(a); path(t => lowerEnvelope(D, a, v, t)); }
    ctx.globalAlpha = 1;
    // their envelope, and the target
    ctx.lineWidth = 3; path(t => familiesSpectrum(D, f, state.n, t));
    ctx.strokeStyle = INK; ctx.lineWidth = 1.5; path(f);
    ctx.fillStyle = K[1];
    for (let k = 0; k < state.n; k++) { const a = dyadic(k); ctx.beginPath(); ctx.arc(A.X(a), A.Y(f(a)), state.lit === 'a' ? 5.5 : state.n > 12 ? 2.8 : 4, 0, 7); ctx.fill(); }
    ctx.restore();
    label(ctx, compact ? 'target' : 'the target φ', B.l + 2, 17, {colour: INK, size: 12});
    label(ctx, compact ? 'the set' : 'the set with these families', B.l + (compact ? 52 : 96), 17, {colour: K[0], size: 12, weight: '500'});
    label(ctx, compact ? 'parameters' : 'the parameters', B.r, 17, {align: 'right', colour: K[1], size: 12});
  });

  const outs = readout(el, [['gap', 'Largest distance to the target for 0.05 ≤ <i>θ</i> ≤ 0.95']]);
  const report = () => {
    const f = phi(); let gap = 0;
    for (let i = 5; i <= 95; i++) gap = Math.max(gap, f(i / 100) - familiesSpectrum(D, f, state.n, i / 100));
    outs.gap.textContent = gap.toFixed(2);
  };
  const change = () => { report(); fig.redraw(); };
  const controls = el.querySelector('.fig-controls');
  const ns = slider(controls, {label: 'Families <i>n</i>', min: 1, max: 31, step: 1, value: state.n, play: 6, oninput: x => { state.n = x; change(); }});
  const pick = choice(controls, TARGETS.map(key => [key, EXAMPLES[key].name]), state.target, key => { state.target = key; change(); }, 'Target function');
  report();
  return {
    set(o) {
      if (o.n !== undefined) { state.n = o.n; ns.setValue(o.n); }
      if (o.target !== undefined) { state.target = o.target; pick.select(o.target); }
      change();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
