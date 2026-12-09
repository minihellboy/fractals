// "Shrink a concert hall": which laws keep their form under a change of unit? On logarithmic axes: a law F (black),
// the same law read in a unit k times smaller, F(k x) (faint ochre), and that curve divided by g(k) = F(k)/F(1)
// (dashed ochre). The law keeps its form for this k when the dashed curve lies on the black one.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, RED, SERIF} from '../../article.mjs';
import {LAWS, unitMismatch} from '../engine-hall.mjs';

const lg = Math.log10;
// the slider sticks to the simple factors, so that k = 3 can be reached exactly
const snap = k => [1 / 4, 1 / 3, 1 / 2, 1, 2, 3, 4].find(n => Math.abs(Math.log(k / n)) < .01) ?? k;
// the name of each law as [text, raised exponent, text after it]
const NAMES = {power: ['F(x) = x', '1.5', ''], exponential: ['F(x) = e', '−x', ''], wiggle: ['F(x) = x · (2 + cos(2π log₃ x))', '', '']};
function formula(ctx, [a, up, b], x, y) {
  label(ctx, a, x, y, {font: SERIF, size: 15, colour: INK}); x += ctx.measureText(a).width + 1;
  if (up) { label(ctx, up, x, y - 7, {font: SERIF, size: 11, colour: INK}); x += ctx.measureText(up).width + 2; }
  if (b) label(ctx, b, x, y, {font: SERIF, size: 15, colour: INK});
}

export function build(el, {law = 'power', k = 2} = {}) {
  const state = {law, k, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const F = LAWS[state.law], k = state.k, g = F(k) / F(1);
    const xs = Array.from({length: 241}, (_, i) => -1 + 2 * i / 240);
    const ys = xs.flatMap(x => [lg(F(10 ** x)), lg(F(k * 10 ** x)), lg(F(k * 10 ** x) / g)]).filter(Number.isFinite);
    let y0 = Math.min(...ys), y1 = Math.max(...ys); const pad = (y1 - y0) * .08 + .05; y0 -= pad; y1 += pad;
    const box = {l: 46, r: w - 10, t: 10, b: h - 30}, {X, Y} = axes(ctx, box, {x0: -1, x1: 1, y0, y1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const [e, s] of [[-1, '0.1'], [0, '1'], [1, '10']]) { ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(X(e), box.t); ctx.lineTo(X(e), box.b); ctx.stroke(); label(ctx, s, X(e), box.b + 15, {align: e === 1 ? 'right' : e === -1 ? 'left' : 'center'}); }
    label(ctx, 'x →  (logarithmic)', box.r, box.b + 27, {align: 'right', size: 11});
    label(ctx, 'log F', box.l - 6, box.t + 12, {align: 'right', size: 11});
    const line = (fn, colour, width, dash = [], alpha = 1) => {
      ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
      ctx.globalAlpha = alpha; ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath();
      xs.forEach((x, i) => { const y = lg(fn(10 ** x)); i ? ctx.lineTo(X(x), Y(y)) : ctx.moveTo(X(x), Y(y)); });
      ctx.stroke(); ctx.restore();
    };
    // the gap between the law and its rescaled copy
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.fillStyle = RED; ctx.globalAlpha = .16; ctx.beginPath();
    xs.forEach((x, i) => { const y = lg(F(10 ** x)); i ? ctx.lineTo(X(x), Y(y)) : ctx.moveTo(X(x), Y(y)); });
    [...xs].reverse().forEach(x => ctx.lineTo(X(x), Y(lg(F(k * 10 ** x) / g))));
    ctx.fill(); ctx.restore();
    line(x => F(k * x), K[1], state.lit === 'k' ? 2.6 : 1.4, [], state.lit === 'k' ? .65 : .35);
    line(F, INK, state.lit === 'a' ? 3.4 : 2.4);
    line(x => F(k * x) / g, K[1], state.lit === 'k' ? 3 : 2.2, [7, 5]);
    formula(ctx, NAMES[state.law], box.l + 8, box.b - 10);
    if (state.law === 'power') label(ctx, 'slope a = 1.5', X(.35), Y(lg(F(10 ** .35))) + 18, {colour: K[2], weight: state.lit === 'a' ? 600 : ''});
    const fxY = Y(lg(F(k * .112))) - 8, nearFormula = fxY > box.b - 36;
    label(ctx, `F(k x), k = ${k.toFixed(2)}`, nearFormula ? box.r - 8 : X(-.95), nearFormula ? Math.max(box.t + 16, Y(lg(F(k * 7))) - 10) : fxY, {align: nearFormula ? 'right' : 'left', colour: K[1], size: 11.5, weight: state.lit === 'k' ? '600' : ''});
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? .8 : .62, draw);
  fig.canvas.setAttribute('role', 'img');
  fig.canvas.setAttribute('aria-label', 'A law on logarithmic axes, and the same law after a change of unit, divided by a constant.');

  const controls = el.querySelector('.fig-controls');
  let outs;
  const report = () => {
    const F = LAWS[state.law], gap = unitMismatch(F, state.k);
    outs.g.textContent = (F(state.k) / F(1)).toFixed(3);
    outs.gap.textContent = gap < 5e-4 ? '0.000 decades: same form' : `${gap.toFixed(3)} decades`;
  };
  const redo = () => { report(); fig.redraw(); };
  // the slider moves log₄ k from −1 to 1, so k runs from 1/4 to 4
  const ks = slider(controls, {label: 'New unit: <i>x</i> → <i class="k2">k</i> <i>x</i>, <i class="k2">k</i> =', min: -1, max: 1, step: .005, value: Math.log(state.k) / Math.log(4), play: 6,
    format: v => snap(4 ** v).toFixed(2), oninput: v => { state.k = snap(4 ** v); redo(); }});
  const picks = choice(controls, [['power', 'power law'], ['exponential', 'exponential'], ['wiggle', 'power law × wave']], state.law, v => { state.law = v; redo(); }, 'The law');
  outs = readout(el, [['g', '<i>g</i>(<i class="k2">k</i>) = <i>F</i>(<i class="k2">k</i>)/<i>F</i>(1) ='], ['gap', 'Largest gap']]);
  report();
  el.insertAdjacentHTML('beforeend', `<figcaption>Black: the law <i>F</i>. Faint <span class="k2">ochre</span>: the law in the new unit, <i>F</i>(<i class="k2">k</i><i>x</i>). Dashed <span class="k2">ochre</span>: <i>F</i>(<i class="k2">k</i><i>x</i>)/<i>g</i>(<i class="k2">k</i>). <span class="hall-bad">Red</span>: the gap that remains.</figcaption>`);

  return {
    set(o) {
      if (o.law !== undefined) { state.law = o.law; picks.select(o.law); }
      if (o.k !== undefined) { state.k = o.k; ks.setValue(Math.log(o.k) / Math.log(4)); }
      redo();
    },
    highlight(key) { state.lit = key; fig.redraw(); },
  };
}
