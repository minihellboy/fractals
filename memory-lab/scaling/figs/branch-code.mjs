// "One rule at every fork": the recursion that draws a tree, and the tree it draws, call by call. Left: the five
// lines of the program, with the arguments of the current call. Right: the branches drawn so far; the branch of the
// current call is purple. The calls come in depth-first order: the whole left subtree before the right one.
import {canvasIn, animate, slider, choice, readout, K} from '../../article.mjs';
import {tree, bounds, diameterRatios, generation} from '../engine-branch.mjs';
import {drawTree, DIM, TRUNK} from './branch.mjs';

const RATE = 70;                 // calls per second
const f3 = v => v.toFixed(3);

export function build(el, {delta = 3, p = .5, n = 7} = {}) {
  const state = {delta, p, n, t: 0, shown: 0, lit: null};
  let branches = [], box = null;
  const make = () => { branches = tree({delta: state.delta, dim: DIM, p: state.p, generations: state.n, trunk: TRUNK}); box = bounds(branches); };
  make();

  el.insertAdjacentHTML('afterbegin', `<div class="branch-fig">
      <div class="branch-code-fig">
        <pre class="branch-code" aria-label="The program"></pre>
        <div class="fig-canvas"></div>
      </div>
      <div class="fig-controls"></div>
    </div>`);
  const wrap = el.querySelector('.branch-fig'), code = el.querySelector('.branch-code'), controls = el.querySelector('.fig-controls');

  const writeCode = () => {
    const lit = k => state.lit === k ? ' lit' : '';
    const D = `<span class="k2${lit('delta')}">Δ</span>`, d = `<span class="k1${lit('d')}">d</span>`, P = `<span class="k2${lit('p')}">p</span>`;
    const k = Math.max(1, Math.min(branches.length, state.shown)), b = branches[k - 1];
    code.innerHTML = `<b>fork</b>(${d}, l, n):
  draw a branch: width ${d}, length l
  <b>if</b> n = 0: <b>return</b>
  turn left;  <b>fork</b>(${P}<sup>1/${D}</sup>·${d}, √${P}·l, n−1)
  turn right; <b>fork</b>((1−${P})<sup>1/${D}</sup>·${d}, √(1−${P})·l, n−1)

<span class="branch-trace">${D} = <span class="k2">${state.delta}</span>, ${P} = <span class="k2">${state.p.toFixed(2)}</span>
call ${k} of ${branches.length}: <b>fork</b>(<span class="k1">${f3(b.d / TRUNK)}</span>, ${f3(b.l)}, ${state.n - b.gen})</span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .84, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const running = state.shown < branches.length;
    drawTree(ctx, w, h, branches, {upto: state.shown, current: running ? state.shown - 1 : -1, lit: state.lit === 'd', box});
  });

  const outs = readout(wrap, [['ratios', '<i class="k1">d</i>₁/<i class="k1">d</i>₀, <i class="k1">d</i>₂/<i class="k1">d</i>₀'], ['check', '<i class="k1">d</i>₁<sup><i class="k2">Δ</i></sup> + <i class="k1">d</i>₂<sup><i class="k2">Δ</i></sup>'], ['tips', 'all tips together, cross-section']]);
  const report = () => {
    const [a, b] = diameterRatios(state.delta, state.p);
    outs.ratios.textContent = `${f3(a)}, ${f3(b)}`;
    outs.check.textContent = `${f3(a ** state.delta)} + ${f3(b ** state.delta)} = ${f3(a ** state.delta + b ** state.delta)}`;
    outs.tips.textContent = `× ${generation(state.delta, DIM, state.p, state.n).area.toFixed(2)} the trunk`;
  };
  const show = () => { writeCode(); fig.redraw(); report(); };

  const run = animate(el, dt => {
    state.t += dt * RATE;
    const k = Math.min(branches.length, Math.max(1, Math.floor(state.t)));
    if (k !== state.shown) { state.shown = k; writeCode(); fig.redraw(); }
    return k < branches.length;
  });
  const restart = () => { state.t = 0; state.shown = 1; show(); run.start(); };

  const picks = choice(controls, [[1.5, 'Δ = 1.5'], [2, '2'], [3, '3']], state.delta, v => { state.delta = Number(v); make(); show(); }, 'Branching exponent Δ');
  const ps = slider(controls, {label: 'share to the left, <i class="k2">p</i>', min: .2, max: .8, step: .01, value: state.p, format: v => v.toFixed(2),
    oninput: v => { state.p = v; make(); show(); }});
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  state.shown = 1; show();
  const cap = el.querySelector(':scope > figcaption'); if (cap) el.append(cap);

  return {
    set(o) {
      if (o.delta !== undefined) { state.delta = o.delta; picks.select(o.delta); }
      if (o.p !== undefined) { state.p = o.p; ps.setValue(o.p); }
      make(); show();
      if (o.run) restart();
    },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
