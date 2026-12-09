// "A loop of one line": the program, with the numbers of the current pass written into it, and the states it
// has visited so far, as dots against the pass number.
import {canvasIn, animate, choice, axes, label, K, INK, MUTED, LINE, FAINT} from '../../article.mjs';
import {orbit} from '../engine-cobweb.mjs';

const N = 40, RATE = 7;                 // passes drawn, passes per second
const f3 = v => v.toFixed(3);

export function build(el, {r = 3.2, x0 = .2} = {}) {
  const state = {r, x0, shown: 0, lit: null};
  let xs = orbit(state.r, state.x0, N);
  el.innerHTML = `<div class="loop-figure">
      <pre class="loop-code" aria-label="The program"></pre>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>
    <figcaption>Left: the program. Right: the value of <i class="k1">x</i> after each pass of the loop. Choose <i class="k2">r</i> to run it, or press Run again.</figcaption>`;
  const code = el.querySelector('.loop-code'), controls = el.querySelector('.fig-controls');

  const writeCode = () => {
    const n = state.shown;
    const R = `<span class="k2${state.lit === 'r' ? ' lit' : ''}">r</span>`, X = `<span class="k1${state.lit === 'x' ? ' lit' : ''}">x</span>`;
    const trace = n > 0
      ? `pass ${n}:\n  <span class="k1">${f3(xs[n])}</span> = <span class="k2">${state.r}</span> × <span class="k1">${f3(xs[n - 1])}</span> × ${f3(1 - xs[n - 1])}`
      : `pass 0:\n  <span class="k1">${f3(xs[0])}</span> (start)`;
    code.innerHTML = `${R} = <span class="k2">${state.r}</span>
${X} = <span class="k1">${state.x0}</span>
<b>repeat</b>:
    ${X} = ${R} * ${X} * (1 - ${X})

<span class="loop-trace">${trace}</span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 12, t: 14, b: h - 30}, {X, Y} = axes(ctx, box, {x0: 0, x1: N, y0: 0, y1: 1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const v of [0, .5, 1]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, String(v), box.l - 6, Y(v) + 4, {align: 'right'}); }
    for (const n of [0, 10, 20, 30, 40]) label(ctx, String(n), X(n), box.b + 14, {align: 'center'});
    label(ctx, 'pass n →', box.r, h - 3, {align: 'right', size: 11});
    label(ctx, 'x', box.l + 6, box.t + 10, {colour: K[0], font: 'STIX, Georgia, serif', size: 15});
    const k = state.shown;
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1.2; ctx.beginPath();
    for (let n = 0; n <= k; n++) n ? ctx.lineTo(X(n), Y(xs[n])) : ctx.moveTo(X(n), Y(xs[n]));
    ctx.stroke();
    for (let n = 0; n <= k; n++) {
      const last = n === k;
      ctx.fillStyle = last ? K[0] : state.lit === 'x' ? K[0] : '#6f8fc9';
      ctx.beginPath(); ctx.arc(X(n), Y(xs[n]), last ? 5 : 2.8, 0, 7); ctx.fill();
    }
    ctx.fillStyle = INK;
  });

  const run = animate(el, dt => {
    state.t = (state.t || 0) + dt * RATE;
    const k = Math.min(N, Math.floor(state.t));
    if (k !== state.shown) { state.shown = k; writeCode(); fig.redraw(); }
    return k < N;
  });
  const restart = () => { xs = orbit(state.r, state.x0, N); state.t = 0; state.shown = 0; writeCode(); fig.redraw(); run.start(); };

  const picks = choice(controls, [[2.8, 'r = 2.8'], [3.2, '3.2'], [3.5, '3.5'], [3.9, '3.9']], state.r, v => { state.r = Number(v); restart(); }, 'Value of r');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  writeCode();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) { if (o.r !== undefined) { state.r = o.r; picks.select(o.r); } restart(); },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
