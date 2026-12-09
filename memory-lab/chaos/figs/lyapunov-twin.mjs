// "One tiny bug": the same program run twice, from 0.3 and from 0.3 + 10⁻¹⁰. Left: the program, with the two
// states of the current pass; the digits after the first one that differs are coloured. Right: both runs against
// the pass number, and a mark at the pass where they first differ by more than 0.1.
import {canvasIn, animate, choice, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {pair, firstAbove} from '../engine-lyapunov.mjs';

const N = 80, RATE = 10, X0 = .3, GAP = 1e-10;

// a and b with 12 decimals; the digits from the first one that differs are wrapped in a coloured span
function digits(a, b) {
  const s = a.toFixed(12), t = b.toFixed(12); let k = 0;
  while (k < s.length && s[k] === t[k]) k++;
  const mark = (u, c) => k < u.length ? `${u.slice(0, k)}<span class="${c}">${u.slice(k)}</span>` : u;
  return {a: mark(s, 'k1'), b: mark(t, 'k2'), same: Math.max(0, k - 2)};
}

export function build(el, {r = 3.7} = {}) {
  const state = {r, shown: 0, t: 0, lit: null};
  let run = pair(state.r, X0, GAP, N), split = firstAbove(run.d, .1);
  el.insertAdjacentHTML('afterbegin', `<div class="lyapunov-split">
      <pre class="lyapunov-code" aria-label="The program, run twice"></pre>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>`);
  const code = el.querySelector('.lyapunov-code'), controls = el.querySelector('.fig-controls');

  const writeCode = () => {
    const n = state.shown, d = digits(run.a[n], run.b[n]);
    const R = `<span class="k2">r</span>`, A = `<span class="k1${state.lit === 'x' ? ' lit' : ''}">a</span>`, B = `<span class="k2${state.lit === 'e' ? ' lit' : ''}">b</span>`;
    code.innerHTML = `${R} = <span class="k2">${state.r}</span>
${A} = 0.3
${B} = 0.3 + 1e-10  <span class="loop-trace"># the bug</span>
<b>repeat</b>:
    ${A} = ${R} * ${A} * (1 - ${A})
    ${B} = ${R} * ${B} * (1 - ${B})

<span class="loop-trace">pass ${n}:</span>
  ${A} = ${d.a}
  ${B} = ${d.b}
<span class="loop-trace">  ${d.same >= 12 ? 'all 12 decimals agree' : d.same === 0 ? 'no decimal agrees' : d.same === 1 ? '1 decimal agrees' : `${d.same} decimals agree`}</span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .7, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 10, t: 14, b: h - 28}, {X, Y} = axes(ctx, box, {x0: 0, x1: N, y0: 0, y1: 1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const v of [0, .5, 1]) label(ctx, String(v), box.l - 6, Y(v) + 4, {align: 'right'});
    for (let n = 0; n < N; n += 20) label(ctx, String(n), X(n), box.b + 16, {align: 'center'});
    label(ctx, 'pass n →', box.r, h - 4, {align: 'right'});
    const k = state.shown;
    // where the runs part
    if (split >= 0 && split <= k) {
      ctx.strokeStyle = K[1]; ctx.setLineDash([4, 4]); ctx.lineWidth = state.lit === 'e' ? 2 : 1.2;
      ctx.beginPath(); ctx.moveTo(X(split), box.t); ctx.lineTo(X(split), box.b); ctx.stroke(); ctx.setLineDash([]);
      label(ctx, `pass ${split}: they differ by > 0.1`, X(split) + (X(split) > w * .6 ? -6 : 6), box.t + 14, {align: X(split) > w * .6 ? 'right' : 'left', colour: K[1]});
    }
    // run b under run a: while they agree, blue covers ochre; once separated, both show
    const litA = state.lit === 'x', litB = state.lit === 'e';
    for (const [xs, colour, size, line] of [[run.b, K[1], litB ? 4.2 : 3.2, litB ? 2 : 1.3], [run.a, K[0], litA ? 4.2 : 3.2, litA ? 2 : 1.3]]) {
      ctx.strokeStyle = colour; ctx.globalAlpha = .45; ctx.lineWidth = line; ctx.beginPath();
      for (let n = 0; n <= k; n++) n ? ctx.lineTo(X(n), Y(xs[n])) : ctx.moveTo(X(n), Y(xs[n]));
      ctx.stroke(); ctx.globalAlpha = 1; ctx.fillStyle = colour;
      for (let n = 0; n <= k; n++) { ctx.beginPath(); ctx.arc(X(n), Y(xs[n]), size, 0, 7); ctx.fill(); }
    }
    label(ctx, 'a', box.l + 8, box.b - 8, {colour: K[0], font: SERIF, size: 16});
    label(ctx, 'b', box.l + 22, box.b - 8, {colour: K[1], font: SERIF, size: 16});
  });

  const tick = animate(el, dt => {
    state.t += dt * RATE;
    const k = Math.min(N, Math.floor(state.t));
    if (k !== state.shown) { state.shown = k; writeCode(); fig.redraw(); }
    return k < N;
  });
  const restart = () => { run = pair(state.r, X0, GAP, N); split = firstAbove(run.d, .1); state.t = 0; state.shown = 0; writeCode(); fig.redraw(); tick.start(); };

  const picks = choice(controls, [[3.2, 'r = 3.2'], [3.7, '3.7'], [4, '4']], state.r, v => { state.r = Number(v); restart(); }, 'Value of r');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  writeCode();
  el.addEventListener('onscreen', () => { if (!state.t) tick.start(); });

  return {
    set(o) { if (o.r !== undefined) { state.r = o.r; picks.select(o.r); } restart(); },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
