// "Turning a circle", first figure: the phase counter θ ← (θ + α) mod 1, run pass by pass for three steps at once:
// α = 1/3, α = 2/5 and the golden mean. Each circle shows the points visited so far, the chords between
// consecutive points, and the last turn by α as an ochre arc. The program text under the circles traces one of
// them. Also exports the small drawing helpers that the other figures of the chapter use.
import {canvasIn, animate, choice, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {GOLDEN, rotationOrbit} from '../engine-rotation.mjs';

const TAU = 2 * Math.PI;
export const frac = x => x - Math.floor(x);
// A point of the circle, θ in turns: 0 at the right, counterclockwise.
export const onCircle = (cx, cy, r, t) => [cx + r * Math.cos(TAU * t), cy - r * Math.sin(TAU * t)];
// An arc from θ = a counterclockwise by `turn` turns.
export function arc(ctx, cx, cy, r, a, turn) { ctx.beginPath(); ctx.arc(cx, cy, r, -TAU * a, -TAU * (a + turn), true); }
export function dot(ctx, x, y, r, colour) { ctx.fillStyle = colour; ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.fill(); }
export function ring(ctx, x, y, r, colour, width = 2) { ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.beginPath(); ctx.arc(x, y, r, 0, 7); ctx.stroke(); }

// The three steps of the figure: the name used by set(), the value, the label, and the return time (0: none).
export const STEPS = [
  {key: '1/3', value: 1 / 3, text: '1/3', q: 3},
  {key: '2/5', value: 2 / 5, text: '2/5', q: 5},
  {key: 'golden', value: GOLDEN, text: '(√5 − 1)/2', q: 0}
];
const N = 34, RATE = 3.2;                  // passes drawn, passes per second
const f3 = v => v.toFixed(3);

export function build(el, {pick = '2/5'} = {}) {
  const state = {pick, t: 0, lit: null};
  const orbits = STEPS.map(s => rotationOrbit(s.value, N + 1));
  el.innerHTML = `<div class="fig-canvas"></div>
    <pre class="rotation-code" aria-label="The program"></pre>
    <div class="fig-controls"></div>
    <figcaption>Three runs of the program, pass by pass. <b class="k1">Blue</b>: the states θ visited so far. <b class="k2">Ochre</b>: the last turn by α. <b class="k4">Purple ring</b>: the start, θ = 0. The program text traces the run you choose.</figcaption>`;
  const code = el.querySelector('.rotation-code'), controls = el.querySelector('.fig-controls');
  const shown = () => Math.min(N, Math.floor(state.t));

  const writeCode = () => {
    const i = STEPS.findIndex(s => s.key === state.pick), s = STEPS[i], n = shown(), xs = orbits[i];
    const A = `<span class="k2${state.lit === 'alpha' ? ' lit' : ''}">alpha</span>`, T = `<span class="k1${state.lit === 'theta' ? ' lit' : ''}">theta</span>`;
    const value = s.q ? s.text : `${s.value.toFixed(6)}…`;
    const trace = n > 0
      ? `pass ${n}:  <span class="k1">${f3(xs[n])}</span> = (<span class="k1">${f3(xs[n - 1])}</span> + <span class="k2">${f3(s.value)}</span>) % 1${s.q && n >= s.q ? `\n<span class="k4">back at 0 after ${s.q} passes</span>` : ''}`
      : `pass 0:  <span class="k1">0.000</span> (start)`;
    code.innerHTML = `${A} = <span class="k2">${value}</span>
${T} = <span class="k1">0</span>
<b>repeat</b>:
    ${T} = (${T} + ${A}) % 1
<span class="rotation-trace">${trace}</span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? .5 : .39, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const k = shown(), cell = w / 3, tight = cell < 215, r = Math.min(cell / 2 - 18, (h - 66) / 2), cy = (h - 44) / 2 + 2;
    STEPS.forEach((s, i) => {
      const cx = cell * (i + .5), xs = orbits[i];
      if (s.key === state.pick) { ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(cell * i + 4, 2, cell - 8, h - 4); }
      ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.arc(cx, cy, r, 0, TAU); ctx.stroke();
      // chords between consecutive states
      ctx.strokeStyle = K[0]; ctx.lineWidth = 1;
      for (let j = 1; j <= k; j++) {
        ctx.globalAlpha = Math.max(.12, .5 - (k - j) * .04);
        const [x0, y0] = onCircle(cx, cy, r, xs[j - 1]), [x1, y1] = onCircle(cx, cy, r, xs[j]);
        ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
      }
      ctx.globalAlpha = 1;
      // the start
      const [sx, sy] = onCircle(cx, cy, r, 0);
      ring(ctx, sx, sy, state.lit === 'q' ? 10 : 8, K[3], state.lit === 'q' ? 3 : 2);
      // the states
      for (let j = 0; j <= k; j++) { const [x, y] = onCircle(cx, cy, r, xs[j]); dot(ctx, x, y, state.lit === 'theta' ? 4.5 : 3.2, K[0]); }
      // the last turn by α
      if (k > 0) {
        ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'alpha' ? 5 : 3.5;
        arc(ctx, cx, cy, r + 7, xs[k - 1], s.value); ctx.stroke();
        const [x, y] = onCircle(cx, cy, r, xs[k]); dot(ctx, x, y, 6, K[0]);
      }
      // the label and the verdict
      label(ctx, `α = ${s.text}`, cx, h - 30, {align: 'center', font: SERIF, size: tight ? 14 : 16, colour: K[1]});
      const distinct = s.q ? Math.min(k + 1, s.q) : k + 1;
      const back = s.q && k >= s.q;
      const pts = `${distinct} point${distinct === 1 ? '' : 's'}`;
      const verdict = tight ? (back ? `back after ${s.q}` : pts) : back ? `back at the start after ${s.q} passes` : `${k} pass${k === 1 ? '' : 'es'}, ${distinct} different point${distinct === 1 ? '' : 's'}`;
      label(ctx, verdict, cx, h - 10, {align: 'center', colour: back ? K[3] : MUTED, size: tight ? 11.5 : 12.5});
    });
  });

  const run = animate(el, dt => {
    state.t += dt * RATE;
    if (state.t > N) state.t = N;
    writeCode(); fig.redraw();
    return state.t < N;
  });
  const restart = () => { state.t = 0; writeCode(); fig.redraw(); run.start(); };
  const picks = choice(controls, STEPS.map(s => [s.key, `α = ${s.text}`]), state.pick, v => { state.pick = v; writeCode(); fig.redraw(); }, 'Step α traced by the program');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  writeCode();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) { if (o.pick) { state.pick = o.pick; picks.select(o.pick); } restart(); },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
