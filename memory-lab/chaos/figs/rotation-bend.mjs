// The circle map θ ← θ + Ω − (K/2π) sin 2πθ mod 1. Left: its graph on the square, with the cobweb of the program
// from θ = 0, as in the chapter "A loop of one line". Right: the states on the circle. When the program locks on a
// loop, the q states of the loop are marked. Sliders: the bend K and the step Ω.
import {canvasIn, animate, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {lift, rotationNumber, lockedCycle} from '../engine-rotation.mjs';
import {frac, onCircle, dot, ring} from './rotation.mjs';

const N = 200, RATE = 14, WEB = 14;        // passes drawn, passes per second, passes shown in the cobweb
// The readings of the figure, shared with the browser check.
export function verdict(omega, bend) {
  const cycle = lockedCycle(omega, bend, {transient: 3000, qMax: 400});
  const rho = cycle ? cycle.p / cycle.q : rotationNumber(omega, bend, {steps: 20000, transient: 2000});
  return {cycle, rho};
}
export const rhoText = ({cycle, rho}) => cycle ? `${cycle.p}/${cycle.q} = ${rho.toFixed(5)}` : `${rho.toFixed(5)}`;
export const loopText = ({cycle}) => cycle ? `a loop of ${cycle.q} ${cycle.q === 1 ? 'pass' : 'passes'}` : 'no loop within 400 passes';

export function build(el, {K: bend = 1, omega = .36} = {}) {
  const state = {K: bend, omega, t: 0, lit: null};
  let xs, end, cyclePts;
  const compute = () => {
    xs = new Float64Array(N + 1); let t = 0;
    for (let k = 0; k <= N; k++) { xs[k] = frac(t); t = lift(t, state.omega, state.K); }
    end = verdict(state.omega, state.K);
    cyclePts = [];
    if (end.cycle) { let u = 0; for (let k = 0; k < 3000; k++) u = lift(u, state.omega, state.K); for (let j = 0; j < end.cycle.q; j++) { cyclePts.push(frac(u)); u = lift(u, state.omega, state.K); } }
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .52, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const k = Math.min(N, Math.floor(state.t)), side = Math.min(w * .5 - 34, h - 34);
    const box = {l: 30, r: 30 + side, t: 8, b: 8 + side}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: 1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, side, side);
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(X(0), Y(0)); ctx.lineTo(X(1), Y(1)); ctx.stroke(); ctx.setLineDash([]);
    // the graph of θ ↦ F(θ) mod 1, broken where it wraps
    ctx.strokeStyle = state.lit === 'K' ? K[1] : INK; ctx.lineWidth = state.lit === 'K' ? 2.6 : 1.8; ctx.beginPath();
    let prev = null;
    for (let i = 0; i <= 400; i++) {
      const x = i / 400, y = frac(lift(x, state.omega, state.K));
      if (prev !== null && Math.abs(y - prev) > .5) ctx.moveTo(X(x), Y(y)); else if (i) ctx.lineTo(X(x), Y(y)); else ctx.moveTo(X(x), Y(y));
      prev = y;
    }
    ctx.stroke();
    // highlight the vertical shift Ω at θ = 0 when Omega is pointed at in the text
    if (state.lit === 'Omega') {
      const om = frac(state.omega);
      ctx.strokeStyle = K[1]; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(X(0) + 1.5, Y(0)); ctx.lineTo(X(0) + 1.5, Y(om)); ctx.stroke();
      dot(ctx, X(0), Y(om), 5, K[1]);
      label(ctx, `Ω = ${state.omega.toFixed(2)}`, X(0) + 8, Math.max(box.t + 14, Y(om) + 4), {colour: K[1], size: 12, weight: 500});
    }
    // the cobweb of the last passes
    for (let n = Math.max(1, k - WEB); n <= k; n++) {
      const a = xs[n - 1], b = xs[n];
      ctx.strokeStyle = K[0]; ctx.globalAlpha = Math.max(.2, 1 - (k - n) / WEB); ctx.lineWidth = n === k ? 2 : 1.2;
      ctx.beginPath(); ctx.moveTo(X(a), Y(n === 1 ? 0 : a)); ctx.lineTo(X(a), Y(b)); ctx.lineTo(X(b), Y(b)); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    if (k >= N) for (const c of cyclePts.slice(0, 40)) dot(ctx, X(c), Y(c), 4.5, K[3]);
    for (const v of [0, .5, 1]) { label(ctx, String(v), X(v), box.b + 16, {align: 'center', size: 11}); label(ctx, String(v), box.l - 6, Y(v) + 4, {align: 'right', size: 11}); }
    label(ctx, 'θ → next θ', X(.03), Y(.97) + 6, {font: SERIF, size: 13, colour: MUTED});

    // the circle
    const r = Math.min((w - box.r - 40) / 2, h / 2 - 28), cx = (box.r + w) / 2 + 4, cy = h / 2 - 10;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.arc(cx, cy, r, 0, 7); ctx.stroke();
    const [sx, sy] = onCircle(cx, cy, r, 0); ring(ctx, sx, sy, 8, MUTED, 1.2);
    for (let n = 0; n <= k; n++) { const [x, y] = onCircle(cx, cy, r, xs[n]); ctx.globalAlpha = n === k ? 1 : .55; dot(ctx, x, y, n === k ? 5.5 : state.lit === 'theta' ? 3.4 : 2.4, K[0]); }
    ctx.globalAlpha = 1;
    if (k >= N) for (const c of cyclePts.slice(0, 60)) { const [x, y] = onCircle(cx, cy, r + 9, c); dot(ctx, x, y, state.lit === 'q' ? 5.5 : 4, K[3]); }
    label(ctx, `${k} passes`, cx, h - 6, {align: 'center', size: 12});
  });

  const outs = readout(el, [['rho', 'Rotation number <i class="k3">ρ</i>'], ['loop', '']]);
  const report = () => { outs.rho.textContent = rhoText(end); outs.loop.textContent = loopText(end); };
  const run = animate(el, dt => { state.t = Math.min(N, state.t + dt * RATE * (1 + state.t / 40)); fig.redraw(); return state.t < N; });
  const jump = () => { compute(); state.t = N; report(); fig.redraw(); };
  const controls = el.querySelector('.fig-controls');
  const ks = slider(controls, {label: 'Bend <i class="k2">K</i>', min: 0, max: 1, step: .01, value: state.K, format: v => v.toFixed(2), oninput: v => { state.K = v; jump(); }});
  const ws = slider(controls, {label: 'Step <i class="k2">Ω</i>', min: 0, max: 1, step: .001, value: state.omega, format: v => v.toFixed(3), oninput: v => { state.omega = v; jump(); }});
  report();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) {
      if (o.K !== undefined) { state.K = o.K; ks.setValue(o.K); }
      if (o.omega !== undefined) { state.omega = o.omega; ws.setValue(o.omega); }
      compute(); report(); state.t = 0; fig.redraw(); run.start();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
