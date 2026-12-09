// Mechanical similarity, run twice. The program runs a small orbit r(t) from (1, 0), and separately a large orbit
// R(t) from (λ, 0) with λ/τ times the velocity, both with the same fixed step. Purple rings mark the prediction
// λ·r(t/τ). Left: the two orbits in the plane. Right: the x-coordinate of each run against time, with green marks
// at the first lap time T of the small run and at τ·T. Controls: λ and the exponent k of the potential.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {similarity, positionAt, TAU} from '../engine-kepler.mjs';

const PLAY = 8, HOLD = 1;                    // seconds for the whole window, pause before a rerun
const minus = v => String(v).replace('-', '−');
const sci = g => { if (g < 1e-12) return 'below 10⁻¹²'; const [m, e] = g.toExponential(1).split('e'); return `${m} × 10${e.replace('-', '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d])}`; };

// the first time after the start at which the run crosses the positive x-axis upward again: its first lap
function firstLap(tr) {
  for (let i = 10; i < tr.length; i++) if (tr.y[i - 1] < 0 && tr.y[i] >= 0 && tr.x[i] > 0) return (i - 1 + -tr.y[i - 1] / (tr.y[i] - tr.y[i - 1])) * tr.dt;
  return NaN;
}

export function build(el, {k = -1, lambda = 2} = {}) {
  const state = {k, lambda, t: 0, lit: null};
  let sim, lap;
  const compute = () => { sim = similarity(state.k, state.lambda); lap = firstLap(sim.small); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="kepler-two"><div class="fig-canvas"></div><div class="fig-canvas"></div></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const [boxA, boxB] = el.querySelectorAll('.fig-canvas');

  const along = (tr, t1, draw) => { const n = Math.min(tr.length - 1, Math.floor(t1 / tr.dt)), every = Math.max(1, Math.floor(n / 600)); for (let i = 0; i <= n; i += every) draw(i); };

  const plane = canvasIn(boxA, 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const lit = state.lit, big = Math.max(1, state.lambda), c = w / 2, s = (w / 2 - 14) / big, P = (x, y) => [c + x * s, c - y * s];
    ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(c, c, 3, 0, TAU); ctx.fill();
    // whole paths, faint, then the part up to now
    for (const [tr, width] of [[sim.small, 1.3], [sim.big, 2]]) {
      ctx.strokeStyle = FAINT; ctx.lineWidth = width; ctx.beginPath();
      along(tr, sim.window, i => { const [x, y] = P(tr.x[i], tr.y[i]); i ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }); ctx.stroke();
      ctx.strokeStyle = K[0]; ctx.globalAlpha = .55; ctx.beginPath();
      along(tr, state.t, i => { const [x, y] = P(tr.x[i], tr.y[i]); i ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }); ctx.stroke(); ctx.globalAlpha = 1;
    }
    // λ: from the start of the small run to the start of the large run
    ctx.strokeStyle = K[1]; ctx.lineWidth = lit === 'lam' ? 3 : 1.6; ctx.beginPath(); ctx.moveTo(...P(0, 0)); ctx.lineTo(...P(state.lambda, 0)); ctx.stroke();
    label(ctx, `×${state.lambda}`, P(state.lambda / 2, 0)[0], c - 6, {align: 'center', colour: K[1], font: SERIF, size: 13});
    // now: the two bodies and the prediction
    const [sx, sy] = positionAt(sim.small, state.t), [bx, by] = positionAt(sim.big, state.t), [px, py] = positionAt(sim.small, state.t / sim.tau);
    ctx.fillStyle = K[0];
    for (const [x, y, r] of [[sx, sy, 4.5], [bx, by, 6]]) { ctx.beginPath(); ctx.arc(...P(x, y), lit === 'r' ? r + 2 : r, 0, TAU); ctx.fill(); }
    ctx.strokeStyle = K[3]; ctx.lineWidth = lit === 'pred' ? 3.2 : 2; ctx.beginPath(); ctx.arc(...P(state.lambda * px, state.lambda * py), 11, 0, TAU); ctx.stroke();
    const tag = (text, [x, y]) => label(ctx, text, Math.min(w - 34, Math.max(4, x + 10)), Math.min(h - 6, Math.max(16, y - 10)), {colour: K[0], font: SERIF, size: 14, weight: 600});
    tag('r(t)', P(sx, sy)); tag('R(t)', P(bx, by));
  });

  const graph = canvasIn(boxB, .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const lit = state.lit, big = Math.max(1, state.lambda), box = {l: 40, r: w - 12, t: 14, b: h - 34};
    const {X, Y} = axes(ctx, box, {x0: 0, x1: sim.window, y0: -big * 1.05, y1: big * 1.05});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.beginPath(); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke();
    for (const v of [-big, big]) label(ctx, minus(+v.toFixed(2)), box.l - 6, Y(v) + 4, {align: 'right', size: 11});
    label(ctx, '0', box.l - 6, Y(0) + 4, {align: 'right', size: 11});
    label(ctx, 'x-coordinate', box.l + 6, box.t - 3, {size: 11.5});
    label(ctx, 'time t →', box.r, h - 4, {align: 'right', size: 11.5});
    // the two runs: thin = small, thick = large; solid up to now
    for (const [tr, width] of [[sim.small, 1.3], [sim.big, 2.4]]) {
      ctx.strokeStyle = FAINT; ctx.lineWidth = width; ctx.beginPath();
      along(tr, sim.window, i => i ? ctx.lineTo(X(i * tr.dt), Y(tr.x[i])) : ctx.moveTo(X(0), Y(tr.x[0]))); ctx.stroke();
      ctx.strokeStyle = K[0]; ctx.beginPath();
      along(tr, state.t, i => i ? ctx.lineTo(X(i * tr.dt), Y(tr.x[i])) : ctx.moveTo(X(0), Y(tr.x[0]))); ctx.stroke();
    }
    // the prediction λ·x(t/τ), as purple dots
    ctx.fillStyle = K[3];
    for (let j = 0; j <= 48; j++) { const t = sim.window * j / 48, [x] = positionAt(sim.small, t / sim.tau); ctx.beginPath(); ctx.arc(X(t), Y(state.lambda * x), lit === 'pred' ? 3.6 : 2.6, 0, TAU); ctx.fill(); }
    // the clock: the first lap of the small run, T, and τ·T (merge when close, e.g. k = 2 or λ = 1)
    if (lap > 0) {
      ctx.strokeStyle = K[2]; ctx.fillStyle = K[2]; ctx.lineWidth = lit === 'tau' ? 2.6 : 1.4;
      const t2 = lap * sim.tau, merged = t2 <= sim.window && Math.abs(X(lap) - X(t2)) < 26;
      const marks = merged ? [[(lap + t2) / 2, Math.abs(sim.tau - 1) < 1e-3 ? 'T = τT' : 'T, τT']] : [[lap, 'T'], [t2, 'τT']];
      for (const [t, text] of marks) {
        if (t > sim.window) continue;
        ctx.beginPath(); ctx.moveTo(X(t), box.b); ctx.lineTo(X(t), box.b + 7); ctx.stroke();
        label(ctx, text, X(t), box.b + 20, {align: 'center', colour: K[2], font: SERIF, size: 14, weight: lit === 'tau' ? 700 : ''});
      }
    }
    const now = X(Math.min(sim.window, state.t));
    ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(now, box.t); ctx.lineTo(now, box.b); ctx.stroke(); ctx.setLineDash([]);
  });
  const redraw = () => { plane.redraw(); graph.redraw(); };

  const run = animate(el, dt => {
    if (dt > 100) { state.t = sim.window; redraw(); return false; }
    state.t += dt * sim.window / PLAY;
    if (state.t > sim.window * (1 + HOLD / PLAY)) state.t = 0;
    redraw();
    return true;
  });
  el.addEventListener('onscreen', () => run.start());

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['tau', 'Clock factor <i class="k3">τ</i> = <i class="k2">λ</i><sup>1 − <i class="k2">k</i>/2</sup>'], ['gap', 'Largest gap ÷ <i class="k2">λ</i>']]);
  const report = () => { outs.tau.textContent = sim.tau.toFixed(3); outs.gap.textContent = sci(sim.gap); };
  const update = () => { compute(); report(); state.t = Math.min(state.t, sim.window); redraw(); run.start(); };
  const ls = slider(controls, {label: 'Scale <i class="k2">λ</i>', min: .5, max: 3, step: .1, value: state.lambda, format: v => v.toFixed(1), play: 8,
    oninput: v => { state.lambda = v; update(); }});
  const picks = choice(controls, [[-1, 'k = −1, gravity'], [1, '1'], [2, '2, spring']], state.k, v => { state.k = Number(v); update(); }, 'Exponent k of the potential');
  report();

  return {
    set(o) {
      if (o.lambda !== undefined) { state.lambda = o.lambda; ls.setValue(o.lambda); }
      if (o.k !== undefined) { state.k = o.k; picks.select(o.k); }
      state.t = 0; update();
    },
    highlight(key) { state.lit = key; redraw(); }
  };
}
