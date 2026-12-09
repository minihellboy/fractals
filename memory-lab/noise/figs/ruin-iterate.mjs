// "A walk hits a wall": value iteration. The program starts from u = (1, 0, …, 0) and sweeps k = 1 … N − 1 again and
// again, replacing u_k by p·u_{k+1} + q·u_{k−1} (Gauss–Seidel). Blue dots: the vector after the current pass.
// Green: the exact u_k. Ochre: the error at each k. Purple: the two fixed ends u_0 = 1 and u_N = 0.
// The passes speed up as the run goes on, and the run stops when the largest error is below 0.0001.
import {canvasIn, animate, choice, readout, label, K, FAINT, SERIF} from '../../article.mjs';
import {startVector, gaussSeidelPass, maxError, ruinCurve, ITERATION} from '../engine-ruin.mjs';
import {grid, fmt, sci, group, newButton} from './ruin.mjs';

export function build(el, {p = .5} = {}) {
  const {N, tol} = ITERATION;
  const state = {p, pass: 0, t: 0, lit: null};
  let u = startVector(N), exact = ruinCurve(N, state.p), error = maxError(u, state.p);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 14, t: 14, b: h - 30}, lit = state.lit;
    const X = k => box.l + k / N * (box.r - box.l), Y = v => box.b - v * (box.b - box.t);
    grid(ctx, box, Y, [0, .25, .5, .75, 1], v => String(v));
    for (const k of [0, 12, 24, 36, 48]) label(ctx, String(k), X(k), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'k →', box.r, box.b + 27, {align: 'right', size: 11, font: SERIF});
    // the error at each k
    ctx.strokeStyle = K[1]; ctx.lineWidth = lit === 'e' ? 2.6 : 1.4;
    for (let k = 1; k < N; k++) { ctx.beginPath(); ctx.moveTo(X(k), Y(u[k])); ctx.lineTo(X(k), Y(exact[k])); ctx.stroke(); }
    // where the error is largest: a mark on the axis
    let km = 1; for (let k = 1; k < N; k++) if (Math.abs(u[k] - exact[k]) > Math.abs(u[km] - exact[km])) km = k;
    const sz = lit === 'e' ? 8 : 5;
    ctx.fillStyle = K[1]; ctx.beginPath(); ctx.moveTo(X(km), box.b - 1); ctx.lineTo(X(km) - sz, box.b - 1 - sz * 1.4); ctx.lineTo(X(km) + sz, box.b - 1 - sz * 1.4); ctx.fill();
    // the exact answer
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'u' ? 3.4 : 2; ctx.beginPath();
    exact.forEach((v, k) => k ? ctx.lineTo(X(k), Y(v)) : ctx.moveTo(X(k), Y(v))); ctx.stroke();
    // the vector of the program
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1; ctx.beginPath(); u.forEach((v, k) => k ? ctx.lineTo(X(k), Y(v)) : ctx.moveTo(X(k), Y(v))); ctx.stroke();
    ctx.fillStyle = K[0];
    for (let k = 1; k < N; k++) { ctx.beginPath(); ctx.arc(X(k), Y(u[k]), lit === 'k' ? 3.6 : 2.8, 0, 7); ctx.fill(); }
    // the two ends, fixed by the walls
    ctx.fillStyle = K[3];
    for (const k of [0, N]) { ctx.beginPath(); ctx.arc(X(k), Y(u[k]), lit === 'N' ? 6 : 4.5, 0, 7); ctx.fill(); }
    label(ctx, `pass ${group(state.pass)}`, box.r - 8, box.t + 18, {align: 'right', size: 15, colour: K[0], font: SERIF});
    label(ctx, 'exact u', box.r - 8, box.t + 36, {align: 'right', size: 12, colour: K[2]});
    label(ctx, `p = ${state.p}`, box.l + 8, box.b - 10, {size: lit === 'p' ? 16 : 13, colour: K[1], font: SERIF, weight: lit === 'p' ? 700 : ''});
  });

  const outs = readout(el, [['pass', 'Pass'], ['error', 'Largest error']]);
  const report = () => {
    outs.pass.textContent = group(state.pass);
    outs.error.textContent = error < 1e-3 ? sci(error, 3) : fmt(error, 4);
    el.dataset.pass = String(state.pass); el.dataset.done = String(error < tol);
  };
  // passes per second grow with the pass number: the first passes are slow enough to follow
  const run = animate(el, dt => {
    state.t += dt * (6 + 2.5 * state.t);
    const until = performance.now() + (dt > 1 ? 1e9 : 8);
    while (state.pass < state.t && error >= tol && performance.now() < until) { gaussSeidelPass(u, state.p); state.pass++; error = maxError(u, state.p); }
    report(); fig.redraw();
    return error >= tol;
  });
  const restart = () => { u = startVector(N); exact = ruinCurve(N, state.p); error = maxError(u, state.p); state.pass = 0; state.t = 0; report(); fig.redraw(); run.start(); };
  const stepOnce = () => {
    run.stop();
    if (error < tol) { u = startVector(N); state.pass = 0; }
    gaussSeidelPass(u, state.p); state.pass++; state.t = state.pass; error = maxError(u, state.p);
    report(); fig.redraw();
  };
  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, ITERATION.ps.map((v, i) => [v, i ? String(v) : `p = ${v}`]), state.p, v => { state.p = Number(v); restart(); }, 'Probability p of a step up');
  newButton(controls, '+1 pass', stepOnce);
  newButton(controls, '↻ Run again', restart);
  const cap = el.querySelector('figcaption'); if (cap) el.append(cap);
  // the first view: a few passes done, so that the wave from the wall is visible
  for (let i = 0; i < 12; i++) { gaussSeidelPass(u, state.p); state.pass++; }
  error = maxError(u, state.p); state.t = state.pass; report(); fig.redraw();
  el.addEventListener('onscreen', () => { if (error >= tol) run.start(); });

  return {
    set(o) { if (o.p !== undefined) { state.p = o.p; picks.select(o.p); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
