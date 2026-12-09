// "How periods scale": a race of two circular orbits, of radii 1 and λ, around one centre. The orbits, and a time
// line with a mark each time a body completes a lap. Each period is measured by the program (velocity Verlet, one
// fixed step, the angle followed until it has turned once), not taken from the law.
// Large form: the reader first picks a guess for T₂/T₁; then the outer body starts, with a purple ring that runs at
// the guess. Small form (mini): one setting of k, both bodies from the start, no controls, one canvas.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {race, TAU} from '../engine-kepler.mjs';

const W = 6, LAP = 1.4, HOLD = 1.4;          // laps on the time line, seconds per inner lap, pause before a rerun
const GUESSES = [[0, 'the same'], [.5, '√2 ≈ 1.41'], [1, '2'], [1.5, '2<sup>3/2</sup> ≈ 2.83']];
const minus = v => String(v).replace('-', '−');

export function build(el, {k = -1, lambda = 2, mini = false} = {}) {
  const state = {k, lambda, ratio: race(k, lambda).measured, guess: null, shown: mini, t: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', mini ? `<div class="fig-canvas"></div>` : `<div class="kepler-two"><div class="fig-canvas"></div><div class="fig-canvas"></div></div>`);
  if (!mini) el.insertAdjacentHTML('beforeend', `<div class="fig-controls"><span class="kepler-ask">Your guess for <i>T</i><sub>2</sub>/<i>T</i><sub>1</sub>:</span></div>`);
  const guessRatio = () => state.lambda ** state.guess;

  // the two bodies on their circles, in a square box {l, t, side}
  const orbits = (ctx, B) => {
    const lit = state.lit, R = state.lambda, cx = B.l + B.side / 2, cy = B.t + B.side / 2, s = (B.side / 2 - 18) / R;
    const P = (r, a) => [cx + r * s * Math.cos(a), cy - r * s * Math.sin(a)];
    for (const r of [1, R]) {
      const outer = r === R;
      ctx.strokeStyle = outer && lit === 'lam' ? K[1] : LINE; ctx.lineWidth = outer && lit === 'lam' ? 2.4 : 1.2;
      ctx.beginPath(); ctx.arc(cx, cy, r * s, 0, TAU); ctx.stroke();
      ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(cx + r * s + 5, cy); ctx.lineTo(cx + r * s - 5, cy); ctx.stroke();
    }
    ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(cx, cy, 3.5, 0, TAU); ctx.fill();
    const body = (r, a) => {
      const turn = ((a % TAU) + TAU) % TAU;
      ctx.strokeStyle = K[0]; ctx.lineWidth = 2; ctx.globalAlpha = .45; ctx.beginPath(); ctx.arc(cx, cy, r * s, -turn, 0); ctx.stroke(); ctx.globalAlpha = 1;
      const [x, y] = P(r, a); ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(x, y, lit === 'r' ? 7.5 : 5.5, 0, TAU); ctx.fill();
    };
    const t = state.t;
    body(1, TAU * t);
    if (state.shown) {
      if (state.guess !== null) {
        const [x, y] = P(R, TAU * t / guessRatio());
        ctx.strokeStyle = K[3]; ctx.lineWidth = lit === 'guess' ? 3.4 : 2.2; ctx.beginPath(); ctx.arc(x, y, 10, 0, TAU); ctx.stroke();
      }
      body(R, TAU * t / state.ratio);
    } else {
      const [x, y] = P(R, 0); label(ctx, '?', Math.min(B.l + B.side - 10, x + 7), y + 7, {align: 'center', colour: K[0], font: SERIF, size: 20, weight: 600});
    }
    label(ctx, 'r = 1', cx, cy + s * .55, {align: 'center', colour: MUTED, font: SERIF, size: 13});
    label(ctx, `r = ${R}`, cx - R * s * .72 - 2, cy - R * s * .72 - 4, {align: 'right', colour: lit === 'lam' ? K[1] : MUTED, font: SERIF, size: 13});
    if (mini) label(ctx, `k = ${minus(state.k)}`, 6, 18, {colour: K[1], font: SERIF, size: 15, weight: lit === 'k' ? 700 : ''});
  };

  // the time line in a box {l, r, t, b}: a mark each time a body completes a lap
  const timeline = (ctx, L) => {
    const lit = state.lit, R = state.lambda, t = state.t;
    const X = v => L.l + v / W * (L.r - L.l), rows = [L.t + (L.b - L.t) * .28, L.t + (L.b - L.t) * .76];
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let n = 0; n <= W; n++) { ctx.beginPath(); ctx.moveTo(X(n), L.t); ctx.lineTo(X(n), L.b); ctx.stroke(); label(ctx, String(n), X(n), L.b + 15, {align: 'center', size: 11}); }
    label(ctx, mini ? 'time, in inner laps' : 'time, in laps of the inner body →', L.r, L.b + 31, {align: 'right', size: 11.5});
    rows.forEach((y, i) => {
      ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(L.l, y); ctx.lineTo(L.r, y); ctx.stroke();
      label(ctx, i ? `r = ${R}` : 'r = 1', L.l - 7, y + 4, {align: 'right', font: SERIF, size: 13, colour: i && lit === 'lam' ? K[1] : INK});
    });
    const big = lit === 'T', tick = (x, y) => { ctx.fillStyle = K[0]; ctx.fillRect(x - (big ? 2 : 1.5), y - (big ? 12 : 8), big ? 4 : 3, big ? 24 : 16); };
    for (let n = 1; n <= Math.min(W, t); n++) tick(X(n), rows[0]);
    if (state.shown && state.guess !== null) {
      const g = guessRatio();
      ctx.strokeStyle = K[3]; ctx.lineWidth = lit === 'guess' ? 2.6 : 1.6;
      for (let n = 1; n * g <= W + 1e-9; n++) { ctx.beginPath(); ctx.arc(X(n * g), rows[1], 7, 0, TAU); ctx.stroke(); }
    }
    if (state.shown) for (let n = 1; n * state.ratio <= Math.min(W, t) + 1e-9; n++) tick(X(n * state.ratio), rows[1]);
    else label(ctx, 'pick a guess below to start this body', (L.l + L.r) / 2, rows[1] - 16, {align: 'center', colour: K[3], size: 12.5});
    const now = X(Math.min(W, t));
    ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(now, L.t - 2); ctx.lineTo(now, L.b + 2); ctx.stroke(); ctx.setLineDash([]);
    if (state.shown) label(ctx, `T₂/T₁ = ${state.ratio.toFixed(mini ? 4 : 3)}, measured`, L.l, mini ? L.b + 46 : L.t - 8, {colour: K[2], size: 12.5, weight: lit === 'ratio' ? 700 : 500});
  };

  const boxes = el.querySelectorAll('.fig-canvas'), figs = [];
  if (mini) figs.push(canvasIn(boxes[0], 1.18, (ctx, w, h) => { ctx.clearRect(0, 0, w, h); orbits(ctx, {l: w * .15, t: 0, side: w * .7}); timeline(ctx, {l: 40, r: w - 10, t: w * .7 + 8, b: h - 54}); }));
  else {
    figs.push(canvasIn(boxes[0], 1, (ctx, w, h) => { ctx.clearRect(0, 0, w, h); orbits(ctx, {l: 0, t: 0, side: w}); }));
    figs.push(canvasIn(boxes[1], .62, (ctx, w, h) => { ctx.clearRect(0, 0, w, h); timeline(ctx, {l: 50, r: w - 14, t: 34, b: h - 40}); }));
  }
  const redraw = () => figs.forEach(f => f.redraw());

  const run = animate(el, dt => {
    if (dt > 100) { state.t = W; redraw(); return false; }
    state.t += dt / LAP;
    if (state.t > W + HOLD / LAP) state.t = 0;
    redraw();
    return true;
  });
  el.addEventListener('onscreen', () => run.start());

  let outs = null, picks = null;
  const report = () => {
    if (!outs) return;
    if (state.guess === null) { outs.guess.textContent = 'none yet'; outs.measured.textContent = '—'; outs.verdict.textContent = ''; return; }
    const g = guessRatio(), m = state.ratio;
    outs.guess.textContent = g.toFixed(3);
    outs.measured.textContent = m.toFixed(3);
    outs.verdict.textContent = Math.abs(g / m - 1) < .005 ? `right: the outer lap takes ${m.toFixed(2)} times as long` : `the real lap is ${(m / g).toFixed(2)} times your guess`;
  };
  const pick = p => { state.guess = Number(p); state.shown = true; state.t = 0; picks?.select(p); report(); redraw(); run.start(); };
  if (!mini) {
    picks = choice(el.querySelector('.fig-controls'), GUESSES, null, pick, 'Your guess for the ratio of the periods');
    outs = readout(el, [['guess', 'Your guess'], ['measured', 'Measured <i class="k3">T</i><sub>2</sub>/<i class="k3">T</i><sub>1</sub>'], ['verdict', '']]);
    report();
  }
  return {
    set(o) { if (o.guess !== undefined) pick(o.guess); },
    highlight(key) { state.lit = key; redraw(); }
  };
}
