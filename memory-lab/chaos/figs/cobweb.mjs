// The cobweb: run the loop on the graph. From x go up to the curve y = f(x), then across to the diagonal y = x,
// which turns the output into the next input. Large form: slider for r, drag to choose the start, a read-out of
// where the loop ends. Small form (mini): one fixed r, the cobweb and the list of states under it, no controls.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {orbit, longRun} from '../engine-cobweb.mjs';

const f3 = v => v.toFixed(3);

function ending(r, x0) {
  const end = longRun(r, x0);
  if (end.kind === 'settles') return {text: `stops at ${f3(end.cycle[0])}`, cycle: end.cycle};
  if (end.kind === 'cycle') return {text: `loop of ${end.period}`, cycle: end.cycle};
  if (Math.abs(r - 1) < 1e-6) return {text: 'converges slowly to 0.000', cycle: [0]};
  if (Math.abs(r - 3) < 1e-6) return {text: 'converges slowly to 0.667', cycle: [2 / 3]};
  return {text: 'no loop up to 64', cycle: []};
}

export function build(el, {r = 2.8, x0 = .2, mini = false, steps = mini ? 60 : 50} = {}) {
  const state = {r, x0, t: 0, lit: null, end: ending(r, x0)};
  let xs = orbit(state.r, state.x0, steps);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  if (!mini) el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const side = mini ? w : Math.min(w, h), pad = mini ? 22 : 32;
    const box = {l: pad, r: side - 10, t: 10, b: side - (mini ? 18 : 28)}, {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1: 1});
    // frame and diagonal
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(X(0), Y(0)); ctx.lineTo(X(1), Y(1)); ctx.stroke(); ctx.setLineDash([]);
    // the curve
    ctx.strokeStyle = state.lit === 'r' ? K[1] : INK; ctx.lineWidth = state.lit === 'r' ? 2.6 : 1.8; ctx.beginPath();
    for (let i = 0; i <= 200; i++) { const x = i / 200, y = state.r * x * (1 - x); i ? ctx.lineTo(X(x), Y(Math.min(1.02, y))) : ctx.moveTo(X(x), Y(y)); }
    ctx.stroke();
    // the cobweb, drawn up to the current pass; older passes fade
    const k = Math.min(steps, Math.floor(state.t));
    for (let n = 1; n <= k; n++) {
      const a = xs[n - 1], b = xs[n], age = k - n;
      ctx.strokeStyle = K[0]; ctx.globalAlpha = state.lit === 'x' ? Math.max(.45, 1 - age / 14) : Math.max(.18, 1 - age / 14);
      ctx.lineWidth = state.lit === 'x' ? 2.2 : (n === k ? 2 : 1.3);
      ctx.beginPath(); ctx.moveTo(X(a), Y(n === 1 ? 0 : a)); ctx.lineTo(X(a), Y(b)); ctx.lineTo(X(b), Y(b)); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    // the start triangle and current-state blue dot (drawn before purple cycle dots so it never hides them)
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.moveTo(X(state.x0), box.b + 2); ctx.lineTo(X(state.x0) - 5, box.b + 10); ctx.lineTo(X(state.x0) + 5, box.b + 10); ctx.fill();
    const cur = xs[k]; ctx.beginPath(); ctx.arc(X(cur), Y(k === 0 ? 0 : cur), mini ? 3.2 : 4.2, 0, 7); ctx.fill();
    // where the loop ends: the values of the cycle on the diagonal (purple)
    if (k >= steps) for (const c of state.end.cycle.slice(0, 16)) {
      ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(c), Y(c), state.lit === 'xs' ? (mini ? 5 : 7) : (mini ? 3.5 : 5), 0, 7); ctx.fill();
    }
    // highlight fixed point x* when pointed at in the text
    if (state.lit === 'xs' && state.r > 1) {
      const xf = 1 - 1 / state.r;
      ctx.strokeStyle = K[3]; ctx.lineWidth = 1.6; ctx.setLineDash([3, 3]);
      ctx.beginPath(); ctx.moveTo(X(xf), box.b); ctx.lineTo(X(xf), Y(xf)); ctx.lineTo(box.l, Y(xf)); ctx.stroke(); ctx.setLineDash([]);
      ctx.strokeStyle = K[3]; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(X(xf), Y(xf), mini ? 6 : 8, 0, 7); ctx.stroke();
      if (!mini) label(ctx, 'x*', X(xf) + 10, Y(xf) + 14, {colour: K[3], font: SERIF, size: 15});
    }
    if (!mini) {
      for (const v of [0, .5, 1]) { label(ctx, String(v), X(v), box.b + 22, {align: 'center'}); label(ctx, String(v), box.l - 7, Y(v) + 4, {align: 'right'}); }
      label(ctx, 'y = x', X(.93), Y(.93) + 18, {align: 'right', font: SERIF, size: 14});
      const peakY = Y(Math.min(1, state.r / 4));
      label(ctx, `f(x) = ${state.r.toFixed(2)} x(1 − x)`, X(.5), Math.max(box.t + 16, peakY - 10), {align: 'center', font: SERIF, size: 14, colour: state.lit === 'r' ? K[1] : INK});
    }
    // small form: the states under the cobweb
    if (mini) {
      const top = side + 8, bottom = h - 4, sx = n => box.l + n / steps * (box.r - box.l), sy = v => bottom - v * (bottom - top);
      ctx.strokeStyle = LINE; ctx.strokeRect(box.l, top, box.r - box.l, bottom - top);
      ctx.strokeStyle = FAINT; ctx.beginPath(); for (let n = 0; n <= k; n++) n ? ctx.lineTo(sx(n), sy(xs[n])) : ctx.moveTo(sx(n), sy(xs[n])); ctx.stroke();
      ctx.fillStyle = K[0]; for (let n = 0; n <= k; n++) { ctx.beginPath(); ctx.arc(sx(n), sy(xs[n]), 1.8, 0, 7); ctx.fill(); }
    }
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), mini ? 1.42 : 1, draw);
  const canvas = fig.canvas;

  const run = animate(el, dt => { state.t += dt * (mini ? 9 : 6); fig.redraw(); return state.t < steps; });
  let outs = null, rSlider = null, picks = null;
  const report = () => { if (!outs) return; outs.start.textContent = f3(state.x0); outs.end.textContent = state.end.text; };
  const restart = () => { xs = orbit(state.r, state.x0, steps); state.end = ending(state.r, state.x0); state.t = 0; report(); fig.redraw(); run.start(); };

  if (!mini) {
    const controls = el.querySelector('.fig-controls');
    rSlider = slider(controls, {label: '<i class="k2">r</i>', min: 0, max: 4, step: .01, value: state.r, format: v => v.toFixed(2), play: 14,
      oninput: v => { state.r = v; picks.select(''); xs = orbit(state.r, state.x0, steps); state.end = ending(state.r, state.x0); state.t = steps; report(); fig.redraw(); }});
    picks = choice(controls, [[2.8, '2.8'], [3.2, '3.2'], [3.5, '3.5'], [3.9, '3.9']], state.r, v => { state.r = Number(v); rSlider.setValue(state.r); restart(); }, 'Values of r');
    outs = readout(el, [['start', 'Start <i class="k1">x</i>₀'], ['end', 'After 5,000 passes:']]);
    report();
    // drag across the picture to choose the start
    canvas.classList.add('draggable');
    const pick = e => {
      const rect = canvas.getBoundingClientRect(), side = Math.min(rect.width, rect.height), u = (e.clientX - rect.left - 32) / (side - 42);
      state.x0 = Math.min(.99, Math.max(.01, Math.round(u * 100) / 100));
      xs = orbit(state.r, state.x0, steps); state.end = ending(state.r, state.x0); state.t = steps; report(); fig.redraw();
    };
    canvas.addEventListener('pointerdown', e => { canvas.setPointerCapture(e.pointerId); pick(e); });
    canvas.addEventListener('pointermove', e => { if (canvas.hasPointerCapture(e.pointerId)) pick(e); });
  }
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) { if (o.r !== undefined) { state.r = o.r; rSlider?.setValue(o.r); picks?.select(o.r); } if (o.x0 !== undefined) state.x0 = o.x0; restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
