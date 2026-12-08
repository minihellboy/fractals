// "Stretch and fold", the first figure: run the loop (x, y) ← (1 − a·x² + y, b·x) from one start and plot every
// state as a dot. The first passes come slowly, with arrows, so that the jumps can be followed; then the passes
// speed up to 100,000 and the cloud of dots draws the attractor. The three starts give the same picture.
import {canvasIn, animate, choice, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {HENON, orbitPoints} from '../engine-fold.mjs';

export const PASSES = 100000;
export const VIEW = {x0: -1.5, x1: 1.5, y0: -.45, y1: .45};
export const STARTS = [['0,0', '(0, 0)'], ['-1,0.4', '(−1, 0.4)'], ['0.6,-0.3', '(0.6, −0.3)']];
const SLOW = 12, SLOW_RATE = 4, FAST = 2.6;       // passes shown one by one, per second; seconds to reach PASSES
const minus = s => String(s).replace(/-/g, '−');
const fmt = n => Math.round(n).toLocaleString('en-US');

// The number of passes on the screen t seconds after the start.
export function shownAt(t) {
  if (t * SLOW_RATE <= SLOW) return Math.floor(t * SLOW_RATE);
  return Math.min(PASSES, Math.floor(SLOW * (PASSES / SLOW) ** ((t - SLOW / SLOW_RATE) / FAST)));
}

export function build(el, {start = '0,0'} = {}) {
  const state = {start, t: 0, shown: 0, drawn: 0, lit: null};
  let run = null;
  const compute = () => { run = orbitPoints('henon', HENON, state.start.split(',').map(Number), PASSES); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  // The dots go on a layer of their own, a few at a time; the frame, the arrows and the last state go on top.
  const layer = document.createElement('canvas'), lctx = layer.getContext('2d');
  let box = null, map = null;
  const paintDots = (from, to) => {
    lctx.fillStyle = K[0]; lctx.globalAlpha = .5;
    for (let n = from; n <= to; n++) lctx.fillRect(map.X(run.xs[n]) - .6, map.Y(run.ys[n]) - .6, 1.3, 1.3);
    lctx.globalAlpha = 1;
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    if (!box || layer.width !== Math.round(w * dpr) || layer.height !== Math.round(h * dpr)) {
      layer.width = Math.round(w * dpr); layer.height = Math.round(h * dpr); lctx.setTransform(dpr, 0, 0, dpr, 0, 0);
      box = {l: 40, r: w - 10, t: 10, b: h - 28}; map = axes(ctx, box, VIEW); state.drawn = 0;
    }
    const k = Math.min(run.count - 1, state.shown);
    if (k < state.drawn) { lctx.clearRect(0, 0, w, h); state.drawn = 0; }
    if (k >= SLOW && state.drawn <= k) { paintDots(state.drawn ? state.drawn + 1 : 0, k); state.drawn = k; }
    ctx.clearRect(0, 0, w, h);
    const {X, Y} = map;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.beginPath(); ctx.moveTo(X(0), box.t); ctx.lineTo(X(0), box.b); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke();
    for (const v of [-1, 0, 1]) label(ctx, minus(v), X(v), box.b + 18, {align: 'center'});
    for (const v of [-.4, 0, .4]) label(ctx, minus(v), box.l - 6, Y(v) + 4, {align: 'right'});
    label(ctx, 'x', box.r - 4, box.b + 18, {align: 'right', colour: K[0], font: SERIF, size: 15});
    label(ctx, 'y', box.l + 8, box.t + 16, {colour: K[0], font: SERIF, size: 15});
    ctx.drawImage(layer, 0, 0, w, h);
    // the first passes: numbered states joined by arrows; they fade once the cloud grows
    const fade = k < SLOW ? 1 : Math.max(0, 1 - (k - SLOW) / 400);
    if (fade > 0) {
      ctx.globalAlpha = fade;
      const last = Math.min(k, SLOW);
      for (let n = 1; n <= last; n++) {
        const ax = X(run.xs[n - 1]), ay = Y(run.ys[n - 1]), bx = X(run.xs[n]), by = Y(run.ys[n]), ang = Math.atan2(by - ay, bx - ax);
        ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(ax, ay); ctx.lineTo(bx - 7 * Math.cos(ang), by - 7 * Math.sin(ang)); ctx.stroke();
        ctx.fillStyle = MUTED; ctx.beginPath(); ctx.moveTo(bx - 5 * Math.cos(ang), by - 5 * Math.sin(ang));
        ctx.lineTo(bx - 11 * Math.cos(ang - .4), by - 11 * Math.sin(ang - .4)); ctx.lineTo(bx - 11 * Math.cos(ang + .4), by - 11 * Math.sin(ang + .4)); ctx.fill();
      }
      for (let n = 0; n <= last; n++) {
        ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(run.xs[n]), Y(run.ys[n]), 3.5, 0, 7); ctx.fill();
        if (n <= 6) label(ctx, String(n), X(run.xs[n]) + 6, Y(run.ys[n]) - 6, {colour: INK, size: 12});
      }
      ctx.globalAlpha = 1;
    }
    // the current state
    const r = state.lit === 'x' ? 8 : 5.5;
    ctx.fillStyle = K[0]; ctx.strokeStyle = '#fffefa'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(X(run.xs[k]), Y(run.ys[k]), r, 0, 7); ctx.fill(); ctx.stroke();
    if (state.lit === 'x') { ctx.strokeStyle = K[0]; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.arc(X(run.xs[k]), Y(run.ys[k]), r + 5, 0, 7); ctx.stroke(); }
  });

  const outs = readout(el, [['n', 'Passes'], ['xy', 'State (<i class="k1">x</i>, <i class="k1">y</i>)']]);
  const report = () => {
    const k = Math.min(run.count - 1, state.shown);
    outs.n.textContent = fmt(k);
    outs.xy.textContent = minus(`(${run.xs[k].toFixed(3)}, ${run.ys[k].toFixed(3)})`);
    el.dataset.state = k >= PASSES ? 'done' : 'running';
  };
  const anim = animate(el, dt => {
    state.t += dt;
    const k = shownAt(state.t);
    if (k !== state.shown) { state.shown = k; fig.redraw(); report(); }
    return state.shown < PASSES;
  });
  const restart = () => { compute(); state.t = 0; state.shown = 0; fig.redraw(); report(); anim.start(); };

  const controls = el.querySelector('.fig-controls');
  const label0 = document.createElement('span'); label0.className = 'fig-label'; label0.textContent = 'Start'; controls.append(label0);
  const picks = choice(controls, STARTS, state.start, v => { state.start = v; restart(); }, 'Start state');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  report();
  el.addEventListener('onscreen', () => { if (!state.t) anim.start(); });

  return {
    set(o) { if (o.start) { state.start = o.start; picks.select(o.start); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
