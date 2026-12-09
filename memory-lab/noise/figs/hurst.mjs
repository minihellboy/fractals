// "Zoom into a random path": the main figure, and the drawing helpers the other figures of the chapter share.
// Left: a fractional Brownian path B_H on [0, 1] and a window of 4^−k of its length (ochre). Right: the window moved
// to start at 0 and stretched by 4^k in time and by 4^(kH) in height. It grows into place when a setting changes.
// With the Brownian rule (height × 4^(k/2)) the stretch is wrong unless H = 1/2, and the window is drawn in red.
import {canvasIn, animate, slider, choice, readout, label, K, LINE, FAINT, RED} from '../../article.mjs';
import {fractionalPath, zoomWindow, stepRatio, expectedRatio, ZOOM} from '../engine-hurst.mjs';

export const fmt = (v, d = 2) => (Math.abs(v) < .5 * 10 ** -d ? 0 : v).toFixed(d).replace('-', '−');

// Stroke a sequence ys[from … to] with x = X(i), y = Y(ys[i]). When there are more points than pixels, each pixel
// column gets one vertical stroke from its smallest to its largest value, so that no peak is lost.
export function drawPath(ctx, ys, X, Y, {from = 0, to = ys.length - 1, colour = K[0], width = 1.3} = {}) {
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round'; ctx.beginPath();
  const span = Math.abs(X(to) - X(from)), per = (to - from) / Math.max(1, span);
  if (per <= 2) {
    for (let i = from; i <= to; i++) i === from ? ctx.moveTo(X(i), Y(ys[i])) : ctx.lineTo(X(i), Y(ys[i]));
  } else {
    let i = from, first = true;
    while (i <= to) {
      const px = Math.floor(X(i)); let lo = Infinity, hi = -Infinity, j = i;
      for (; j <= to && Math.floor(X(j)) === px; j++) { lo = Math.min(lo, ys[j]); hi = Math.max(hi, ys[j]); }
      if (first) { ctx.moveTo(px + .5, Y(ys[i])); first = false; }
      ctx.lineTo(px + .5, Y(lo)); ctx.lineTo(px + .5, Y(hi)); ctx.lineTo(px + .5, Y(ys[j - 1]));
      i = j;
    }
  }
  ctx.stroke();
}
export const range = ys => { let lo = Infinity, hi = -Infinity; for (const v of ys) { if (v < lo) lo = v; if (v > hi) hi = v; } return [lo, hi]; };
export const lerp = (a, b, t) => a + (b - a) * t;
// A plain frame around a box.
export function box(ctx, b) { ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(b.l + .5, b.t + .5, b.r - b.l, b.b - b.t); }
// A "New sample" button in a row of controls.
export function newSample(parent, onclick) {
  const b = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  b.addEventListener('click', onclick); parent.append(b); return b;
}

const N = 1 << 14, TWEEN = .9;

export function build(el, {H = .7, depth = 1, rule = 'H', start = .42, seed = 1} = {}) {
  const state = {H, depth, rule, start, seed, t: 1, lit: null, path: null};
  el.insertAdjacentHTML('afterbegin', `<div class="hurst-panels"><div class="fig-canvas" data-panel="whole"></div><div class="fig-canvas" data-panel="stretched"></div></div><div class="fig-controls"></div>`);
  const compute = () => { state.path = fractionalPath(N, state.H, state.seed); };
  compute();
  const exponent = () => state.rule === 'H' ? state.H : .5;
  const zoom = () => zoomWindow(state.path, state.start * N, state.depth, exponent());
  const yRange = () => { const [lo, hi] = range(state.path), pad = (hi - lo) * .22; return [lo - pad, hi + pad]; };
  const frame = (w, h) => ({l: 10, r: w - 10, t: 26, b: h - 12});

  const whole = canvasIn(el.querySelector('[data-panel=whole]'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = frame(w, h), [y0, y1] = yRange(), z = zoom();
    const X = i => b.l + i / N * (b.r - b.l), Y = v => b.b - (v - y0) / (y1 - y0) * (b.b - b.t);
    box(ctx, b);
    // the window
    const lit = state.lit === 'window' || state.lit === 'H';
    ctx.fillStyle = K[1]; ctx.globalAlpha = lit ? .26 : .14; ctx.fillRect(X(z.start), b.t + 1, X(z.start + z.len) - X(z.start), b.b - b.t - 1); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[1]; ctx.lineWidth = lit ? 2.4 : 1.4; ctx.strokeRect(X(z.start) + .5, b.t + 1.5, X(z.start + z.len) - X(z.start), b.b - b.t - 2);
    drawPath(ctx, state.path, X, Y, {width: state.lit === 'B' ? 2.2 : 1.2});
    label(ctx, 'the whole path B', b.l, 16, {colour: K[0], weight: 500});
    label(ctx, `window: 1/${ZOOM ** state.depth} of the length`, b.r, 16, {align: 'right', colour: K[1]});
  });

  const stretched = canvasIn(el.querySelector('[data-panel=stretched]'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = frame(w, h), [y0, y1] = yRange(), z = zoom(), [lo, hi] = range(state.path), t = state.t;
    const Y = v => b.b - (v - y0) / (y1 - y0) * (b.b - b.t);
    // grey band: the height range of the whole path, for comparison
    ctx.fillStyle = FAINT; ctx.fillRect(b.l + 1, Y(hi), b.r - b.l - 1, Y(lo) - Y(hi));
    box(ctx, b);
    const time = z.time ** t, height = z.height ** t, len = z.len;
    const X = j => b.l + j * time / N * (b.r - b.l);
    // the stretched window, centred on the middle of the whole path's range (a vertical shift does not change its shape)
    const [wl, wh] = range(z.window), mid = (lo + hi) / 2 - (wl + wh) / 2 / z.height * height;
    const ys = z.window.map(v => v / z.height * height + mid);
    ctx.save(); ctx.beginPath(); ctx.rect(b.l, b.t, b.r - b.l, b.b - b.t); ctx.clip();
    const wrong = state.rule !== 'H' && Math.abs(state.H - .5) > 1e-9;
    drawPath(ctx, ys, X, Y, {to: len, colour: wrong ? RED : K[0], width: state.lit === 'B' ? 2.2 : 1.2});
    ctx.restore();
    const hf = state.rule === 'H' ? (state.depth === 1 ? '4^H' : `4^(${state.depth}H)`) : `4^(${state.depth}/2)`;
    label(ctx, t < 1 ? 'stretching …' : `the window, time × ${z.time}, height × ${hf}`, b.l, 16, {colour: wrong ? RED : K[0], weight: 500});
    label(ctx, 'grey: height range of the whole path', b.r, b.b - 6, {align: 'right', size: 11});
  });
  el.querySelector('[data-panel=whole] canvas').classList.add('draggable');

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['stretch', 'Stretch'], ['ratio', 'Step size, window ÷ whole'], ['expected', 'Expected']]);
  const report = () => {
    const z = zoom(), r = stepRatio(state.path, z.window);
    outs.stretch.textContent = `time × ${z.time}, height × ${z.height.toFixed(2)}`;
    outs.ratio.textContent = r.toFixed(2);
    outs.expected.textContent = expectedRatio(state.depth, exponent(), state.H).toFixed(2);
    el.dataset.ratio = r; el.dataset.seed = state.seed;
  };
  const redraw = () => { whole.redraw(); stretched.redraw(); };

  const run = animate(el, dt => {
    state.t = Math.min(1, state.t + dt / TWEEN);
    stretched.redraw();
    return state.t < 1;
  });
  const replay = () => { state.t = 0; report(); redraw(); run.start(); };
  const update = () => { compute(); report(); redraw(); };

  const hSlider = slider(controls, {label: 'Hurst exponent <i class="k2">H</i>', min: .1, max: .9, step: .05, value: state.H, format: v => v.toFixed(2),
    oninput: v => { state.H = Math.round(v * 100) / 100; state.t = 1; update(); }});
  const dSlider = slider(controls, {label: 'Zoom depth <i>k</i>', min: 1, max: 3, step: 1, value: state.depth, format: v => `${v} (window 1/${ZOOM ** v})`,
    oninput: v => { state.depth = v; replay(); }});
  const rules = choice(controls, [['H', 'height × 4<sup><i>kH</i></sup>'], ['half', 'height × 4<sup><i>k</i>/2</sup> (Brownian rule)']], state.rule, v => { state.rule = v; replay(); }, 'Height factor');
  newSample(controls, () => { state.seed += 1; compute(); replay(); });

  // drag across the whole path to move the window
  const canvas = el.querySelector('[data-panel=whole] canvas');
  const move = e => {
    const r = canvas.getBoundingClientRect(), f = (e.clientX - r.left - 10) / (r.width - 20), len = 1 / ZOOM ** state.depth;
    state.start = Math.max(0, Math.min(1 - len, f - len / 2)); state.t = 1; report(); redraw();
  };
  canvas.addEventListener('pointerdown', e => { canvas.setPointerCapture(e.pointerId); move(e); });
  canvas.addEventListener('pointermove', e => { if (canvas.hasPointerCapture(e.pointerId)) move(e); });

  report();
  state.t = 0;
  el.addEventListener('onscreen', () => { if (state.t < 1) run.start(); });

  return {
    set(o) {
      if (o.H !== undefined) { state.H = o.H; hSlider.setValue(o.H); }
      if (o.depth !== undefined) {
        state.depth = o.depth; dSlider.setValue(o.depth);
        if (o.rule === undefined) { state.rule = 'H'; rules.select('H'); }
      }
      if (o.rule !== undefined) { state.rule = o.rule; rules.select(o.rule); }
      if (o.seed !== undefined) state.seed = o.seed;
      if (o.start !== undefined) state.start = o.start;
      compute(); replay();
    },
    highlight(key) { state.lit = key; redraw(); }
  };
}
