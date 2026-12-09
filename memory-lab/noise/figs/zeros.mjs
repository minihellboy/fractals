// "The dust of zeros", the first figure: the program runs a walk of 2^16 steps and records each return to zero.
// Three bands, one under the other: the whole run, window 1 (1/8 of it) and window 2 (1/8 of window 1). Each band
// shows the walk (blue), scaled to its own height, and the recorded zeros as purple ticks on a strip under it.
// Each window centres on the zero nearest to its slider, so it always looks at a cluster.
// The module also exports the drawing helpers of the chapter.
import {canvasIn, animate, slider, readout, label, K, MUTED, LINE, FAINT} from '../../article.mjs';
import {walk, zeros, expectedReturns, windowAt, countIn} from '../engine-zeros.mjs';

export const L = 1 << 16, W1 = L / 8, W2 = W1 / 8, SEED = 4;
export const thousands = v => Math.round(v).toLocaleString('en-US');
export const pct = v => `${Math.round(100 * v)} %`;

// The walk s over the steps a … b (b ≤ shown) in the box {l, r, t, b}, scaled so that the largest |s| in the
// window fills half the height. Each pixel column draws the range of s over its steps, so 65,536 steps cost
// one line per pixel.
export function drawPath(ctx, s, a, b, box, {shown = Infinity, colour = K[0], width = 1.2} = {}) {
  let top = 1;
  for (let t = a; t <= b; t++) top = Math.max(top, Math.abs(s[t]));
  const mid = (box.t + box.b) / 2, k = (box.b - box.t) / 2 / top, X = t => box.l + (t - a) / (b - a) * (box.r - box.l);
  ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(box.l, mid); ctx.lineTo(box.r, mid); ctx.stroke();
  const end = Math.min(b, shown); if (end <= a) return {X, top};
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round'; ctx.beginPath();
  const cols = Math.max(1, Math.round(box.r - box.l)), per = (b - a) / cols;
  if (per <= 1) { for (let t = a; t <= end; t++) t === a ? ctx.moveTo(X(t), mid - k * s[t]) : ctx.lineTo(X(t), mid - k * s[t]); }
  else {
    for (let c = 0; c < cols; c++) {
      const t0 = Math.floor(a + c * per), t1 = Math.min(end, Math.floor(a + (c + 1) * per));
      if (t0 > end) break;
      let lo = s[t0], hi = s[t0];
      for (let t = t0; t <= t1; t++) { if (s[t] < lo) lo = s[t]; if (s[t] > hi) hi = s[t]; }
      const x = box.l + c + .5;
      c ? ctx.lineTo(x, mid - k * s[t0]) : ctx.moveTo(x, mid - k * s[t0]);
      ctx.lineTo(x, mid - k * hi); ctx.lineTo(x, mid - k * lo); ctx.lineTo(x, mid - k * s[t1]);
    }
  }
  ctx.stroke();
  return {X, top};
}

// The recorded zeros in a … b as purple ticks on a strip from y0 to y1.
export function drawTicks(ctx, z, a, b, l, r, y0, y1, {shown = Infinity, lit = false} = {}) {
  ctx.fillStyle = FAINT; ctx.fillRect(l, y0, r - l, y1 - y0);
  ctx.strokeStyle = K[3]; ctx.lineWidth = lit ? 2 : 1.2; ctx.beginPath();
  for (const t of z) { if (t < a || t > b || t > shown) continue; const x = l + (t - a) / (b - a) * (r - l); ctx.moveTo(x, y0 - (lit ? 3 : 0)); ctx.lineTo(x, y1); }
  ctx.stroke();
}

export function build(el, {seed = SEED, p = .3, q = .5} = {}) {
  const state = {seed, p, q, shown: L, lit: null, s: null, z: null, w1: null, w2: null};
  const narrow = el.clientWidth < 640;
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');

  const compute = () => { state.s = walk(L, state.seed); state.z = zeros(state.s); };
  const place = () => {
    state.w1 = windowAt(state.z, state.p * L, W1, 0, L);
    state.w2 = windowAt(state.z, state.w1.from + state.q * W1, W2, state.w1.from, state.w1.to);
  };
  compute(); place();

  let lastBoxes = [];
  const fig = canvasIn(el.querySelector('.fig-canvas'), narrow ? 1.15 : .37, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const tight = w < 640, l = tight ? 10 : 16, r = w - (tight ? 10 : 16), gap = tight ? 30 : 34, strip = 12, head = 18;
    const band = (h - 2 * gap - 10) / 3, lw = state.lit === 's' ? 2.2 : 1.2, lt = state.lit === 'zero';
    const spans = [[0, L, 'the whole run'], [state.w1.from, state.w1.to, 'window 1'], [state.w2.from, state.w2.to, 'window 2']];
    const boxes = [];
    spans.forEach(([a, b, name], i) => {
      const top = 4 + i * (band + gap), box = {l, r, t: top + head, b: top + band - strip - 4};
      boxes.push({...box, a, b, strip: box.b + 4 + strip});
      label(ctx, `${name}: steps ${thousands(a)} – ${thousands(b)}`, l, top + 12, {colour: i ? K[1] : MUTED, size: 12});
      drawPath(ctx, state.s, a, b, box, {shown: state.shown, width: lw});
      drawTicks(ctx, state.z, a, b, l, r, box.b + 4, box.b + 4 + strip, {shown: state.shown, lit: lt});
    });
    lastBoxes = boxes;
    // the windows and the lines that join each one to the band below
    ctx.strokeStyle = K[1];
    for (let i = 0; i < 2; i++) {
      const B = boxes[i], N = boxes[i + 1], x = t => B.l + (t - B.a) / (B.b - B.a) * (B.r - B.l);
      const xa = x(N.a), xb = x(N.b);
      ctx.lineWidth = state.lit === 'w' ? 2.6 : 1.5; ctx.strokeRect(xa, B.t - 2, Math.max(2, xb - xa), B.strip - B.t + 4);
      ctx.lineWidth = 1; ctx.globalAlpha = .45; ctx.beginPath();
      ctx.moveTo(xa, B.strip + 2); ctx.lineTo(N.l, N.t - head + 16); ctx.moveTo(xb, B.strip + 2); ctx.lineTo(N.r, N.t - head + 16); ctx.stroke(); ctx.globalAlpha = 1;
    }
  });

  const outs = readout(el, [['n', 'Returns recorded'], ['e', 'Expected <i>Σ u</i>(<i>m</i>)'], ['w', 'In window 1 · window 2']]);
  const report = () => {
    const upto = Math.min(L, state.shown);
    outs.n.textContent = String(countIn(state.z, 0, upto));
    outs.e.textContent = expectedReturns(L).toFixed(1);
    outs.w.textContent = `${countIn(state.z, state.w1.from, Math.min(state.w1.to, upto))} · ${countIn(state.z, state.w2.from, Math.min(state.w2.to, upto))}`;
    el.dataset.seed = state.seed;
  };
  const redraw = () => { report(); fig.redraw(); };

  const run = animate(el, dt => {
    state.shown = Math.min(L, state.shown + dt * L / 1.6);
    redraw();
    return state.shown < L;
  });
  const restart = () => { state.shown = 0; redraw(); run.start(); };

  const s1 = slider(controls, {label: '<span class="k2">Window 1</span> near step', min: 0, max: 1, step: .001, value: state.p,
    format: v => thousands(v * L), oninput: v => { state.p = v; place(); redraw(); }});
  const s2 = slider(controls, {label: '<span class="k2">Window 2</span>, place in window 1', min: 0, max: 1, step: .001, value: state.q,
    format: v => `${Math.round(v * 100)} %`, oninput: v => { state.q = v; place(); redraw(); }});
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New walk'});
  again.addEventListener('click', () => { state.seed += 1; compute(); place(); restart(); });
  controls.append(again);
  // drag directly on Band 1 or Band 2 to reposition Window 1 or Window 2
  const canvas = el.querySelector('.fig-canvas canvas');
  canvas.classList.add('draggable'); canvas.style.touchAction = 'none';
  let dragBand = -1;
  const moveBand = (e, bandIdx) => {
    const B = lastBoxes[bandIdx]; if (!B) return;
    const rect = canvas.getBoundingClientRect(), frac = Math.max(0, Math.min(1, (e.clientX - rect.left - B.l) / (B.r - B.l)));
    if (bandIdx === 0) { state.p = Math.round(frac * 1000) / 1000; s1.setValue(state.p); }
    else if (bandIdx === 1) { state.q = Math.round(frac * 1000) / 1000; s2.setValue(state.q); }
    place(); redraw();
  };
  canvas.addEventListener('pointerdown', e => {
    const rect = canvas.getBoundingClientRect(), py = e.clientY - rect.top;
    dragBand = lastBoxes.findIndex((B, i) => i < 2 && py >= B.t - 18 && py <= B.strip + 8);
    if (dragBand < 0) return;
    canvas.setPointerCapture(e.pointerId); moveBand(e, dragBand);
  });
  canvas.addEventListener('pointermove', e => { if (dragBand >= 0 && canvas.hasPointerCapture(e.pointerId)) moveBand(e, dragBand); });
  canvas.addEventListener('pointerup', () => { dragBand = -1; });
  state.shown = 0; report();
  el.addEventListener('onscreen', () => { if (!state.shown) run.start(); });

  return {
    set(o) {
      if (o.p !== undefined) { state.p = o.p; s1.setValue(o.p); }
      if (o.q !== undefined) { state.q = o.q; s2.setValue(o.q); }
      if (o.seed !== undefined && o.seed !== state.seed) { state.seed = o.seed; compute(); place(); restart(); return; }
      place(); redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
