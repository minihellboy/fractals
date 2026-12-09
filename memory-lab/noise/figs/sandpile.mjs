// "Avalanches", the first figure: a 64 × 64 pile in the critical state. The program drops one grain at a time on
// a cell chosen by a seeded generator and topples until the pile is stable. Blue shades: the heights 0 … 3. Purple:
// the cells that toppled in the last avalanches, fading. The strip under the grid shows the sizes of the last
// avalanches on a log scale. Also exports the colours and the painter of a grid, which the other figures use.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE} from '../../article.mjs';
import {SIDE, criticalPile, addGrain, dropUntil} from '../engine-sandpile.mjs';

// heights 0 … 3 as shades of the state colour (light paper; the dark theme filters canvases)
export const SHADES = [[243, 240, 228], [196, 210, 236], [127, 157, 214], [49, 94, 180]];
export const PURPLE = [138, 79, 140];
export const int = v => Math.round(v).toLocaleString('en-US');
export const minus = s => String(s).replace('-', '−');

// Paint the cells of a square window of a grid into ctx: heights as shades, `glow(i)` in 0 … 1 mixes in purple, and
// any cell with h ≥ 4 is purple. win = {x0, y0, n}: the window of n × n cells. dest = {x, y, size} in CSS pixels.
export function paintGrid(ctx, h, L, dest, {win = {x0: 0, y0: 0, n: L}, glow = null} = {}) {
  const {x0, y0, n} = win, img = new ImageData(n, n), d = img.data;
  for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
    const gx = x0 + x, gy = y0 + y, o = 4 * (y * n + x);
    let c = SHADES[0], g = 0;
    if (gx >= 0 && gy >= 0 && gx < L && gy < L) {
      const i = gy * L + gx, v = h[i];
      c = v >= 4 ? PURPLE : SHADES[v];
      g = glow ? glow(i) : 0;
    }
    d[o] = c[0] + (PURPLE[0] - c[0]) * g; d[o + 1] = c[1] + (PURPLE[1] - c[1]) * g; d[o + 2] = c[2] + (PURPLE[2] - c[2]) * g; d[o + 3] = 255;
  }
  const off = paintGrid.off || (paintGrid.off = document.createElement('canvas'));
  off.width = n; off.height = n; off.getContext('2d').putImageData(img, 0, 0);
  ctx.save(); ctx.imageSmoothingEnabled = false;
  ctx.drawImage(off, dest.x, dest.y, dest.size, dest.size);
  ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(dest.x + .5, dest.y + .5, dest.size - 1, dest.size - 1);
  ctx.restore();
}

// A small legend of the four heights, drawn at (x, y).
export function heightKey(ctx, x, y, {unstable = false} = {}) {
  const items = [...SHADES.map((c, v) => [c, String(v)]), ...(unstable ? [[PURPLE, '≥ 4']] : [])];
  let at = x;
  for (const [c, t] of items) {
    ctx.fillStyle = `rgb(${c})`; ctx.fillRect(at, y - 9, 11, 11); ctx.strokeStyle = LINE; ctx.strokeRect(at + .5, y - 8.5, 10, 10);
    label(ctx, t, at + 15, y, {colour: MUTED, size: 11.5}); at += t.length > 1 ? 44 : 30;
  }
}

const SPEEDS = [[0, '‖ Pause'], [2, '2 grains/s'], [10, '10/s'], [100, '100/s']], FADE = .7, BARS = 120;

export function build(el, {seed = 1, speed = 10} = {}) {
  const caption = el.querySelector('figcaption');
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas sandpile-grid"></div><div class="fig-canvas sandpile-strip"></div><div class="fig-controls"></div>`);
  const state = {seed, speed, lit: null, dropped: 0, last: null, largest: 0, sizes: [], acc: 0};
  let pile, random, glow = new Float32Array(SIDE * SIDE), lastCell = -1;
  const reset = () => {
    ({pile, random} = criticalPile(SIDE, state.seed));
    glow.fill(0); state.fresh = true; state.dropped = 0; state.last = null; state.largest = 0; state.sizes = []; state.acc = 0; lastCell = -1;
    el.dataset.seed = state.seed;
  };
  reset();

  const grid = canvasIn(el.querySelector('.sandpile-grid'), 1, (ctx, w) => {
    ctx.clearRect(0, 0, w, w);
    const g = state.lit === 'h' ? null : i => Math.min(1, glow[i] * (state.lit === 's' ? 1.6 : 1));
    paintGrid(ctx, pile.h, SIDE, {x: 0, y: 0, size: w}, {glow: g});
    if (lastCell >= 0) {
      const c = w / SIDE, x = lastCell % SIDE, y = (lastCell - x) / SIDE;
      ctx.strokeStyle = INK; ctx.lineWidth = 1.6; ctx.beginPath(); ctx.arc((x + .5) * c, (y + .5) * c, Math.max(4, c * 1.2), 0, 7); ctx.stroke();
    }
  });
  const strip = canvasIn(el.querySelector('.sandpile-strip'), .2, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 42, r: w - 6, t: 8, b: h - 6}, top = 4.5, Y = v => box.b - Math.log10(1 + v) / top * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const e of [0, 2, 4]) { ctx.beginPath(); ctx.moveTo(box.l, Y(10 ** e - 1)); ctx.lineTo(box.r, Y(10 ** e - 1)); ctx.stroke(); label(ctx, e ? `10${e === 2 ? '²' : '⁴'}` : '0', box.l - 6, Y(10 ** e - 1) + 4, {align: 'right', size: 11}); }
    const bw = (box.r - box.l) / BARS, sizes = state.sizes;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.fillStyle = `rgb(${PURPLE})`;
    sizes.forEach((s, k) => { if (!s) return; const x = box.r - (sizes.length - k) * bw; ctx.fillRect(x + .5, Y(s), Math.max(1, bw - 1.2), box.b - Y(s)); });
    ctx.restore();
    label(ctx, 'size of each avalanche, newest on the right', box.l + 6, box.t + 11, {colour: MUTED, size: 11.5});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, SPEEDS, state.speed, v => { state.speed = Number(v); state.fresh = true; if (state.speed) run.start(); }, 'Speed');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed++; reset(); report(); run.start(); });
  controls.append(again);
  const outs = readout(el, [['n', 'Grains dropped'], ['s', 'Last avalanche, <i class="k4">s</i> ='], ['max', 'Largest so far']]);
  const report = () => {
    outs.n.textContent = int(state.dropped);
    outs.s.textContent = state.last === null ? '–' : `${int(state.last)} topplings`;
    outs.max.textContent = int(state.largest);
    el.dataset.dropped = state.dropped;
    grid.redraw(); strip.redraw();
  };
  const record = a => {
    state.dropped++; state.last = a.size; state.largest = Math.max(state.largest, a.size);
    state.sizes.push(a.size); if (state.sizes.length > BARS) state.sizes.shift();
    for (const i of a.cells) glow[i] = 1;
  };
  const drop = () => { const i = Math.floor(random() * SIDE * SIDE); lastCell = i; record(addGrain(pile, i, true)); };
  // click or tap any cell on the grid to drop one grain directly there
  const gridCanvas = el.querySelector('.sandpile-grid canvas');
  gridCanvas.style.cursor = 'crosshair';
  gridCanvas.addEventListener('pointerdown', e => {
    const r = gridCanvas.getBoundingClientRect();
    const gx = Math.max(0, Math.min(SIDE - 1, Math.floor((e.clientX - r.left) / r.width * SIDE)));
    const gy = Math.max(0, Math.min(SIDE - 1, Math.floor((e.clientY - r.top) / r.height * SIDE)));
    const i = gy * SIDE + gx;
    lastCell = i; record(addGrain(pile, i, true)); report();
  });

  const run = animate(el, dt => {
    if (!state.speed) return false;
    if (dt > 100) {   // reduced motion: drop grains until a large avalanche, and show it (once per request)
      if (!state.fresh) return false;
      state.fresh = false; glow.fill(0);
      const a = dropUntil(pile, random, 300);
      state.dropped += a.grains - 1; lastCell = a.cells[0]; record(a);
      report(); return false;
    }
    for (let i = 0; i < glow.length; i++) if (glow[i]) glow[i] = Math.max(0, glow[i] - dt / FADE);
    state.acc += dt * state.speed;
    while (state.acc >= 1) { state.acc--; drop(); }
    report();
    return true;
  });
  report();
  el.addEventListener('onscreen', () => run.start());

  if (caption) el.append(caption);
  return {
    set(o) {
      if (o.speed !== undefined) { state.speed = o.speed; picks.select(o.speed); state.fresh = true; }
      if (o.seed !== undefined) { state.seed = o.seed; reset(); }
      report(); run.start();
    },
    highlight(key) { state.lit = key; grid.redraw(); }
  };
}
