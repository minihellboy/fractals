// "Zoom into a random path": the same in two dimensions. Left: a fractional Brownian surface made by spectral
// synthesis (spectralField of /work/, cut out of a field twice as wide, every second point), seen from above with
// light from the upper left; darker blue is higher. Purple: the cut. Right: the heights along the cut, a path (blue).
import {canvasIn, slider, readout, label, K, PAPER} from '../../article.mjs';
import {estimateHurst, fieldHurst, FIELD_LAGS, pathDimension, surfaceDimension, surface} from '../engine-hurst.mjs';
import {drawPath, range, box, newSample} from './hurst.mjs';


const hex = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16));

export function build(el, {H = .7, row = .5, seed = 5} = {}) {
  const state = {H, row, seed, lit: null, pending: false};
  el.insertAdjacentHTML('afterbegin', `<div class="hurst-surface"><div class="fig-canvas" data-panel="map"></div><div class="fig-canvas" data-panel="profile"></div></div><div class="fig-controls"></div>`);
  const image = document.createElement('canvas');
  const compute = () => {
    const {heights, size} = surface(state.H, state.seed);
    state.heights = heights; state.size = size;
    // shaded relief: colour from paper to blue by height, brightness from the slope towards the light
    image.width = image.height = size;
    const ictx = image.getContext('2d'), data = ictx.createImageData(size, size), [pr, pg, pb] = hex(PAPER), [br, bg, bb] = hex(K[0]);
    for (let y = 0; y < size; y++) for (let x = 0; x < size; x++) {
      const h = heights[y * size + x], gx = heights[y * size + Math.min(size - 1, x + 1)] - heights[y * size + Math.max(0, x - 1)], gy = heights[Math.min(size - 1, y + 1) * size + x] - heights[Math.max(0, y - 1) * size + x];
      const shade = Math.max(.9, Math.min(1.06, 1 - 1.2 * (gx + gy))), t = .04 + .96 * h ** 1.3, i = 4 * (y * size + x);
      data.data[i] = Math.min(255, (pr + (br - pr) * t) * shade); data.data[i + 1] = Math.min(255, (pg + (bg - pg) * t) * shade); data.data[i + 2] = Math.min(255, (pb + (bb - pb) * t) * shade); data.data[i + 3] = 255;
    }
    ictx.putImageData(data, 0, 0);
  };
  compute();
  const cutRow = () => Math.round(state.row * (state.size - 1));
  const profile = () => state.heights.subarray(cutRow() * state.size, cutRow() * state.size + state.size);

  const map = canvasIn(el.querySelector('[data-panel=map]'), 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 1, r: w - 1, t: 1, b: h - 1};
    ctx.imageSmoothingEnabled = true; ctx.drawImage(image, b.l, b.t, b.r - b.l, b.b - b.t);
    const py = b.t + (cutRow() + .5) / state.size * (b.b - b.t);
    ctx.strokeStyle = PAPER; ctx.lineWidth = state.lit === 'cut' ? 7 : 6; ctx.beginPath(); ctx.moveTo(b.l, py); ctx.lineTo(b.r, py); ctx.stroke();
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'cut' ? 4 : 3; ctx.beginPath(); ctx.moveTo(b.l, py); ctx.lineTo(b.r, py); ctx.stroke();
    box(ctx, b);
  });
  const prof = canvasIn(el.querySelector('[data-panel=profile]'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 8, r: w - 8, t: 26, b: h - 8}, ys = profile(), n = ys.length - 1;
    box(ctx, b);
    ctx.fillStyle = K[3]; ctx.fillRect(b.l + 1, b.b - 3, b.r - b.l - 1, 2);
    drawPath(ctx, ys, i => b.l + i / n * (b.r - b.l), v => b.b - 10 - v * (b.b - b.t - 16), {width: state.lit === 'B' ? 2.6 : 1.7});
    label(ctx, 'heights along the cut: a path', b.l, 16, {colour: K[0], weight: 500});
  });
  el.querySelector('[data-panel=map] canvas').classList.add('draggable');

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['line', '<i class="k3">Ĥ</i> of this cut'], ['all', '<i class="k3">Ĥ</i> of all rows'], ['dims', 'Dimensions 2 − <i>H</i>, 3 − <i>H</i>']]);
  const report = () => {
    outs.line.textContent = estimateHurst(profile(), FIELD_LAGS).H.toFixed(2);
    outs.all.textContent = fieldHurst(state.heights, state.size).toFixed(2);
    outs.dims.textContent = `${pathDimension(state.H).toFixed(2)}, ${surfaceDimension(state.H).toFixed(2)}`;
    el.dataset.seed = state.seed;
  };
  const redraw = () => { map.redraw(); prof.redraw(); };
  const update = () => { compute(); report(); redraw(); };
  // a new surface takes some tens of milliseconds: make at most one per frame while the slider moves
  const later = () => { if (state.pending) return; state.pending = true; requestAnimationFrame(() => { state.pending = false; update(); }); };
  const hSlider = slider(controls, {label: 'Hurst exponent <i class="k2">H</i>', min: .2, max: .9, step: .05, value: state.H, format: v => v.toFixed(2),
    oninput: v => { state.H = Math.round(v * 100) / 100; later(); }});
  const rSlider = slider(controls, {label: 'Position of the <span class="k4">cut</span>', min: 0, max: 1, step: .01, value: state.row, format: v => `${Math.round(v * 100)} %`,
    oninput: v => { state.row = v; report(); redraw(); }});
  newSample(controls, () => { state.seed += 1; update(); });

  const canvas = el.querySelector('[data-panel=map] canvas');
  const move = e => { const r = canvas.getBoundingClientRect(); state.row = Math.round(Math.max(0, Math.min(1, (e.clientY - r.top) / r.height)) * 100) / 100; rSlider.setValue(state.row); report(); redraw(); };
  canvas.addEventListener('pointerdown', e => { canvas.setPointerCapture(e.pointerId); move(e); });
  canvas.addEventListener('pointermove', e => { if (canvas.hasPointerCapture(e.pointerId)) move(e); });
  report();

  return {
    set(o) {
      if (o.H !== undefined) { state.H = o.H; hSlider.setValue(o.H); }
      if (o.row !== undefined) { state.row = o.row; rSlider.setValue(o.row); }
      if (o.seed !== undefined) state.seed = o.seed;
      update();
    },
    highlight(key) { state.lit = key; redraw(); }
  };
}
