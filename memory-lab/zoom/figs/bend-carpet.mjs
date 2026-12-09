// Chapter 7: Mackay's carpet dichotomy (2011) — rigid tangents (containing segments) vs uniformly disconnected bent dust.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {carpet, carpetDimensions, conformalAssouad, rasterCarpet, rasterCantor, rasterProduct} from '../engine.mjs';
import {getOwnCarpet, paintRaster, thicken} from './shared.mjs';

const PRESETS = {
  shadow: {label: 'All columns used (rigid)', c: carpet(3, 4, [[0, 0], [0, 2], [1, 1], [2, 0], [2, 3]])},
  column: {label: 'Full column (rigid)', c: carpet(3, 4, [[0, 0], [0, 1], [0, 2], [0, 3], [1, 1]])},
  dust: {label: 'Uniformly disconnected (dust)', c: carpet(3, 4, [[0, 0], [0, 2], [1, 1]])}
};
const RES = 192;

// Render a dust carpet with its pieces shrunk by factor s ∈ (0.15, 1] inside each kept cell,
// visually illustrating quasisymmetric thinning toward dim_A → 0.
function rasterBentDust(c, shrink, res) {
  const grid = new Uint8Array(res * res), px = 1 / res;
  const rx = shrink / c.m, ry = shrink / c.n;
  const step = (x, y, w, h) => {
    if (w <= px && h <= px) {
      const cx = Math.min(res - 1, Math.max(0, Math.floor(x / px)));
      const cy = Math.min(res - 1, Math.max(0, res - 1 - Math.floor(y / px)));
      grid[cy * res + cx] = 1; return;
    }
    for (const [i, j] of c.cells) {
      const cx = x + (i + (1 - shrink) / 2) * w / c.m;
      const cy = y + (j + (1 - shrink) / 2) * h / c.n;
      step(cx, cy, w * rx, h * ry);
    }
  };
  if (c.cells.length) step(0, 0, 1, 1);
  return grid;
}

export function build(el, {preset = 'dust', bend = .55} = {}) {
  const state = {preset, bend};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const activeCarpet = () => state.preset === 'own' ? getOwnCarpet() : PRESETS[state.preset].c;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .38, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const c = activeCarpet(), d = carpetDimensions(c), conf = conformalAssouad(c);
    const isDust = conf && conf.reason === 'dust';
    const pad = 12, gap = 18;
    const size = Math.min(h - 36, Math.floor((w - 2 * pad - 2 * gap) / 3));
    const totalW = 3 * size + 2 * gap, ox = Math.round((w - totalW) / 2);

    // 1. The carpet
    const r1 = {x: ox, y: 24, size};
    paintRaster(ctx, rasterCarpet(c, 0, 0, 1, RES), RES, r1);
    ctx.strokeStyle = LINE; ctx.strokeRect(r1.x, r1.y, size, size);
    label(ctx, `1 · Carpet (dim_A = ${d.assouad.toFixed(2)})`, r1.x, 16, {colour: INK, size: 11.5, weight: 600});

    // 2. Thickest weak tangent
    const r2 = {x: ox + size + gap, y: 24, size};
    const across = rasterCantor(c.m, c.used, RES), densest = c.counts.indexOf(c.max);
    const tan = thicken(rasterProduct(across, rasterCantor(c.n, c.rows[densest], RES)), RES);
    paintRaster(ctx, tan, RES, r2, {smooth: true});
    ctx.strokeStyle = isDust ? K[2] : K[1]; ctx.lineWidth = 1.6; ctx.strokeRect(r2.x, r2.y, size, size);
    label(ctx, isDust ? '2 · Tangent: pure dust' : '2 · Tangent holds segments!', r2.x, 16, {colour: isDust ? K[2] : K[1], size: 11.5, weight: 600});

    // 3. Quasisymmetric image (bent dust or locked rigid)
    const r3 = {x: ox + 2 * (size + gap), y: 24, size};
    if (isDust) {
      const shrink = 1 - .75 * state.bend;
      const bent = rasterBentDust(c, shrink, RES);
      paintRaster(ctx, bent, RES, r3, {ink: [43, 124, 108]});
      ctx.strokeStyle = K[2]; ctx.lineWidth = 1.6; ctx.strokeRect(r3.x, r3.y, size, size);
      const effM = c.m / shrink, effN = c.n / shrink;
      const bentDim = Math.log(c.M) / Math.log(effM) + Math.log(c.max) / Math.log(effN);
      label(ctx, `3 · Bent dust (dim ${bentDim.toFixed(2)} → 0)`, r3.x, 16, {colour: K[2], size: 11.5, weight: 600});
    } else {
      paintRaster(ctx, tan, RES, r3, {smooth: true});
      ctx.fillStyle = 'rgba(255, 254, 250, .55)'; ctx.fillRect(r3.x, r3.y, size, size);
      ctx.strokeStyle = K[1]; ctx.lineWidth = 1.6; ctx.strokeRect(r3.x, r3.y, size, size);
      label(ctx, '3 · Locked by Pansu (1989)', r3.x, 16, {colour: K[1], size: 11.5, weight: 600});
      label(ctx, `dim_CA = ${d.assouad.toFixed(3)}`, r3.x + size / 2, r3.y + size / 2 - 4, {align: 'center', colour: K[1], size: 13, weight: 600});
      label(ctx, 'segments prevent thinning', r3.x + size / 2, r3.y + size / 2 + 14, {align: 'center', colour: INK, size: 11});
    }
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [
    ['shadow', 'All columns used'],
    ['column', 'Full column'],
    ['dust', 'Dust (empty col, none full)'],
    ['own', 'Your carpet (Ch 4)']
  ], state.preset, v => { state.preset = v; fig.redraw(); report(); }, 'Carpet type');
  const sB = slider(controls, {label: 'Quasisymmetric bend (dust only)', min: 0, max: 1, step: .05, value: state.bend, play: 6,
    format: v => `${Math.round(v * 100)}%`, oninput: v => { state.bend = v; fig.redraw(); report(); }});

  const outs = readout(el, [['conf', 'Conformal dim<sub>CA</sub>'], ['why', 'Reason']]);
  const report = () => {
    const c = activeCarpet(), conf = conformalAssouad(c);
    const isDust = conf && conf.reason === 'dust';
    sB.closest('.fig-slider').hidden = !isDust;
    outs.conf.textContent = conf ? conf.value.toFixed(4) : '—';
    outs.why.textContent = !conf ? 'square grid'
      : conf.reason === 'dust' ? 'uniformly disconnected dust: bending shrinks dim_A to 0'
      : conf.reason === 'shadow' ? 'every column used → horizontal segments in tangent (rigid)'
      : 'a column is full → vertical segments in tangent (rigid)';
  };
  document.addEventListener('zoomcarpet', () => { if (state.preset === 'own') { fig.redraw(); report(); } });
  report();

  return {
    set(o) {
      if (o.preset !== undefined) { state.preset = o.preset; pick.select(o.preset); }
      if (o.bend !== undefined) { state.bend = o.bend; sB.setValue(o.bend); }
      fig.redraw(); report();
    }
  };
}
