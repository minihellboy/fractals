// Chapter 6: Fraser's projection surprise — a strictly separated planar self-similar set E (dim_A < 1)
// whose vertical shadow F = π(E) is the overlapping 1D set with dim_A = 1.
// Dragging a window [0, R] along the shadow sweeps its vertical preimage beam π^-1([0, R]) across both left squares.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {rasterPlanarLift, rasterOverlap, similarityDimension} from '../engine.mjs';
import {paintRaster} from './shared.mjs';

const PRESETS = {
  wide: {label: '⅓, ¼, ¼ (dim 0.857 → 1)', ratios: [1 / 3, 1 / 4, 1 / 4]},
  thin: {label: '⅙, ⅐, ⅐ (dim 0.580 → 1)', ratios: [1 / 6, 1 / 7, 1 / 7]}
};
const CACHE = new Map();
const getPlanar = key => {
  if (!CACHE.has(key)) {
    const [a, b, g] = PRESETS[key].ratios;
    const grid = rasterPlanarLift(a, b, g, 256);
    // Slightly dilate 1-pixel dust points so the separated pieces read crisply at every width
    const bold = grid.slice();
    for (let y = 0; y < 255; y++) for (let x = 0; x < 255; x++) {
      if (grid[y * 256 + x]) { bold[y * 256 + x + 1] = 1; bold[(y + 1) * 256 + x] = 1; }
    }
    CACHE.set(key, {
      grid: bold,
      shadow: rasterOverlap(a, b, g, 0, 256),
      dim: similarityDimension([a, b, g])
    });
  }
  return CACHE.get(key);
};

export function build(el, {preset = 'wide', R = .16} = {}) {
  const state = {preset, R};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let sqRect = {x: 20, y: 24, size: 220};
  const fig = canvasIn(el.querySelector('.fig-canvas'), .86, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const [a, b, g] = PRESETS[state.preset].ratios;
    const data = getPlanar(state.preset);
    const pad = 16, shadowH = 34, gap = 30;
    const size = Math.min(w - 2 * pad, h - shadowH - gap - 42);
    sqRect = {x: Math.round((w - size) / 2), y: 24, size};
    const shY = sqRect.y + size + gap;

    label(ctx, `Separated planar set E (SSC · dim_A E = ${data.dim.toFixed(3)})`, sqRect.x, 16, {colour: INK, size: 12, weight: 600});
    paintRaster(ctx, data.grid, 256, sqRect);

    // Outline the 3 disjoint first-level squares S1, S2, S3
    const box = (x, y, s, col, tag) => {
      const rx = sqRect.x + x * size, ry = sqRect.y + (1 - y - s) * size, rs = s * size;
      ctx.strokeStyle = col; ctx.lineWidth = 1.4; ctx.setLineDash([4, 3]);
      ctx.strokeRect(rx, ry, rs, rs); ctx.setLineDash([]);
      label(ctx, tag, rx + 4, ry + 13, {colour: col, size: 11, weight: 600});
    };
    box(0, 0, a, K[0], `S₁ (α)`);
    box(0, 1 - b, b, K[2], `S₂ (β)`);
    box(1 - g, 0, g, MUTED, `S₃ (γ)`);

    // Preimage vertical beam π^-1([0, R]) cutting straight through both S1 and S2!
    const bw = Math.max(4, state.R * size);
    ctx.fillStyle = 'rgba(161, 76, 35, .15)';
    ctx.fillRect(sqRect.x, sqRect.y, bw, shY - sqRect.y + shadowH);
    ctx.strokeStyle = K[1]; ctx.lineWidth = 1.8;
    ctx.beginPath(); ctx.moveTo(sqRect.x + bw, sqRect.y); ctx.lineTo(sqRect.x + bw, shY + shadowH); ctx.stroke();
    label(ctx, 'π⁻¹([0, R]) merges S₁ & S₂', sqRect.x + bw + 6, sqRect.y + size * .52, {colour: K[1], size: 11, weight: 600});

    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(sqRect.x, sqRect.y, size, size);

    // Projection arrows
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    for (const u of [.12, .5, .88]) {
      const ax = sqRect.x + u * size;
      ctx.beginPath(); ctx.moveTo(ax, sqRect.y + size + 4); ctx.lineTo(ax, shY - 6); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(ax - 3.5, shY - 11); ctx.lineTo(ax, shY - 5); ctx.lineTo(ax + 3.5, shY - 11); ctx.stroke();
    }

    // Shadow F = π(E)
    ctx.fillStyle = PAPER; ctx.fillRect(sqRect.x, shY, size, shadowH);
    const step = size / data.shadow.length;
    ctx.fillStyle = K[0];
    for (let k = 0; k < data.shadow.length; k++) if (data.shadow[k]) ctx.fillRect(sqRect.x + k * step, shY, Math.max(1.2, step + .2), shadowH);
    ctx.strokeStyle = LINE; ctx.strokeRect(sqRect.x, shY, size, shadowH);
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2.2; ctx.strokeRect(sqRect.x, shY - 1, bw, shadowH + 2);
    label(ctx, 'Shadow F = π(E) · dim_A F = 1.000 (drag to resize [0, R])', sqRect.x, shY + shadowH + 15, {colour: K[1], size: 11.5, weight: 500});
  });

  // Drag horizontally to adjust window R
  let held = false;
  const moveR = e => {
    const r = fig.canvas.getBoundingClientRect(), u = (e.clientX - r.left - sqRect.x) / sqRect.size;
    state.R = Math.max(.03, Math.min(.45, u));
    sR.setValue(state.R); fig.redraw(); report();
  };
  fig.canvas.classList.add('draggable');
  fig.canvas.addEventListener('pointerdown', e => { held = true; fig.canvas.setPointerCapture(e.pointerId); moveR(e); });
  fig.canvas.addEventListener('pointermove', e => { if (held) moveR(e); });
  for (const t of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(t, () => { held = false; });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(PRESETS).map(([k, v]) => [k, v.label]), state.preset, v => {
    state.preset = v; fig.redraw(); report();
  }, 'Planar system');
  const sR = slider(controls, {label: 'Shadow window <i class="k2">R</i>', min: .03, max: .45, step: .01, value: state.R,
    format: v => v.toFixed(2), oninput: v => { state.R = v; fig.redraw(); report(); }});

  const outs = readout(el, [['e', 'Planar dim<sub>A</sub> <i>E</i>'], ['f', 'Shadow dim<sub>A</sub> π(<i>E</i>)'], ['jump', 'Jump under 1-Lipschitz π']]);
  const report = () => {
    const dim = getPlanar(state.preset).dim;
    outs.e.textContent = dim.toFixed(3);
    outs.f.textContent = '1.000';
    outs.jump.textContent = `+${(1 - dim).toFixed(3)}`;
  };
  report();

  return {
    set(o) {
      if (o.preset !== undefined) { state.preset = o.preset; pick.select(o.preset); }
      if (o.R !== undefined) { state.R = o.R; sR.setValue(o.R); }
      fig.redraw(); report();
    }
  };
}
