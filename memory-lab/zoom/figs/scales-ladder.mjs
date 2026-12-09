// Chapter 1: Interactive dimension ladder dim_L ≤ dim_H ≤ dim_B ≤ dim_A across sets.
import {canvasIn, choice, readout, axes, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {carpetDimensions} from '../engine.mjs';
import {GASKET, MCMULLEN} from './shared.mjs';

const dG = carpetDimensions(GASKET), dM = carpetDimensions(MCMULLEN);
const PRESETS = {
  gasket: {label: 'Gasket', dims: [dG.lower, dG.hausdorff, dG.box, dG.assouad], note: 'Self-similar with open set condition: all four dimensions collapse to log 3 / log 2 ≈ 1.585.'},
  sequence: {label: '1/n', dims: [0, 0, .5, 1], note: 'Countable (dim_H = 0), half-dimensional globally (dim_B = ½), yet fills a solid line locally (dim_A = 1).'},
  mcmullen: {label: '2 × 3 carpet', dims: [dM.lower, dM.hausdorff, dM.box, dM.assouad], note: 'Uneven columns split all four strictly: 1.000 < 1.350 < 1.369 < 1.631.'},
  isolated: {label: '[0, 1] ∪ {2}', dims: [0, 1, 1, 1], note: 'One isolated point leaves dim_H, dim_B and dim_A at 1, but drops dim_L all the way to 0.'}
};
const NAMES = [
  ['dim_L', 'Lower', K[2], 'Emptiest window at any pair of scales'],
  ['dim_H', 'Hausdorff', K[0], 'Best cover mixing boxes of any sizes'],
  ['dim_B', 'Box', K[1], 'Whole set covered by one uniform mesh'],
  ['dim_A', 'Assouad', K[3], 'Most crowded window at any pair of scales']
];

export function build(el, {preset = 'mcmullen'} = {}) {
  const state = {preset, active: 3};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let hitZones = [];
  const fig = canvasIn(el.querySelector('.fig-canvas'), .44, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const p = PRESETS[state.preset];
    const bx = {l: 34, r: w - 26, t: 30, b: h - 38};
    const P = axes(ctx, bx, {x0: 0, x1: 2, y0: 0, y1: 1});
    const railY = Math.round(h * .56);

    // Axis rail [0, 2]
    ctx.strokeStyle = LINE; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(bx.l, railY); ctx.lineTo(bx.r, railY); ctx.stroke();
    for (const t of [0, .5, 1, 1.5, 2]) {
      const tx = P.X(t);
      ctx.strokeStyle = LINE; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(tx, railY - 5); ctx.lineTo(tx, railY + 5); ctx.stroke();
      label(ctx, t.toFixed(1), tx, railY + 20, {align: 'center', size: 11});
    }

    // Span bar from dim_L to dim_A
    const xL = P.X(p.dims[0]), xA = P.X(p.dims[3]);
    ctx.strokeStyle = 'rgba(49, 94, 180, .25)'; ctx.lineWidth = 8; ctx.lineCap = 'round';
    ctx.beginPath(); ctx.moveTo(xL, railY); ctx.lineTo(xA, railY); ctx.stroke();

    // Place the four dimension markers, staggering vertically when values coincide or sit close
    hitZones = [];
    const tiers = [-36, -18, 18, 36]; // above/below offsets if crowded
    p.dims.forEach((val, idx) => {
      const cx = P.X(val);
      // Check collisions with earlier markers
      let tier = idx % 2 === 0 ? -1 : 1;
      let offset = tier * (idx < 2 ? 28 : 48);
      if (Math.abs(p.dims[3] - p.dims[0]) < .05) {
        offset = [-50, -24, 24, 50][idx];
      } else {
        // Simple non-overlap vertically for close x values
        const closePrev = p.dims.slice(0, idx).filter(v => Math.abs(P.X(v) - cx) < 56).length;
        offset = (idx % 2 === 0 ? -1 : 1) * (24 + closePrev * 22);
      }
      const cy = Math.max(16, Math.min(h - 14, railY + offset));
      const [sym, , col] = NAMES[idx];
      const active = state.active === idx;

      ctx.strokeStyle = col; ctx.lineWidth = active ? 2 : 1.2;
      ctx.beginPath(); ctx.moveTo(cx, railY); ctx.lineTo(cx, cy); ctx.stroke();
      ctx.fillStyle = col;
      ctx.beginPath(); ctx.arc(cx, railY, active ? 6 : 4.5, 0, 7); ctx.fill();
      if (active) { ctx.strokeStyle = INK; ctx.lineWidth = 1.5; ctx.stroke(); }

      const align = cx < bx.l + 44 ? 'left' : cx > bx.r - 44 ? 'right' : 'center';
      label(ctx, `${sym} = ${val.toFixed(3)}`, cx, cy + (offset < 0 ? -5 : 13), {align, colour: col, size: active ? 12.5 : 11.5, weight: active ? 600 : 500});
      hitZones.push({cx, cy: railY, idx});
    });

    label(ctx, p.note, bx.l, 16, {colour: MUTED, size: 11.5});
  });

  fig.canvas.addEventListener('pointerdown', e => {
    const r = fig.canvas.getBoundingClientRect(), px = e.clientX - r.left;
    let best = Infinity, pick = state.active;
    for (const z of hitZones) { const d = Math.abs(z.cx - px); if (d < best) { best = d; pick = z.idx; } }
    state.active = pick; fig.redraw(); report();
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(PRESETS).map(([k, v]) => [k, v.label]), state.preset, v => {
    state.preset = v; fig.redraw(); report();
  }, 'Set');
  const outs = readout(el, [['dim', 'Selected'], ['meaning', 'What it measures']]);
  const report = () => {
    const p = PRESETS[state.preset], [, name, , meaning] = NAMES[state.active];
    outs.dim.textContent = `${name} = ${p.dims[state.active].toFixed(3)}`;
    outs.meaning.textContent = meaning;
  };
  report();

  return {
    set(o) {
      if (o.preset !== undefined) { state.preset = o.preset; pick.select(o.preset); }
      if (o.active !== undefined) state.active = o.active;
      fig.redraw(); report();
    }
  };
}
