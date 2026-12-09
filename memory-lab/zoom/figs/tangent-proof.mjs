// Chapter 3: The Furstenberg / Käenmäki-Ojala-Rossi proof as a two-panel interactive stepper.
// Left: most crowded dyadic square at relative depth n, and (log2 D_n)/n settling toward dim_A.
// Right: uniform mass on the current square; over-heavy subsquares (mass > side^s) glow red;
// click "Zoom into heavy subsquare" to re-center and renormalize until Frostman-balanced.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER, RED} from '../../article.mjs';
import {carpetDimensions, rasterCarpet, dyadicCrowding, frostmanCheck} from '../engine.mjs';
import {MCMULLEN, paintRaster} from './shared.mjs';

const CROWD_RES = 128;
const WHOLE_GRID = rasterCarpet(MCMULLEN, 0, 0, 1, CROWD_RES);
// Combine the whole carpet with a deep window at the thickest corner (0, 0) so D_n reflects the true
// supremum across all scales, descending monotonically from above toward dim_A (Fekete's lemma).
const CORNER_GRID = rasterCarpet(MCMULLEN, 0, 0, 3 ** -6, CROWD_RES);
const CROWD = (() => {
  const a = dyadicCrowding(WHOLE_GRID, CROWD_RES), b = dyadicCrowding(CORNER_GRID, CROWD_RES);
  return a.map((row, i) => {
    const bestDn = Math.max(row.Dn, b[i].Dn);
    return {...row, Dn: bestDn, ratio: bestDn > 0 ? Math.log2(bestDn) / row.n : 0};
  });
})();
const DIM_A = carpetDimensions(MCMULLEN).assouad;
const MASS_RES = 64;

export function build(el, {s = 1.35, n = 4} = {}) {
  const state = {s, n, x0: 0, y0: 0, size: 1, steps: 0, lit: null};
  let massGrid = null, check = null;

  const evalMass = () => {
    massGrid = rasterCarpet(MCMULLEN, state.x0, state.y0, state.size, MASS_RES);
    check = frostmanCheck(massGrid, MASS_RES, state.s);
  };
  evalMass();

  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .44, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 14, gap = 22, half = Math.floor((w - 2 * pad - gap) / 2);

    // ---- Left panel: Fekete submultiplicativity & most crowded square ----
    const topH = Math.min(Math.floor(half * .54), Math.floor(h * .52));
    const sqSize = Math.min(topH, Math.floor(half * .46));
    const sqRect = {x: pad, y: 24, size: sqSize};
    label(ctx, '1 · Most crowded dyadic square (Dₙ)', pad, 16, {colour: INK, size: 12, weight: 600});
    paintRaster(ctx, WHOLE_GRID, CROWD_RES, sqRect);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(sqRect.x, sqRect.y, sqRect.size, sqRect.size);

    const row = CROWD[Math.min(CROWD.length - 1, Math.max(0, state.n - 1))];
    if (row) {
      const pSide = 1 << row.parentDepth;
      const sx = sqRect.x + (row.ix / pSide) * sqRect.size;
      const sy = sqRect.y + (row.iy / pSide) * sqRect.size;
      const sw = sqRect.size / pSide;
      ctx.strokeStyle = K[1]; ctx.lineWidth = 2.2;
      ctx.strokeRect(sx, sy, sw, sw);
      const tx = sqRect.x + sqSize + 12;
      label(ctx, `depth n = ${row.n}`, tx, sqRect.y + 18, {colour: INK, size: 12, weight: 500});
      label(ctx, `Dₙ = ${row.Dn}`, tx, sqRect.y + 36, {colour: K[0], size: 12, weight: 600});
      label(ctx, `(log₂ Dₙ)/n = ${row.ratio.toFixed(3)}`, tx, sqRect.y + 54, {colour: K[0], size: 11.5});
      label(ctx, `dim_A = ${DIM_A.toFixed(3)}`, tx, sqRect.y + 72, {colour: K[3], size: 11.5});
    }

    // Bottom-left: Fekete convergence curve (log2 D_n)/n
    const pBox = {l: pad + 34, r: pad + half - 6, t: sqRect.y + sqSize + 22, b: h - 24};
    if (pBox.b - pBox.t > 38) {
      const P = axes(ctx, pBox, {x0: 1, x1: CROWD.length, y0: 1.2, y1: 2.05});
      ctx.strokeStyle = LINE; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
      for (const ty of [1.4, 1.6, 1.8, 2.0]) {
        ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(pBox.l, P.Y(ty)); ctx.lineTo(pBox.r, P.Y(ty)); ctx.stroke();
        label(ctx, ty.toFixed(1), pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 10});
      }
      for (let i = 1; i <= CROWD.length; i++) label(ctx, String(i), P.X(i), pBox.b + 13, {align: 'center', size: 10});
      label(ctx, 'n →', pBox.r, h - 4, {align: 'right', size: 10});
      label(ctx, '(log₂ Dₙ)/n', pBox.l + 4, pBox.t - 6, {colour: state.lit === 'Dn' ? K[0] : MUTED, size: 10.5});

      // Limit dim_A dashed line
      ctx.strokeStyle = K[3]; ctx.setLineDash([4, 3]); ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.moveTo(pBox.l, P.Y(DIM_A)); ctx.lineTo(pBox.r, P.Y(DIM_A)); ctx.stroke();
      ctx.setLineDash([]);
      label(ctx, 'dim_A', pBox.r - 2, P.Y(DIM_A) - 4, {align: 'right', colour: K[3], size: 10});

      ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'Dn' ? 3 : 2; ctx.beginPath();
      CROWD.forEach((c, i) => i ? ctx.lineTo(P.X(c.n), P.Y(c.ratio)) : ctx.moveTo(P.X(c.n), P.Y(c.ratio)));
      ctx.stroke();
      for (const c of CROWD) {
        const cur = c.n === state.n;
        ctx.fillStyle = cur ? K[1] : K[0];
        ctx.beginPath(); ctx.arc(P.X(c.n), P.Y(c.ratio), cur ? 4.5 : 3, 0, 7); ctx.fill();
      }
    }

    // ---- Right panel: Frostman mass redistribution stepper ----
    const rx = pad + half + gap;
    const mSize = Math.min(h - 42, Math.floor(half * .62));
    const mRect = {x: rx, y: 24, size: mSize};
    label(ctx, `2 · Frostman mass check (step ${state.steps}, side ${state.size >= .01 ? state.size.toFixed(3) : state.size.toExponential(1)})`, rx, 16, {colour: INK, size: 12, weight: 600});
    paintRaster(ctx, massGrid, MASS_RES, mRect);
    ctx.strokeStyle = check.balanced ? K[2] : LINE;
    ctx.lineWidth = check.balanced ? 2.4 : 1.2;
    ctx.strokeRect(mRect.x, mRect.y, mRect.size, mRect.size);

    // Highlight worst violating subsquare Q in red
    const infoX = mRect.x + mSize + 12;
    if (check.worst) {
      const q = check.worst;
      const qx = mRect.x + q.ix * q.side * mRect.size;
      const qy = mRect.y + q.iy * q.side * mRect.size;
      const qw = q.side * mRect.size;
      ctx.fillStyle = 'rgba(180, 68, 54, .22)';
      ctx.fillRect(qx, qy, qw, qw);
      ctx.strokeStyle = RED; ctx.lineWidth = 2.4;
      ctx.strokeRect(qx, qy, qw, qw);
      label(ctx, 'Over-heavy Q:', infoX, mRect.y + 18, {colour: RED, size: 12, weight: 600});
      label(ctx, `side = 2⁻${q.depth}`, infoX, mRect.y + 36, {colour: INK, size: 11.5});
      label(ctx, `μ(Q) = ${q.mass.toFixed(3)}`, infoX, mRect.y + 54, {colour: RED, size: 11.5});
      label(ctx, `limit side^s =`, infoX, mRect.y + 74, {colour: K[3], size: 11});
      label(ctx, `${q.limit.toFixed(3)}`, infoX, mRect.y + 90, {colour: K[3], size: 11.5, weight: 600});
      label(ctx, `ratio ×${q.ratio.toFixed(2)}`, infoX, mRect.y + 110, {colour: RED, size: 11.5});
    } else {
      label(ctx, 'Frostman-balanced!', infoX, mRect.y + 22, {colour: K[2], size: 12, weight: 600});
      label(ctx, 'Every subsquare obeys', infoX, mRect.y + 42, {colour: MUTED, size: 11});
      label(ctx, `μ(Q) ≤ side^${state.s.toFixed(2)}`, infoX, mRect.y + 58, {colour: K[2], size: 11.5, weight: 600});
      label(ctx, 'Limit mass gives', infoX, mRect.y + 82, {colour: MUTED, size: 11});
      label(ctx, `dim_H E ≥ ${state.s.toFixed(2)}`, infoX, mRect.y + 98, {colour: K[3], size: 12, weight: 600});
    }
  });

  const controls = el.querySelector('.fig-controls');
  const stepBtn = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: 'Zoom into heavy subsquare →'});
  const resetBtn = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: 'Reset ↻'});
  controls.append(stepBtn, resetBtn);

  const sN = slider(controls, {label: 'Depth <i>n</i>', min: 1, max: CROWD.length, step: 1, value: state.n,
    format: v => `<i>n</i> = ${v}`, oninput: v => { state.n = v; fig.redraw(); report(); }});
  const sS = slider(controls, {label: 'Target <i class="k4">s</i> &lt; dim<sub>A</sub>', min: 1.05, max: 1.55, step: .05, value: state.s,
    format: v => v.toFixed(2),
    oninput: v => { state.s = v; state.x0 = 0; state.y0 = 0; state.size = 1; state.steps = 0; evalMass(); fig.redraw(); report(); }});

  stepBtn.addEventListener('click', () => {
    if (!check.worst || state.steps >= 8) return;
    const q = check.worst;
    // Note: raster row 0 is top (y = y0 + size), so iy increases downward
    state.x0 += q.ix * q.side * state.size;
    state.y0 += (1 - (q.iy + 1) * q.side) * state.size;
    state.size *= q.side;
    state.steps++;
    evalMass(); fig.redraw(); report();
  });
  resetBtn.addEventListener('click', () => {
    state.x0 = 0; state.y0 = 0; state.size = 1; state.steps = 0;
    evalMass(); fig.redraw(); report();
  });

  const outs = readout(el, [['dn', '(log₂ <i>D<sub>n</sub></i>)/<i>n</i>'], ['status', 'Frostman search']]);
  const report = () => {
    const row = CROWD[Math.min(CROWD.length - 1, Math.max(0, state.n - 1))];
    outs.dn.textContent = row ? `${row.ratio.toFixed(3)} (D_${row.n} = ${row.Dn})` : '—';
    outs.status.textContent = check.balanced ? `balanced after ${state.steps} zoom${state.steps === 1 ? '' : 's'} (dim_H ≥ ${state.s.toFixed(2)})`
      : `step ${state.steps}: worst Q exceeds side^s by ×${check.worst.ratio.toFixed(2)}`;
    stepBtn.disabled = check.balanced;
  };
  report();

  return {
    set(o) {
      if (o.n !== undefined) { state.n = o.n; sN.setValue(o.n); }
      if (o.s !== undefined) { state.s = o.s; sS.setValue(o.s); state.x0 = 0; state.y0 = 0; state.size = 1; state.steps = 0; evalMass(); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
