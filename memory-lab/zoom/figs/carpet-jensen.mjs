// Chapter 4: Visual proof via Jensen's inequality that dim_H < dim_B whenever carpet column counts differ.
import {canvasIn, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {carpetDimensions} from '../engine.mjs';
import {getOwnCarpet} from './shared.mjs';

export function build(el) {
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const c = getOwnCarpet(), gamma = Math.log(c.m) / Math.log(c.n);
    const active = c.counts.filter(Boolean);
    const meanN = c.N / c.M;
    const avgPow = active.reduce((s, k) => s + k ** gamma, 0) / c.M;
    const powMean = meanN ** gamma;

    const xMax = Math.max(c.n, 3.2), yMax = Math.max(2.2, xMax ** gamma + .25);
    const bx = {l: 42, r: w - 16, t: 24, b: h - 32};
    const P = axes(ctx, bx, {x0: 0, x1: xMax, y0: 0, y1: yMax});

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let t = 1; t <= c.n; t++) { ctx.beginPath(); ctx.moveTo(P.X(t), bx.t); ctx.lineTo(P.X(t), bx.b); ctx.stroke(); }
    ctx.strokeStyle = LINE;
    ctx.beginPath(); ctx.moveTo(bx.l, bx.t); ctx.lineTo(bx.l, bx.b); ctx.lineTo(bx.r, bx.b); ctx.stroke();
    for (let t = 0; t <= c.n; t++) label(ctx, String(t), P.X(t), bx.b + 14, {align: 'center', size: 11});
    for (const y of [0, 1, 2]) if (y <= yMax) label(ctx, String(y), bx.l - 6, P.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, 'cells in column (t) →', bx.r, h - 4, {align: 'right', size: 10.5});
    label(ctx, `t^γ  (γ = log ${c.m}/log ${c.n} = ${gamma.toFixed(2)})`, bx.l + 4, bx.t - 8, {colour: INK, size: 11.5, weight: 500});

    // Concave curve t^gamma
    ctx.strokeStyle = K[0]; ctx.lineWidth = 2.2; ctx.beginPath();
    for (let i = 0; i <= 120; i++) {
      const t = xMax * i / 120, y = t ** gamma;
      i ? ctx.lineTo(P.X(t), P.Y(y)) : ctx.moveTo(P.X(t), P.Y(y));
    }
    ctx.stroke();

    // Chord joining min and max column counts
    const lo = Math.min(...active), hi = Math.max(...active);
    if (hi > lo) {
      ctx.strokeStyle = 'rgba(161,76,35,.45)'; ctx.lineWidth = 1.6; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(P.X(lo), P.Y(lo ** gamma)); ctx.lineTo(P.X(hi), P.Y(hi ** gamma)); ctx.stroke();
      ctx.setLineDash([]);
    }

    // Vertical gap between (mean)^gamma (Box) and mean(N_i^gamma) (Hausdorff)
    const xm = P.X(meanN), yB = P.Y(powMean), yH = P.Y(avgPow);
    ctx.strokeStyle = K[3]; ctx.lineWidth = 2.6;
    ctx.beginPath(); ctx.moveTo(xm, yB); ctx.lineTo(xm, yH); ctx.stroke();

    // Column points on the curve
    for (const k of active) {
      ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(P.X(k), P.Y(k ** gamma), 5, 0, 7); ctx.fill();
    }
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(xm, yB, 4.5, 0, 7); ctx.fill();
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(xm, yH, 4.5, 0, 7); ctx.fill();

    label(ctx, `(N/M)^γ = ${powMean.toFixed(3)} (box)`, xm - 8, yB - 10, {align: 'right', colour: K[0], size: 11, weight: 600});
    label(ctx, `avg N_i^γ = ${avgPow.toFixed(3)} (Hausdorff)`, xm + 10, yH + 14, {colour: K[3], size: 11, weight: 600});
  });

  const outs = readout(el, [['dh', 'dim<sub>H</sub>'], ['db', 'dim<sub>B</sub>'], ['gap', 'Jensen gap']]);
  const report = () => {
    const c = getOwnCarpet(), d = carpetDimensions(c);
    outs.dh.textContent = d.hausdorff.toFixed(4);
    outs.db.textContent = d.box.toFixed(4);
    outs.gap.textContent = d.box - d.hausdorff < 1e-9 ? '0 (uniform columns)' : (d.box - d.hausdorff).toFixed(4);
  };
  document.addEventListener('zoomcarpet', () => { fig.redraw(); report(); });
  report();
  return {};
}
