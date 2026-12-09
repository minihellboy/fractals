// Chapter 9: Exact Carnot–Carathéodory Heisenberg ball of radius ρ (width 2ρ, height ρ²/4π) beside Euclidean ball,
// paired with the log-log growth of integer Heisenberg balls (slope 4 vs ℝ³'s slope 3).
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {turnable} from '../../exhibit.mjs';
import {heisenbergBallProfile, heisenbergBalls} from '../engine.mjs';

const BALL_COUNTS = heisenbergBalls(24);
// Exact Carnot ball volume scales as ρ^4; Euclidean ball volume as (4/3)π ρ^3.

export function build(el, {rho = .8} = {}) {
  const state = {rho, lit: null};
  const view = {yaw: .4, pitch: .36};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .56, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 14, gap = 22;
    const leftW = Math.floor((w - 2 * pad - gap) * .54);
    const rightX = pad + leftW + gap;

    // ---- Left: 3D exact Carnot–Carathéodory ball of radius ρ vs Euclidean sphere of radius ρ ----
    const cx = pad + leftW / 2, cy = Math.round(h * .54), S = Math.min(leftW, h - 42) * .42;
    const cyaw = Math.cos(view.yaw), syaw = Math.sin(view.yaw);
    const cp = Math.cos(view.pitch), sp = Math.sin(view.pitch);
    const proj = (x, y, z) => {
      const xr = x * cyaw - y * syaw, yr = x * syaw + y * cyaw;
      return [cx + S * xr, cy - S * (z * cp - yr * sp)];
    };

    // Axes x, y, z
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (const seg of [[[-1.1, 0, 0], [1.1, 0, 0]], [[0, -1.1, 0], [0, 1.1, 0]], [[0, 0, -.95], [0, 0, .95]]]) {
      ctx.beginPath(); ctx.moveTo(...proj(...seg[0])); ctx.lineTo(...proj(...seg[1])); ctx.stroke();
    }
    label(ctx, 'z', ...proj(0, 0, .98), {align: 'center', colour: MUTED, size: 11});

    // Euclidean ball silhouette of radius ρ (dashed circle)
    ctx.strokeStyle = '#9aa3ac'; ctx.lineWidth = 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.arc(cx, cy, state.rho * S, 0, 7); ctx.stroke();
    ctx.setLineDash([]);

    // Exact Heisenberg ball wireframe (amplify z visually by 3x so the ρ² flattening is dramatic and readable)
    const Z_GAIN = 3.0;
    const prof = heisenbergBallProfile(state.rho, 48);
    // Latitude rings
    ctx.strokeStyle = 'rgba(49,94,180,.28)'; ctx.lineWidth = 1;
    for (let k = 4; k < prof.length; k += 6) {
      const {r, z} = prof[k];
      if (r < .02) continue;
      ctx.beginPath();
      for (let a = 0; a <= 48; a++) {
        const t = 2 * Math.PI * a / 48, [px, py] = proj(r * Math.cos(t), r * Math.sin(t), z * Z_GAIN);
        a ? ctx.lineTo(px, py) : ctx.moveTo(px, py);
      }
      ctx.stroke();
    }
    // Meridians
    ctx.strokeStyle = K[0]; ctx.lineWidth = 1.3;
    for (let m = 0; m < 8; m++) {
      const t = m * Math.PI / 4;
      ctx.beginPath();
      prof.forEach(({r, z}, i) => {
        const [px, py] = proj(r * Math.cos(t), r * Math.sin(t), z * Z_GAIN);
        i ? ctx.lineTo(px, py) : ctx.moveTo(px, py);
      });
      ctx.stroke();
    }
    // Highlight equator (radius ρ) and vertical pole height (ρ²/4π)
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2.2;
    ctx.beginPath();
    for (let a = 0; a <= 64; a++) {
      const t = 2 * Math.PI * a / 64, [px, py] = proj(state.rho * Math.cos(t), state.rho * Math.sin(t), 0);
      a ? ctx.lineTo(px, py) : ctx.moveTo(px, py);
    }
    ctx.stroke();
    const poleZ = (state.rho * state.rho / (4 * Math.PI)) * Z_GAIN;
    ctx.strokeStyle = K[3]; ctx.lineWidth = 2.4;
    ctx.beginPath(); ctx.moveTo(...proj(0, 0, -poleZ)); ctx.lineTo(...proj(0, 0, poleZ)); ctx.stroke();

    label(ctx, `Heisenberg ball B(ρ = ${state.rho.toFixed(2)})`, pad, 16, {colour: INK, size: 12, weight: 600});
    label(ctx, `width 2ρ = ${(2 * state.rho).toFixed(2)}  ·  height ∝ ρ² (×3 shown)`, pad, h - 8, {colour: MUTED, size: 10.5});

    // ---- Right: Log-log growth of integer Heisenberg balls |B(n)| vs n^4 and n^3 ----
    const pBox = {l: rightX + 38, r: w - pad, t: 28, b: h - 30};
    const P = axes(ctx, pBox, {x0: .3, x1: 1.45, y0: .8, y1: 5.5});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
    for (const tx of [.5, 1, 1.4]) label(ctx, String(Math.round(10 ** tx)), P.X(tx), pBox.b + 14, {align: 'center', size: 10});
    for (const ty of [1, 2, 3, 4, 5]) label(ctx, `10^${ty}`, pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 9.5});
    label(ctx, 'steps n (log) →', pBox.r, h - 4, {align: 'right', size: 10});
    label(ctx, 'Points in ball |B(n)|', pBox.l, 16, {colour: INK, size: 11.5, weight: 600});

    // Reference slopes 3 (ℝ³) and 4 (ℍ¹)
    ctx.save(); ctx.beginPath(); ctx.rect(pBox.l, pBox.t, pBox.r - pBox.l, pBox.b - pBox.t); ctx.clip();
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(P.X(.3), P.Y(.3 * 3 + .9)); ctx.lineTo(P.X(1.45), P.Y(1.45 * 3 + .9)); ctx.stroke();
    ctx.strokeStyle = K[3]; ctx.beginPath(); ctx.moveTo(P.X(.3), P.Y(.3 * 4 - .15)); ctx.lineTo(P.X(1.45), P.Y(1.45 * 4 - .15)); ctx.stroke();
    ctx.setLineDash([]);

    ctx.strokeStyle = K[0]; ctx.lineWidth = 2.2; ctx.beginPath();
    for (let n = 2; n <= 24; n++) {
      const x = Math.log10(n), y = Math.log10(BALL_COUNTS[n]);
      n === 2 ? ctx.moveTo(P.X(x), P.Y(y)) : ctx.lineTo(P.X(x), P.Y(y));
    }
    ctx.stroke();
    ctx.fillStyle = K[0];
    for (const n of [6, 12, 24]) {
      ctx.beginPath(); ctx.arc(P.X(Math.log10(n)), P.Y(Math.log10(BALL_COUNTS[n])), 4, 0, 7); ctx.fill();
    }
    ctx.restore();
    label(ctx, 'slope 4 (ℍ¹)', P.X(1.05), P.Y(4.7), {colour: K[3], size: 10.5, weight: 600});
    label(ctx, 'slope 3 (ℝ³)', P.X(1.02), P.Y(3.6), {colour: MUTED, size: 10.5});
  });

  fig.canvas.tabIndex = 0;
  turnable(fig.canvas, view, () => fig.redraw(), [-.4, 1.2]);

  const controls = el.querySelector('.fig-controls');
  const halveBtn = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: 'Halve ρ (÷2)'});
  halveBtn.addEventListener('click', () => {
    state.rho = state.rho <= .22 ? 1 : Number((state.rho / 2).toFixed(2));
    sR.setValue(state.rho); fig.redraw(); report();
  });
  controls.append(halveBtn);
  const sR = slider(controls, {label: 'Radius <i class="k2">ρ</i>', min: .2, max: 1, step: .02, value: state.rho, play: 6,
    format: v => `<i>ρ</i> = ${v.toFixed(2)}`, oninput: v => { state.rho = v; fig.redraw(); report(); }});

  const outs = readout(el, [['aspect', 'Vertical height ρ²/4π'], ['vol', 'Volume ratio (ρ/1)⁴'], ['doub', '|B(24)| ÷ |B(12)|']]);
  const report = () => {
    outs.aspect.textContent = (state.rho * state.rho / (4 * Math.PI)).toFixed(4);
    outs.vol.textContent = `${(state.rho ** 4 * 100).toFixed(1)}% (vs ${(state.rho ** 3 * 100).toFixed(1)}% in ℝ³)`;
    outs.doub.textContent = `${fmt(BALL_COUNTS[24])} ÷ ${fmt(BALL_COUNTS[12])} = ${(BALL_COUNTS[24] / BALL_COUNTS[12]).toFixed(1)} → 16`;
  };
  report();

  return {
    set(o) { if (o.rho !== undefined) { state.rho = o.rho; sR.setValue(o.rho); fig.redraw(); report(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
