// Chapter 8: Doubling vs non-doubling — covering an R-ball with R/2-balls on Line, Plane, Gasket, and n-simplex.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER, RED} from '../../article.mjs';
import {rasterCarpet} from '../engine.mjs';
import {GASKET, paintRaster} from './shared.mjs';

const GASKET_GRID = rasterCarpet(GASKET, 0, 0, 1, 128);

export function build(el, {space = 'simplex', n = 8} = {}) {
  const state = {space, n};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const cx = Math.round(w / 2), cy = Math.round(h * .53), R = Math.min(w * .34, h * .38);

    // Outer ball of radius R
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.setLineDash([5, 4]);
    ctx.beginPath(); ctx.arc(cx, cy, R, 0, 7); ctx.stroke();
    ctx.setLineDash([]);
    label(ctx, 'Ball of radius R', cx + R * .72, cy - R * .76, {colour: K[1], size: 11, weight: 600});

    const halfBall = (x, y, rad = R / 2, col = K[0]) => {
      ctx.fillStyle = col === RED ? 'rgba(180,68,54,.12)' : 'rgba(49,94,180,.12)';
      ctx.strokeStyle = col; ctx.lineWidth = 1.6;
      ctx.beginPath(); ctx.arc(x, y, rad, 0, 7); ctx.fill(); ctx.stroke();
    };

    if (state.space === 'line') {
      label(ctx, 'Line ℝ¹: 2 half-balls cover every R-ball', 14, 18, {colour: INK, size: 12, weight: 600});
      ctx.strokeStyle = INK; ctx.lineWidth = 2.5;
      ctx.beginPath(); ctx.moveTo(cx - R, cy); ctx.lineTo(cx + R, cy); ctx.stroke();
      halfBall(cx - R / 2, cy);
      halfBall(cx + R / 2, cy);
    } else if (state.space === 'square') {
      label(ctx, 'Plane ℝ²: 7 half-balls cover every R-ball', 14, 18, {colour: INK, size: 12, weight: 600});
      halfBall(cx, cy);
      for (let i = 0; i < 6; i++) {
        const ang = i * Math.PI / 3;
        halfBall(cx + .78 * R * Math.cos(ang), cy + .78 * R * Math.sin(ang));
      }
    } else if (state.space === 'gasket') {
      label(ctx, 'Sierpiński gasket: 3 half-balls cover every R-ball', 14, 18, {colour: INK, size: 12, weight: 600});
      const side = R * 1.48;
      paintRaster(ctx, GASKET_GRID, 128, {x: cx - side / 2, y: cy - side / 2, size: side});
      for (const [dx, dy] of [[-.25, .25], [.25, .25], [-.25, -.25]]) {
        halfBall(cx + dx * side, cy + dy * side, side * .36);
      }
    } else {
      label(ctx, `Equidistant ${state.n}-simplex: every pair is distance 1 apart`, 14, 18, {colour: RED, size: 12, weight: 600});
      const pts = Array.from({length: state.n}, (_, i) => {
        const a = -Math.PI / 2 + 2 * Math.PI * i / state.n;
        return [cx + .76 * R * Math.cos(a), cy + .76 * R * Math.sin(a)];
      });
      // Complete graph edges (faint) showing all pairs at distance 1
      ctx.strokeStyle = 'rgba(180,68,54,.14)'; ctx.lineWidth = 1;
      for (let i = 0; i < pts.length; i++) for (let j = i + 1; j < pts.length; j++) {
        ctx.beginPath(); ctx.moveTo(...pts[i]); ctx.lineTo(...pts[j]); ctx.stroke();
      }
      const br = Math.min(R * .3, Math.max(12, R * 1.15 / state.n));
      for (const [x, y] of pts) {
        halfBall(x, y, br, RED);
        ctx.fillStyle = RED; ctx.beginPath(); ctx.arc(x, y, 3.6, 0, 7); ctx.fill();
      }
    }
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [['line', 'Line ℝ¹'], ['square', 'Plane ℝ²'], ['gasket', 'Gasket'], ['simplex', 'n-simplex']], state.space, v => {
    state.space = v; sN.closest('.fig-slider').hidden = v !== 'simplex'; fig.redraw(); report();
  }, 'Space');
  const sN = slider(controls, {label: 'Points <i>n</i> in simplex', min: 3, max: 16, step: 1, value: state.n, play: 6,
    format: v => `<i>n</i> = ${v}`, oninput: v => { state.n = v; fig.redraw(); report(); }});
  sN.closest('.fig-slider').hidden = state.space !== 'simplex';

  const outs = readout(el, [['need', 'R/2-balls needed'], ['dim', 'Assouad / doubling status']]);
  const report = () => {
    if (state.space === 'line') { outs.need.textContent = '2'; outs.dim.textContent = 'doubling · dim_A = 1'; }
    else if (state.space === 'square') { outs.need.textContent = '7'; outs.dim.textContent = 'doubling · dim_A = 2'; }
    else if (state.space === 'gasket') { outs.need.textContent = '3'; outs.dim.textContent = 'doubling · dim_A = 1.585'; }
    else { outs.need.textContent = `${state.n} (grows without bound)`; outs.dim.textContent = 'not doubling as n → ∞ · dim_A = ∞'; }
  };
  report();

  return {
    set(o) {
      if (o.space !== undefined) { state.space = o.space; pick.select(o.space); sN.closest('.fig-slider').hidden = o.space !== 'simplex'; }
      if (o.n !== undefined) { state.n = o.n; sN.setValue(o.n); }
      fig.redraw(); report();
    }
  };
}
