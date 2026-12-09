// Chapter 8: What snowflaking d ↦ d^ε does to a straight line — triangle buckling and recursive Koch emergence.
import {canvasIn, slider, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {snowflakeApex} from '../engine.mjs';

function bucklePath(eps, depth) {
  // For depth 1: 3-point triangle (0, 0) → (0.5, h) → (1, 0) with leg = 2^-eps.
  // For depth >= 2: classic 4-segment snowflake generator matching the apex angle!
  const {leg, height} = snowflakeApex(eps);
  if (depth === 1) return [[0, 0], [.5, height], [1, 0]];
  // 4-segment generator of side ratio r = 4^-eps (for Koch, eps = log 3 / log 4 gives r = 1/3 and height = sqrt(3)/6)
  const r = Math.max(.2501, Math.min(.46, 4 ** -eps));
  const mid = (1 - 2 * r) / 2, h = Math.sqrt(Math.max(0, r * r - mid * mid));
  let pts = [[0, 0], [1, 0]];
  for (let d = 0; d < depth; d++) {
    const next = [];
    for (let i = 0; i < pts.length - 1; i++) {
      const [ax, ay] = pts[i], [bx, by] = pts[i + 1];
      const dx = bx - ax, dy = by - ay, nx = -dy, ny = dx;
      next.push(
        [ax, ay],
        [ax + r * dx, ay + r * dy],
        [ax + .5 * dx + h * nx, ay + .5 * dy + h * ny],
        [bx - r * dx, by - r * dy]
      );
    }
    next.push(pts.at(-1));
    pts = next;
  }
  return pts;
}

export function build(el, {eps = Math.log(3) / Math.log(4), depth = 1} = {}) {
  const state = {eps, depth, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 28, bw = w - 2 * pad, baseY = Math.round(h * .8);
    const {leg, height, angleDeg} = snowflakeApex(state.eps);

    // Original flat interval (dashed)
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.6; ctx.setLineDash([5, 4]);
    ctx.beginPath(); ctx.moveTo(pad, baseY); ctx.lineTo(pad + bw, baseY); ctx.stroke();
    ctx.setLineDash([]);
    label(ctx, '0', pad, baseY + 16, {align: 'center', size: 11});
    label(ctx, '1', pad + bw, baseY + 16, {align: 'center', size: 11});
    label(ctx, 'flat distance = 1', pad + bw / 2, baseY + 16, {align: 'center', colour: MUTED, size: 11});

    const pts = bucklePath(state.eps, state.depth);
    const scaleY = Math.min(bw, (baseY - 36) / Math.max(.36, height));
    ctx.strokeStyle = state.lit === 'eps' ? K[3] : K[0];
    ctx.lineWidth = state.depth === 1 ? 2.8 : 1.9;
    ctx.lineJoin = 'round';
    ctx.beginPath();
    pts.forEach(([x, y], i) => {
      const sx = pad + x * bw, sy = baseY - y * scaleY;
      i ? ctx.lineTo(sx, sy) : ctx.moveTo(sx, sy);
    });
    ctx.stroke();

    if (state.depth === 1) {
      const mx = pad + .5 * bw, my = baseY - height * scaleY;
      // Height guide
      if (height > .01) {
        ctx.strokeStyle = 'rgba(138,79,140,.45)'; ctx.lineWidth = 1.2; ctx.setLineDash([3, 3]);
        ctx.beginPath(); ctx.moveTo(mx, baseY); ctx.lineTo(mx, my); ctx.stroke();
        ctx.setLineDash([]);
      }
      for (const [x, y, col] of [[pad, baseY, INK], [mx, my, K[3]], [pad + bw, baseY, INK]]) {
        ctx.fillStyle = col; ctx.beginPath(); ctx.arc(x, y, 5, 0, 7); ctx.fill();
      }
      label(ctx, `(½)^ε = ${leg.toFixed(3)}`, (pad + mx) / 2 - 8, (baseY + my) / 2 - 8, {align: 'right', colour: K[0], size: 11.5, weight: 600});
      label(ctx, `(½)^ε = ${leg.toFixed(3)}`, (mx + pad + bw) / 2 + 8, (baseY + my) / 2 - 8, {align: 'left', colour: K[0], size: 11.5, weight: 600});
      label(ctx, height < .005 ? 'flat: ½ + ½ = 1' : `buckled: ${(2 * leg).toFixed(3)} > 1 (angle ${Math.round(angleDeg)}°)`, mx, my - 12, {align: 'center', colour: K[3], size: 12, weight: 600});
    } else {
      label(ctx, `Recursive snowflake buckling · depth ${state.depth} · dim 1/ε = ${(1 / state.eps).toFixed(2)}`, pad, 18, {colour: INK, size: 12, weight: 600});
    }
  });

  const controls = el.querySelector('.fig-controls');
  const sE = slider(controls, {label: 'Snowflake power <i class="k4">ε</i>', min: .58, max: 1, step: .005, value: state.eps, play: 7,
    format: v => `<i>ε</i> = ${v.toFixed(3)}`, oninput: v => { state.eps = v; fig.redraw(); report(); }});
  const sD = slider(controls, {label: 'Recursion depth', min: 1, max: 5, step: 1, value: state.depth,
    format: v => v === 1 ? '1 (one triangle)' : `${v} levels`, oninput: v => { state.depth = v; fig.redraw(); report(); }});

  const outs = readout(el, [['sum', 'Two halves (½)<sup>ε</sup> + (½)<sup>ε</sup>'], ['dim', 'Snowflaked dim 1/ε']]);
  const report = () => {
    const {leg} = snowflakeApex(state.eps);
    outs.sum.textContent = `${(2 * leg).toFixed(3)} (vs base 1.000)`;
    outs.dim.textContent = (1 / state.eps).toFixed(3);
  };
  report();

  return {
    set(o) {
      if (o.eps !== undefined) { state.eps = o.eps; sE.setValue(o.eps); }
      if (o.depth !== undefined) { state.depth = o.depth; sD.setValue(o.depth); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
