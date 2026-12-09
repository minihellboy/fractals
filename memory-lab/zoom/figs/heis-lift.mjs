// Chapter 9: Interactive 3D horizontal lift in the Heisenberg group paired with a 2D shadow drawing pad.
import {canvasIn, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {turnable} from '../../exhibit.mjs';
import {lift, pathLength, verticalDistance} from '../engine.mjs';
import {minus} from './shared.mjs';

const turn = (n, f) => Array.from({length: n + 1}, (_, k) => f(2 * Math.PI * k / n));
const along = (a, b) => Array.from({length: 40}, (_, k) => [a[0] + (b[0] - a[0]) * k / 40, a[1] + (b[1] - a[1]) * k / 40]);
const SIDE = 1.4;
const PRESETS = {
  circle: {label: 'Circle', path: turn(240, t => [.8 * (Math.cos(t) - 1), .8 * Math.sin(t)])},
  turns: {label: 'Three turns', path: turn(720, t => [.6 * (Math.cos(3 * t) - 1), .6 * Math.sin(3 * t)])},
  eight: {label: 'Figure eight', path: turn(360, t => [1.3 * Math.sin(t), .8 * Math.sin(2 * t)])},
  square: {label: 'Square', path: [...along([0, 0], [SIDE, 0]), ...along([SIDE, 0], [SIDE, SIDE]), ...along([SIDE, SIDE], [0, SIDE]), ...along([0, SIDE], [0, 0]), [0, 0]].map(([x, y]) => [x - SIDE / 2, y - SIDE / 2])}
};

export function build(el, {preset = 'circle'} = {}) {
  const state = {preset, path: PRESETS[preset].path, lit: null};
  const view = {yaw: .55, pitch: 1.05};

  el.insertAdjacentHTML('afterbegin', `
    <div class="heis-grid">
      <div class="fig-canvas heis-3d"></div>
      <div class="heis-pad-box">
        <p class="heis-pad-label">Draw a shadow path in the plane:</p>
        <div class="fig-canvas heis-pad"></div>
      </div>
    </div>
    <div class="fig-controls"></div>
  `);

  const fig3d = canvasIn(el.querySelector('.heis-3d'), .66, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const {path} = state, heights = lift(path);
    const minH = Math.min(...heights), maxH = Math.max(...heights), span = maxH - minH, mid = (maxH + minH) / 2;
    const cy = Math.cos(view.yaw), sy = Math.sin(view.yaw), cp = Math.cos(view.pitch), sp = Math.sin(view.pitch);
    const S = Math.min(w, h) / (4.4 + Math.max(0, span - 2.1) * 1.15);
    const project = (x, y, z) => {
      const xr = x * cy - y * sy, yr = x * sy + y * cy;
      return [w / 2 + S * xr, h * .52 - S * ((z - mid) * sp - yr * cp)];
    };
    const stroke = (pts, col, lw, dash = []) => {
      ctx.strokeStyle = col; ctx.lineWidth = lw; ctx.setLineDash(dash); ctx.lineJoin = ctx.lineCap = 'round';
      ctx.beginPath(); pts.forEach(([x, y], i) => i ? ctx.lineTo(x, y) : ctx.moveTo(x, y)); ctx.stroke(); ctx.setLineDash([]);
    };

    for (let k = -4; k <= 4; k++) {
      stroke([project(k / 2, -2, 0), project(k / 2, 2, 0)], k ? '#ecebe4' : LINE, 1);
      stroke([project(-2, k / 2, 0), project(2, k / 2, 0)], k ? '#ecebe4' : LINE, 1);
    }
    stroke(path.map(([x, y]) => project(x, y, 0)), '#8d969f', 1.6);
    const every = Math.max(1, Math.round(path.length / 36));
    for (let k = 0; k < path.length; k += every) {
      stroke([project(path[k][0], path[k][1], 0), project(path[k][0], path[k][1], heights[k])], 'rgba(49,94,180,.16)', 1);
    }
    stroke(path.map(([x, y], k) => project(x, y, heights[k])), K[0], 2.5);
    const end = path.at(-1), tall = heights.at(-1);
    stroke([project(end[0], end[1], 0), project(end[0], end[1], tall)], K[1], state.lit === 'z' ? 3 : 1.8, [5, 4]);
    for (const [p, col] of [[project(path[0][0], path[0][1], 0), INK], [project(end[0], end[1], tall), K[1]]]) {
      ctx.fillStyle = col; ctx.beginPath(); ctx.arc(p[0], p[1], 5, 0, 7); ctx.fill();
    }
    label(ctx, 'Drag to rotate 3D lift', 10, 16, {colour: MUTED, size: 11});
  });

  const figPad = canvasIn(el.querySelector('.heis-pad'), 1, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const unit = w / 4, px = ([x, y]) => [w / 2 + x * unit, h / 2 - y * unit];
    for (let k = -4; k <= 4; k++) {
      ctx.strokeStyle = k ? '#ecebe4' : LINE; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(w / 2 + k * unit / 2, 0); ctx.lineTo(w / 2 + k * unit / 2, h);
      ctx.moveTo(0, h / 2 + k * unit / 2); ctx.lineTo(w, h / 2 + k * unit / 2); ctx.stroke();
    }
    ctx.strokeStyle = K[0]; ctx.lineWidth = 2; ctx.lineJoin = 'round';
    ctx.beginPath(); state.path.forEach((p, i) => { const [x, y] = px(p); i ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }); ctx.stroke();
    for (const [p, col] of [[state.path[0], INK], [state.path.at(-1), K[1]]]) {
      const [x, y] = px(p); ctx.fillStyle = col; ctx.beginPath(); ctx.arc(x, y, 4.5, 0, 7); ctx.fill();
    }
  });

  fig3d.canvas.tabIndex = 0;
  fig3d.canvas.style.cursor = 'grab';
  turnable(fig3d.canvas, view, () => fig3d.redraw(), [.25, 1.45]);

  figPad.canvas.style.cursor = 'crosshair';
  figPad.canvas.style.touchAction = 'none';
  let drawing = false;
  const toPt = e => {
    const r = figPad.canvas.getBoundingClientRect();
    return [((e.clientX - r.left) / r.width - .5) * 4, (.5 - (e.clientY - r.top) / r.height) * 4];
  };
  figPad.canvas.addEventListener('pointerdown', e => {
    drawing = true; figPad.canvas.setPointerCapture(e.pointerId);
    state.preset = null; pick.select(''); state.path = [toPt(e)];
    fig3d.redraw(); figPad.redraw(); report();
  });
  figPad.canvas.addEventListener('pointermove', e => {
    if (!drawing) return;
    const p = toPt(e), last = state.path.at(-1);
    if (Math.hypot(p[0] - last[0], p[1] - last[1]) > .03) {
      state.path.push(p); fig3d.redraw(); figPad.redraw(); report();
    }
  });
  for (const t of ['pointerup', 'pointercancel']) figPad.canvas.addEventListener(t, () => { drawing = false; });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(PRESETS).map(([k, v]) => [k, v.label]), state.preset, v => {
    state.preset = v; state.path = PRESETS[v].path; fig3d.redraw(); figPad.redraw(); report();
  }, 'Preset path');

  const outs = readout(el, [['len', 'Path length'], ['height', 'Height gained = area swept'], ['short', 'Shortest path to that height']]);
  const report = () => {
    const heights = lift(state.path), tall = heights.at(-1), len = pathLength(state.path);
    const end = state.path.at(-1), closed = len > .5 && Math.hypot(end[0] - state.path[0][0], end[1] - state.path[0][1]) < .15;
    outs.len.textContent = len.toFixed(2);
    outs.height.textContent = minus(tall.toFixed(2));
    outs.short.textContent = !closed ? 'close the loop to compare' : Math.abs(tall) < .01 ? '0 (areas cancel)' : `2√(πh) = ${verticalDistance(tall).toFixed(2)}`;
  };
  report();

  return {
    set(o) {
      if (o.preset && PRESETS[o.preset]) {
        state.preset = o.preset; state.path = PRESETS[o.preset].path; pick.select(o.preset);
        fig3d.redraw(); figPad.redraw(); report();
      }
    },
    highlight(key) { state.lit = key; fig3d.redraw(); }
  };
}
