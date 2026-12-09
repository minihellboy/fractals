// Chapter 1: Interactive window-and-mesh counter for self-similar sets.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {fitLine} from '../../exhibit.mjs';
import {boxCounts} from '../../work/engine.mjs';
import {carpetDimensions, rasterCarpet} from '../engine.mjs';
import {GASKET, SIERPINSKI, DUST, paintRaster, windowExponent} from './shared.mjs';

const SETS = {
  gasket: {label: 'Gasket', formula: 'log 3 / log 2', c: GASKET},
  carpet: {label: 'Sierpiński carpet', formula: 'log 8 / log 3', c: SIERPINSKI},
  dust: {label: 'Cantor dust', formula: 'log 4 / log 3', c: DUST}
};
const RES = 256;

export function build(el, {set = 'gasket', k = 2, mesh = 4} = {}) {
  const state = {set, k, mesh, x: .2, y: .2, lit: null};
  let mapGrid = null, winGrid = null, counts = null;

  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const frame = () => {
    const R = 2 ** -state.k;
    return {R, x0: Math.max(0, Math.min(1 - R, state.x - R / 2)), y0: Math.max(0, Math.min(1 - R, state.y - R / 2))};
  };
  const snap = (x, y) => {
    let best = Infinity, at = [x, y];
    for (let r = 0; r < 128; r++) for (let c = 0; c < 128; c++) if (mapGrid[r * 128 + c]) {
      const px = (c + .5) / 128, py = 1 - (r + .5) / 128, d = (px - x) ** 2 + (py - y) ** 2;
      if (d < best) { best = d; at = [px, py]; }
    }
    [state.x, state.y] = at;
  };
  const recomputeWindow = () => {
    const {c} = SETS[state.set], {R, x0, y0} = frame();
    winGrid = rasterCarpet(c, x0, y0, R, RES);
    counts = boxCounts(winGrid, RES);
  };
  const loadSet = () => {
    mapGrid = rasterCarpet(SETS[state.set].c, 0, 0, 1, 128);
    snap(state.x, state.y);
    recomputeWindow();
  };
  loadSet();

  let mapRect = {x: 0, y: 0, size: 100};
  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 12, gap = 16;
    const mainSize = Math.min(h - 2 * pad - 18, Math.floor((w - 2 * pad - gap) * .56));
    const mainRect = {x: pad, y: pad + 18, size: mainSize};
    const rightX = mainRect.x + mainSize + gap, rightW = w - rightX - pad;
    const mapSize = Math.min(rightW, Math.floor((h - 2 * pad - 34) * .5));
    mapRect = {x: rightX + Math.floor((rightW - mapSize) / 2), y: pad + 18, size: mapSize};

    // Left: enlarged window with mesh overlay
    const meshPx = RES / 2 ** state.mesh;
    const gridAlpha = state.lit === 'r' ? .65 : .3;
    paintRaster(ctx, winGrid, RES, mainRect, {mesh: meshPx, gridAlpha});
    ctx.strokeStyle = state.lit === 'R' ? K[1] : LINE;
    ctx.lineWidth = state.lit === 'R' ? 3 : 1.2;
    ctx.strokeRect(mainRect.x, mainRect.y, mainRect.size, mainRect.size);
    label(ctx, `Window enlarged · R = ${state.k ? `1/${2 ** state.k}` : '1'}, r = R/${2 ** state.mesh}`, mainRect.x, pad + 11, {colour: state.lit === 'R' ? K[1] : INK, size: 12, weight: 500});

    // Top-right: whole-set map with draggable ochre window
    paintRaster(ctx, mapGrid, 128, mapRect);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(mapRect.x, mapRect.y, mapRect.size, mapRect.size);
    const {R, x0, y0} = frame();
    const wx = mapRect.x + x0 * mapRect.size, side = Math.max(6, R * mapRect.size);
    const wy = mapRect.y + (1 - y0 - R) * mapRect.size - Math.max(0, side - R * mapRect.size);
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'R' ? 3 : 2;
    ctx.strokeRect(wx, wy, side, side);
    label(ctx, 'Map (drag window)', mapRect.x, pad + 11, {colour: MUTED, size: 11.5});

    // Bottom-right: log N vs log(R/r)
    const plotTop = mapRect.y + mapRect.size + 24;
    const box = {l: rightX + 34, r: w - pad - 6, t: plotTop, b: h - 24};
    if (box.b - box.t > 46 && box.r - box.l > 60) {
      const pts = counts.filter(n => n.size >= 4 && n.size <= 128 && n.count > 0)
        .map(n => ({x: Math.log10(RES / n.size), y: Math.log10(n.count), size: n.size}));
      const used = pts.filter(p => p.size >= 4 && p.size <= 64);
      const fit = used.length >= 3 ? fitLine(used) : null;
      const yMax = Math.max(2.2, ...pts.map(p => p.y)) + .25;
      const P = axes(ctx, box, {x0: 0, x1: 2.0, y0: 0, y1: yMax});
      ctx.strokeStyle = LINE; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(box.l, box.t); ctx.lineTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke();
      for (const tx of [0, 1, 2]) label(ctx, String(tx), P.X(tx), box.b + 13, {align: 'center', size: 10.5});
      for (const ty of [0, 1, 2]) if (ty <= yMax) label(ctx, String(ty), box.l - 5, P.Y(ty) + 3, {align: 'right', size: 10.5});
      label(ctx, 'log(R/r)', box.r, box.b + 13, {align: 'right', size: 10.5});
      label(ctx, 'log N', box.l + 4, box.t + 8, {size: 10.5, colour: state.lit === 'N' ? K[2] : MUTED});
      if (fit) {
        ctx.strokeStyle = state.lit === 's' ? K[3] : K[0]; ctx.lineWidth = state.lit === 's' ? 2.6 : 1.5;
        ctx.beginPath(); ctx.moveTo(P.X(.2), P.Y(fit.slope * .2 + fit.intercept));
        ctx.lineTo(P.X(1.9), P.Y(fit.slope * 1.9 + fit.intercept)); ctx.stroke();
      }
      for (const p of pts) {
        const cur = p.size === meshPx;
        ctx.fillStyle = cur ? K[1] : K[2];
        ctx.beginPath(); ctx.arc(P.X(p.x), P.Y(p.y), cur ? 4.5 : 3, 0, 7); ctx.fill();
      }
    }
  });

  fig.canvas.tabIndex = 0;
  fig.canvas.setAttribute('aria-label', 'Enlarged window with mesh on the left, interactive whole-set map on the top right, log-log slope plot on the bottom right');
  const place = e => {
    const r = fig.canvas.getBoundingClientRect();
    const cx = e.clientX - r.left, cy = e.clientY - r.top;
    if (cx < mapRect.x - 10 || cx > mapRect.x + mapRect.size + 10 || cy < mapRect.y - 10 || cy > mapRect.y + mapRect.size + 10) return false;
    const nx = Math.max(0, Math.min(1, (cx - mapRect.x) / mapRect.size));
    const ny = Math.max(0, Math.min(1, 1 - (cy - mapRect.y) / mapRect.size));
    snap(nx, ny); recomputeWindow(); fig.redraw(); report();
    return true;
  };
  let held = false;
  fig.canvas.addEventListener('pointerdown', e => { if (place(e)) { held = true; fig.canvas.setPointerCapture(e.pointerId); } });
  fig.canvas.addEventListener('pointermove', e => { if (held) place(e); });
  for (const t of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(t, () => { held = false; });
  fig.canvas.addEventListener('keydown', e => {
    const step = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]}[e.key];
    if (!step) return;
    e.preventDefault(); const {R} = frame();
    snap(state.x + step[0] * R / 3, state.y + step[1] * R / 3);
    recomputeWindow(); fig.redraw(); report();
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(SETS).map(([id, v]) => [id, v.label]), state.set, v => {
    state.set = v; loadSet(); fig.redraw(); report();
  }, 'Set under the microscope');
  const sWin = slider(controls, {label: 'Window <i class="k2">R</i>', min: 0, max: 6, step: 1, value: state.k, play: 6,
    format: v => v ? `1/${2 ** v} of the set` : 'the whole set',
    oninput: v => { state.k = v; recomputeWindow(); fig.redraw(); report(); }});
  const sMesh = slider(controls, {label: 'Mesh <i class="k1">r</i>', min: 1, max: 6, step: 1, value: state.mesh,
    format: v => `<i>R</i>/${2 ** v}`,
    oninput: v => { state.mesh = v; fig.redraw(); report(); }});

  const outs = readout(el, [['n', 'Mesh squares hit, <i class="k3">N</i>'], ['fit', 'Fitted slope'], ['exact', 'Exact dim<sub>A</sub>']]);
  const report = () => {
    const meshPx = RES / 2 ** state.mesh;
    const here = counts.find(n => n.size === meshPx);
    outs.n.textContent = fmt(here ? here.count : 0);
    outs.fit.textContent = windowExponent(counts).toFixed(2);
    const s = SETS[state.set];
    outs.exact.textContent = `${carpetDimensions(s.c).assouad.toFixed(3)} (${s.formula})`;
  };
  report();

  return {
    set(o) {
      let reload = false;
      if (o.set !== undefined && o.set !== state.set) { state.set = o.set; pick.select(o.set); reload = true; }
      if (o.k !== undefined) { state.k = o.k; sWin.setValue(o.k); }
      if (o.mesh !== undefined) { state.mesh = o.mesh; sMesh.setValue(o.mesh); }
      if (reload) loadSet(); else recomputeWindow();
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
