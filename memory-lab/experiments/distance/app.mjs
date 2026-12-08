import {palette, followPalette} from '/experiments/palette.mjs';
import {sample, exactUnitDiskDistance, exactChebyshevDistance, sphereTrace2D} from '/julia/engine.mjs';

const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];

const canvas = $('#dist-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height;

const RULE_NAMES = {koebe: 'proved lower bound', half: '½ G/|∇G|', raw: 'G/|∇G|'};
const PRESETS = {
  dendrite: {
    name: 'Dendrite (c = i)', mode: 'julia', c: [0, 1], view: {x: 0, y: 0, s: 1.65},
    rayStart: [1.35, 0.55], rayAngle: 196,
    note: 'A tree-shaped set whose branches have zero width. Drag the divider: one test per pixel centre misses most of the branches, and the distance estimate keeps them.'
  },
  slit: {
    name: 'Interval (c = −2)', mode: 'julia', c: [-2, 0], view: {x: 0.4, y: 0, s: 2.3},
    rayStart: [2.5, 0], rayAngle: 180,
    note: 'The set is the interval [−2, 2], so the true distance is known. On the real axis right of 2, ½ G/|∇G| is too large by the factor (G/2)/tanh(G/2) > 1. The proved lower bound stays below the true distance.'
  },
  circle: {
    name: 'Unit disc (c = 0)', mode: 'julia', c: [0, 0], view: {x: 0, y: 0, s: 1.9},
    rayStart: [1.75, 0.25], rayAngle: 188,
    note: 'The set is the unit disc, and G(z) = ln|z|. Near the circle |z| = 1, the true distance divided by G/|∇G| tends to 1.'
  },
  rabbit: {
    name: 'Douady’s rabbit', mode: 'julia', c: [-0.123, 0.745], view: {x: 0, y: 0, s: 1.65},
    rayStart: [1.3, 0.6], rayAngle: 205,
    note: 'A connected set with an attracting cycle of period 3. Because the set is connected, the proved bounds hold at every point outside it.'
  },
  dust: {
    name: 'Cantor dust (c = 0.35)', mode: 'julia', c: [0.35, 0], view: {x: 0, y: 0, s: 1.55},
    rayStart: [0.02, 0.82], rayAngle: 270,
    note: 'c is outside the Mandelbrot set, so the set is a Cantor set and not connected. The gradient of G is zero at 0 and at its preimages, and G/|∇G| grows without limit near these points. The proved bounds do not apply here.'
  },
  mandel: {
    name: 'Mandelbrot set', mode: 'mandel', c: [0, 0], view: {x: -0.6, y: 0, s: 1.5},
    rayStart: [0.85, 0.55], rayAngle: 215,
    note: 'Here the pixel is c, and the derivative is taken with respect to c: dz ← 2 z dz + 1. The same bounds hold for the Mandelbrot set. The thin antenna out to c = −2 stays visible.'
  }
};

const state = {
  preset: 'dendrite', viewMode: 'split', split: 50, filterPx: 1.5, rule: 'koebe',
  rayStart: [...PRESETS.dendrite.rayStart], rayAngle: PRESETS.dendrite.rayAngle,
  maxIter: 240, probe: null
};

let field = null, fieldKey = '', minkowskiDim = null;

function parseHex(cssColor) {
  const m = /^#([0-9a-f]{6})$/i.exec(cssColor.trim());
  if (m) { const n = parseInt(m[1], 16); return [(n >> 16) & 255, (n >> 8) & 255, n & 255]; }
  const rgb = /rgb\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)/i.exec(cssColor);
  return rgb ? [+rgb[1], +rgb[2], +rgb[3]] : [45, 87, 166];
}

function viewBounds() {
  const v = PRESETS[state.preset].view, aspect = W / H;
  return {cx: v.x, cy: v.y, sx: v.s * aspect, sy: v.s, pixel: (2 * v.s) / H};
}
function toPx([x, y]) {
  const b = viewBounds();
  return [(x - b.cx) / b.sx * (W / 2) + W / 2, H / 2 - (y - b.cy) / b.sy * (H / 2)];
}
function fromPx(px, py) {
  const b = viewBounds();
  return [b.cx + (px - W / 2) / (W / 2) * b.sx, b.cy + (H / 2 - py) / (H / 2) * b.sy];
}

// Compute field grid once per preset/iteration budget (320x250 super-fast float buffer upscaled cleanly).
const GW = 320, GH = 250;
function ensureField() {
  const key = `${state.preset}|${state.maxIter}`;
  if (field && fieldKey === key) return field;
  fieldKey = key;
  const p = PRESETS[state.preset], b = viewBounds();
  const escaped = new Uint8Array(GW * GH);
  const nu = new Float32Array(GW * GH);
  const de = new Float32Array(GW * GH);
  const G = new Float32Array(GW * GH);
  let count1 = 0, count2 = 0;
  const eps1 = b.pixel * 1.5, eps2 = eps1 * 2;
  for (let j = 0; j < GH; j++) {
    const y = b.cy + (1 - 2 * (j + 0.5) / GH) * b.sy;
    for (let i = 0; i < GW; i++) {
      const x = b.cx + (2 * (i + 0.5) / GW - 1) * b.sx;
      const idx = j * GW + i;
      const s = sample([x, y], {mode: p.mode, c: p.c, d: 2, maxIter: state.maxIter});
      escaped[idx] = s.escaped ? 1 : 0;
      nu[idx] = s.nu;
      de[idx] = s.de;
      G[idx] = s.G;
      // Count only the outside: the area of {0 < d < ε} scales like ε^(2 − D) for an edge of box dimension D.
      if (s.escaped && s.de < eps1) count1++;
      if (s.escaped && s.de < eps2) count2++;
    }
  }
  // Two-width estimate: D ≈ 2 − log2(area(2ε) / area(ε)), with the distance estimate in place of the true distance.
  minkowskiDim = count1 > 20 && count2 > count1 ? Math.max(0, Math.min(2, 2 - Math.log2(count2 / count1))) : null;
  field = {escaped, nu, de, G, pixel: (2 * b.sy) / GH};
  return field;
}

const off = document.createElement('canvas'); off.width = GW; off.height = GH;
const octx = off.getContext('2d');

function draw() {
  const pal = palette();
  const paper = parseHex(pal.paper || '#faf9f6');
  const blue = parseHex(pal.blue || '#2d57a6');
  const ochre = parseHex(pal.ochre || '#a14c23');
  const f = ensureField();
  const im = octx.createImageData(GW, GH), data = im.data;
  const splitX = Math.round(state.split / 100 * GW);
  const eps = state.filterPx * f.pixel;

  for (let j = 0; j < GH; j++) {
    for (let i = 0; i < GW; i++) {
      const idx = j * GW + i, k4 = idx * 4;
      if (!f.escaped[idx]) {
        data[k4] = blue[0]; data[k4 + 1] = blue[1]; data[k4 + 2] = blue[2]; data[k4 + 3] = 255;
        continue;
      }
      const wash = 0.22 * (1 - Math.exp(-0.055 * f.nu[idx]));
      let mixT = wash;
      if (state.viewMode === 'split') {
        if (i >= splitX) {
          const t = Math.min(1, Math.max(0, f.de[idx] / eps));
          const edge = 1 - t * t * (3 - 2 * t);
          mixT = wash + (1 - wash) * edge * 0.94;
        }
      } else if (state.viewMode === 'potential') {
        const g = f.G[idx];
        const lg = g > 1e-12 ? Math.log2(g) : -40;
        const frac = Math.abs(lg - Math.round(lg));
        const contour = frac < 0.07 ? 0.55 * (1 - frac / 0.07) : 0;
        const t = Math.min(1, Math.max(0, f.de[idx] / (1.2 * f.pixel)));
        const edge = 1 - t * t * (3 - 2 * t);
        mixT = Math.min(1, wash * 0.7 + contour + (1 - wash) * edge * 0.85);
      } else {
        const t = Math.min(1, Math.max(0, f.de[idx] / (1.2 * f.pixel)));
        const edge = 1 - t * t * (3 - 2 * t);
        mixT = wash * 0.65 + (1 - wash * 0.65) * edge * 0.88;
      }
      data[k4] = Math.round(paper[0] + (blue[0] - paper[0]) * mixT);
      data[k4 + 1] = Math.round(paper[1] + (blue[1] - paper[1]) * mixT);
      data[k4 + 2] = Math.round(paper[2] + (blue[2] - paper[2]) * mixT);
      data[k4 + 3] = 255;
    }
  }
  octx.putImageData(im, 0, 0);
  ctx.imageSmoothingEnabled = true;
  ctx.drawImage(off, 0, 0, W, H);

  // Overlay annotations
  if (state.viewMode === 'split') {
    const sx = state.split / 100 * W;
    ctx.strokeStyle = pal.ochre || '#a14c23'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(sx, 0); ctx.lineTo(sx, H); ctx.stroke();
    // Labels
    ctx.font = '12px GeistMono, monospace';
    const tag = (text, x, align) => {
      const m = ctx.measureText(text).width;
      const bx = align === 'left' ? x : x - m - 14;
      ctx.fillStyle = pal.paper || '#faf9f6';
      ctx.fillRect(bx, 10, m + 14, 24);
      ctx.strokeStyle = pal.line || '#999'; ctx.lineWidth = 1; ctx.strokeRect(bx, 10, m + 14, 24);
      ctx.fillStyle = pal.ink || '#111'; ctx.fillText(text, bx + 7, 26);
    };
    if (sx > 120) tag('RAW POINT SAMPLE', 12, 'left');
    if (W - sx > 150) tag('HUBBARD–DOUADY DE', W - 12, 'right');
  } else if (state.viewMode === 'trace') {
    const p = PRESETS[state.preset];
    const rad = state.rayAngle * Math.PI / 180, dir = [Math.cos(rad), Math.sin(rad)];
    const trace = sphereTrace2D(state.rayStart, dir, {mode: p.mode, c: p.c, maxIter: state.maxIter, rule: state.rule, maxSteps: 40, eps: 2e-3});
    const b = viewBounds(), pxPerUnit = (H / 2) / b.sy;
    for (const st of trace.steps) {
      if (st.r <= 1e-4) continue;
      const [cx, cy] = toPx(st.p);
      ctx.fillStyle = st.penetrated ? 'rgba(179,58,44,0.16)' : 'rgba(161,76,35,0.09)';
      ctx.strokeStyle = st.penetrated ? '#b33a2c' : (pal.ochre || '#a14c23');
      ctx.lineWidth = st.penetrated ? 2 : 1.3;
      ctx.beginPath(); ctx.arc(cx, cy, Math.min(st.r * pxPerUnit, W * 1.5), 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
    }
    const [ox, oy] = toPx(state.rayStart);
    const end = trace.steps.at(-1)?.p || state.rayStart, [ex, ey] = toPx(end);
    ctx.strokeStyle = trace.overshot ? '#b33a2c' : (pal.ochre || '#a14c23'); ctx.lineWidth = 2.2;
    ctx.beginPath(); ctx.moveTo(ox, oy); ctx.lineTo(ex, ey); ctx.stroke();
    for (const st of trace.steps) {
      const [x, y] = toPx(st.p);
      ctx.fillStyle = st.penetrated ? '#b33a2c' : (pal.ochre || '#a14c23');
      ctx.beginPath(); ctx.arc(x, y, 3, 0, 2 * Math.PI); ctx.fill();
    }
    ctx.fillStyle = pal.blue || '#2d57a6'; ctx.strokeStyle = pal.paper || '#faf9f6'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(ox, oy, 5.5, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();

    const status = $('#dist-status');
    status.classList.toggle('warn', trace.overshot);
    status.textContent = trace.overshot
      ? `Too far: after ${trace.steps.length} step(s), a step crossed into the set (rule: ${RULE_NAMES[state.rule]}).`
      : trace.hit
        ? `Safe: the ray reached the set in ${trace.steps.length} steps (distance t = ${trace.distance.toFixed(4)}, rule: ${RULE_NAMES[state.rule]}).`
        : `The ray left the picture after ${trace.steps.length} steps (t = ${trace.distance.toFixed(3)}).`;
  }

  // Highlight probe dot when inspecting
  if (state.probe && state.viewMode !== 'trace') {
    const [px, py] = toPx(state.probe);
    const p = PRESETS[state.preset];
    const s = sample(state.probe, {mode: p.mode, c: p.c, maxIter: state.maxIter});
    if (s.escaped && s.koebeLo > 0) {
      const b = viewBounds(), pxPerUnit = (H / 2) / b.sy;
      ctx.strokeStyle = pal.ochre || '#a14c23'; ctx.lineWidth = 1.5; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.arc(px, py, Math.min(s.koebeLo * pxPerUnit, W), 0, 2 * Math.PI); ctx.stroke();
      ctx.setLineDash([]);
    }
    ctx.fillStyle = pal.ochre || '#a14c23'; ctx.beginPath(); ctx.arc(px, py, 4.5, 0, 2 * Math.PI); ctx.fill();
  }

  updateReadouts();
}

function updateReadouts() {
  const p = PRESETS[state.preset];
  $('#preset-note').textContent = p.note;
  $('#split-wrap').hidden = state.viewMode !== 'split';
  $('#width-wrap').hidden = state.viewMode !== 'split';
  $('#rule-wrap').hidden = state.viewMode !== 'trace';
  $('#split-val').textContent = `${state.split}%`;
  $('#filter-px-val').textContent = `${state.filterPx.toFixed(1)} px`;
  $('#ray-angle-val').textContent = `${state.rayAngle}°`;
  $('#max-iter-val').textContent = String(state.maxIter);

  $$('[data-preset]').forEach(b => b.setAttribute('aria-pressed', b.dataset.preset === state.preset));
  $$('[data-view]').forEach(b => b.setAttribute('aria-pressed', b.dataset.view === state.viewMode));
  $$('[data-rule]').forEach(b => b.setAttribute('aria-pressed', b.dataset.rule === state.rule));

  const pt = state.probe || state.rayStart;
  const s = sample(pt, {mode: p.mode, c: p.c, maxIter: state.maxIter});
  $('#m-green').textContent = s.escaped ? s.G.toPrecision(3) : '0 (inside)';
  $('#m-koebe').textContent = s.escaped ? s.koebeLo.toFixed(4) : '0';
  $('#m-half').textContent = s.escaped ? s.deHalf.toFixed(4) : '0';

  if (state.preset === 'slit' || state.preset === 'circle') {
    const truth = state.preset === 'slit' ? exactChebyshevDistance(pt) : exactUnitDiskDistance(pt);
    $('#m-fourth-k').textContent = 'True distance (½ G/|∇G| ÷ true)';
    $('#m-fourth').textContent = truth > 1e-6 && s.escaped ? `${truth.toFixed(4)} (${(s.deHalf / truth).toFixed(3)}×)` : '0';
  } else {
    $('#m-fourth-k').textContent = 'Rough dimension of the edge';
    $('#m-fourth').textContent = minkowskiDim !== null ? minkowskiDim.toFixed(3) : '—';
  }

  if (state.viewMode !== 'trace') {
    const status = $('#dist-status');
    status.classList.remove('warn');
    const coord = `(${pt[0].toFixed(3)}, ${pt[1].toFixed(3)})`;
    status.textContent = s.escaped
      ? `Probe ${coord} · escaped at n=${s.n} · Schwarz upper bound ${s.koebeHi.toFixed(4)}`
      : `Probe ${coord} · bounded inside set after ${state.maxIter} steps`;
  }
}

// Pointer interactions
let dragging = false;
function pointerCoord(e) {
  const r = canvas.getBoundingClientRect();
  return [(e.clientX - r.left) / r.width * W, (e.clientY - r.top) / r.height * H];
}
canvas.addEventListener('pointerdown', e => {
  dragging = true; canvas.setPointerCapture(e.pointerId);
  const [px, py] = pointerCoord(e);
  if (state.viewMode === 'split') {
    state.split = Math.round(Math.max(0, Math.min(100, px / W * 100)));
    $('#split-pos').value = state.split;
  } else if (state.viewMode === 'trace') {
    state.rayStart = fromPx(px, py);
  }
  state.probe = fromPx(px, py);
  draw();
});
canvas.addEventListener('pointermove', e => {
  const [px, py] = pointerCoord(e);
  state.probe = fromPx(px, py);
  if (dragging) {
    if (state.viewMode === 'split') {
      state.split = Math.round(Math.max(0, Math.min(100, px / W * 100)));
      $('#split-pos').value = state.split;
    } else if (state.viewMode === 'trace') {
      const [ox, oy] = toPx(state.rayStart);
      if (Math.hypot(px - ox, py - oy) > 12) {
        state.rayAngle = Math.round(((Math.atan2(oy - py, px - ox) * 180 / Math.PI) % 360 + 360) % 360);
        $('#ray-angle').value = state.rayAngle;
      }
    }
  }
  draw();
});
canvas.addEventListener('pointerup', () => { dragging = false; });

$$('[data-preset]').forEach(b => b.addEventListener('click', () => {
  state.preset = b.dataset.preset;
  state.rayStart = [...PRESETS[state.preset].rayStart];
  state.rayAngle = PRESETS[state.preset].rayAngle;
  $('#ray-angle').value = state.rayAngle;
  state.probe = null;
  draw();
}));
$$('[data-view]').forEach(b => b.addEventListener('click', () => { state.viewMode = b.dataset.view; draw(); }));
$$('[data-rule]').forEach(b => b.addEventListener('click', () => { state.rule = b.dataset.rule; draw(); }));
$('#split-pos').addEventListener('input', e => { state.split = Number(e.target.value); draw(); });
$('#filter-px').addEventListener('input', e => { state.filterPx = Number(e.target.value); draw(); });
$('#ray-angle').addEventListener('input', e => { state.rayAngle = Number(e.target.value); draw(); });
$('#max-iter').addEventListener('input', e => { state.maxIter = Number(e.target.value); draw(); });

followPalette(draw);
