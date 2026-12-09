// Chapter 3: Interactive Hausdorff distance with draggable points, both directed arrows, and ε-halos.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {hausdorffDistance} from '../engine.mjs';

function makePreset(mode, step) {
  if (mode === 'free') {
    return {
      A: [[.22, .62], [.34, .74], [.48, .54], [.32, .38], [.68, .72]],
      B: [[.26, .58], [.38, .66], [.50, .50], [.36, .42], [.44, .32]]
    };
  }
  if (mode === 'sequence') {
    // 1/n inside [0, 4^-step] rescaled to [0, 1] vs solid segment [0, 1]
    const R = 4 ** -step, n0 = Math.ceil(1 / R), A = [[.08, .5]];
    let n = n0;
    while (A.length < 220) {
      const u = (1 / n) / R;
      if (u < .002) break;
      A.push([.08 + .84 * u, .5]);
      // advance by at least 1, or keep spacing small near 0 where points are dense
      const next = Math.max(n + 1, Math.floor(1 / Math.max(1e-9, 1 / n - .005 * R)));
      n = next;
    }
    const B = Array.from({length: 121}, (_, i) => [.08 + .84 * i / 120, .5]);
    return {A, B};
  }
  // Carpet bands at level `step` approaching horizontal lines at middle-third Cantor heights
  const heights = [];
  const buildCantor = (y, h, d) => {
    if (d === 0) { heights.push(y + h / 2); return; }
    buildCantor(y, h / 3, d - 1);
    buildCantor(y + 2 * h / 3, h / 3, d - 1);
  };
  buildCantor(.12, .76, 3);
  const spread = .11 * (2 ** -(step - 1));
  const A = [], B = [];
  for (const hy of heights) {
    for (let i = 0; i <= 14; i++) {
      const x = .12 + .76 * i / 14;
      B.push([x, hy]);
      A.push([x, hy + (i % 2 === 0 ? spread : -spread * .6)]);
    }
  }
  return {A, B};
}

export function build(el, {mode = 'free', step = 3} = {}) {
  const state = {mode, step, ...makePreset(mode, step), drag: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let box = {x: 16, y: 24, w: 300, h: 240};
  const toScreen = ([u, v]) => [box.x + u * box.w, box.y + (1 - v) * box.h];
  const fromScreen = (px, py) => [Math.max(.04, Math.min(.96, (px - box.x) / box.w)), Math.max(.06, Math.min(.94, 1 - (py - box.y) / box.h))];

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 16;
    const size = Math.min(w - 2 * pad, h - 38);
    box = {x: Math.round((w - size) / 2), y: 24, w: size, h: size};
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.x, box.y, box.w, box.h);

    const res = hausdorffDistance(state.A, state.B);
    const rH = res.dH * box.w;

    // Draw ε-halos around B (of radius dAB, swallowing A) and around A (of radius dBA, swallowing B)
    ctx.save(); ctx.beginPath(); ctx.rect(box.x, box.y, box.w, box.h); ctx.clip();
    if (res.dAB > .003) {
      ctx.fillStyle = state.lit === 'B' ? 'rgba(161,76,35,.18)' : 'rgba(161,76,35,.09)';
      const rad = res.dAB * box.w;
      for (const b of state.B) { const [x, y] = toScreen(b); ctx.beginPath(); ctx.arc(x, y, rad, 0, 7); ctx.fill(); }
    }
    if (res.dBA > .003) {
      ctx.fillStyle = state.lit === 'A' ? 'rgba(49,94,180,.18)' : 'rgba(49,94,180,.08)';
      const rad = res.dBA * box.w;
      for (const a of state.A) { const [x, y] = toScreen(a); ctx.beginPath(); ctx.arc(x, y, rad, 0, 7); ctx.fill(); }
    }
    ctx.restore();

    // Draw set B (ochre) and set A (blue)
    const ptR = state.mode === 'free' ? 6 : 3;
    ctx.fillStyle = K[1];
    for (const b of state.B) { const [x, y] = toScreen(b); ctx.beginPath(); ctx.arc(x, y, ptR, 0, 7); ctx.fill(); }
    ctx.fillStyle = K[0];
    for (const a of state.A) { const [x, y] = toScreen(a); ctx.beginPath(); ctx.arc(x, y, ptR, 0, 7); ctx.fill(); }

    // Draw directed worst-case arrows
    const drawArrow = (pair, col, tag, big) => {
      if (!pair) return;
      const [x1, y1] = toScreen(pair[0]), [x2, y2] = toScreen(pair[1]);
      if (Math.hypot(x2 - x1, y2 - y1) < 3) return;
      ctx.strokeStyle = col; ctx.lineWidth = big ? 2.6 : 1.6;
      ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2); ctx.stroke();
      const ang = Math.atan2(y2 - y1, x2 - x1), hl = 8;
      ctx.fillStyle = col;
      ctx.beginPath(); ctx.moveTo(x2, y2);
      ctx.lineTo(x2 - hl * Math.cos(ang - .4), y2 - hl * Math.sin(ang - .4));
      ctx.lineTo(x2 - hl * Math.cos(ang + .4), y2 - hl * Math.sin(ang + .4));
      ctx.closePath(); ctx.fill();
      label(ctx, tag, (x1 + x2) / 2, (y1 + y2) / 2 - 7, {align: 'center', colour: col, size: 11.5, weight: big ? 600 : 500});
    };
    drawArrow(res.pairAB, K[0], `d(A→B) = ${res.dAB.toFixed(2)}`, res.dAB >= res.dBA);
    drawArrow(res.pairBA, K[1], `d(B→A) = ${res.dBA.toFixed(2)}`, res.dBA > res.dAB);

    const head = state.mode === 'free' ? 'Drag any blue (A) or ochre (B) point'
      : state.mode === 'sequence' ? `1/n in [0, 4⁻${state.step}] (blue) vs segment [0, 1] (ochre)`
      : `Carpet bands at depth ${state.step} (blue) vs Cantor lines (ochre)`;
    label(ctx, head, box.x, 16, {colour: INK, size: 12, weight: 500});
    if (rH > 1) label(ctx, `d_H = ${res.dH.toFixed(3)}`, box.x + box.w, 16, {align: 'right', colour: K[3], size: 12, weight: 600});
  });

  fig.canvas.addEventListener('pointerdown', e => {
    if (state.mode !== 'free') return;
    const r = fig.canvas.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
    let best = 20, hit = null;
    for (const key of ['A', 'B']) state[key].forEach((pt, idx) => {
      const [sx, sy] = toScreen(pt), d = Math.hypot(sx - px, sy - py);
      if (d < best) { best = d; hit = {key, idx}; }
    });
    if (hit) { state.drag = hit; fig.canvas.setPointerCapture(e.pointerId); }
  });
  fig.canvas.addEventListener('pointermove', e => {
    if (!state.drag) return;
    const r = fig.canvas.getBoundingClientRect();
    state[state.drag.key][state.drag.idx] = fromScreen(e.clientX - r.left, e.clientY - r.top);
    fig.redraw(); report();
  });
  for (const t of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(t, () => { state.drag = null; });

  const controls = el.querySelector('.fig-controls');
  const pickMode = choice(controls, [['free', 'Free points'], ['sequence', '1/n → [0, 1]'], ['carpet', 'Carpet → lines']], state.mode, v => {
    state.mode = v; Object.assign(state, makePreset(v, state.step));
    sStep.closest('.fig-slider').hidden = v === 'free';
    fig.redraw(); report();
  }, 'Hausdorff mode');
  const sStep = slider(controls, {label: 'Zoom step', min: 1, max: 6, step: 1, value: state.step, play: 5,
    format: v => `step ${v}`,
    oninput: v => { state.step = v; Object.assign(state, makePreset(state.mode, v)); fig.redraw(); report(); }});
  sStep.closest('.fig-slider').hidden = state.mode === 'free';

  const outs = readout(el, [['ab', '<span class="k1"><i>d</i>(<i>A</i> → <i>B</i>)</span>'], ['ba', '<span class="k2"><i>d</i>(<i>B</i> → <i>A</i>)</span>'], ['h', 'Hausdorff <i>d</i><sub>H</sub>']]);
  const report = () => {
    const res = hausdorffDistance(state.A, state.B);
    outs.ab.textContent = res.dAB.toFixed(3);
    outs.ba.textContent = res.dBA.toFixed(3);
    outs.h.textContent = res.dH.toFixed(3);
  };
  report();

  return {
    set(o) {
      if (o.mode !== undefined) { state.mode = o.mode; pickMode.select(o.mode); sStep.closest('.fig-slider').hidden = o.mode === 'free'; }
      if (o.step !== undefined) { state.step = o.step; sStep.setValue(o.step); }
      Object.assign(state, makePreset(state.mode, state.step));
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
