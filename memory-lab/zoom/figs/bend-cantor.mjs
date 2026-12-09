// Chapter 7: Quasisymmetric bending of C_{1/3} → C_λ (dim_A → 0, Fraser Thm 12.1.1) with live distortion curve η(t),
// contrasted with a non-quasisymmetric pinch x ↦ x^3 that escapes every η(t).
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER, RED} from '../../article.mjs';
import {seededRandom} from '../../engine.mjs';
import {cantorSamples, cantorExponent, cantorDimension} from '../engine.mjs';

const SRC_SAMPLES = cantorSamples(1 / 3, 7); // 128 points of C_{1/3}

// Pre-pick 220 deterministic triples of indices from SRC_SAMPLES
const TRIPLES = (() => {
  const rand = seededRandom(41), out = [];
  while (out.length < 220) {
    const i = Math.floor(rand() * SRC_SAMPLES.length);
    const j = Math.floor(rand() * SRC_SAMPLES.length);
    const k = Math.floor(rand() * SRC_SAMPLES.length);
    if (i === j || i === k || j === k) continue;
    const t = Math.abs(SRC_SAMPLES[i].x - SRC_SAMPLES[j].x) / Math.abs(SRC_SAMPLES[i].x - SRC_SAMPLES[k].x);
    if (t > .02 && t <= 3.5) out.push([i, j, k, t]);
  }
  return out;
})();

export function build(el, {mode = 'cantor', lambda = .16} = {}) {
  // Active draggable triple indices (for cantor) or positions (for pinch)
  const state = {mode, lambda, idx: [8, 36, 96], pts: [.06, .18, .36], drag: -1, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let srcBar = {x: 20, y: 34, w: 300, h: 22};
  const fig = canvasIn(el.querySelector('.fig-canvas'), .52, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 16, gap = 28;
    const leftW = Math.floor((w - 2 * pad - gap) * .52);
    const rightX = pad + leftW + gap;
    const isCantor = state.mode === 'cantor';

    // ---- Left: Source set (top) mapped to Image set (bottom), with 3 draggable points x, y, z ----
    srcBar = {x: pad, y: 42, w: leftW, h: 26};
    const dstBar = {x: pad, y: Math.round(h * .64), w: leftW, h: 26};

    const dstSamples = isCantor ? cantorSamples(state.lambda, 7) : null;
    const mapX = u => u * u * u; // non-quasisymmetric pinch x ↦ x^3 on [0, 1]

    label(ctx, isCantor ? 'Source: middle-third Cantor set C_{1/3} (dim 0.631)' : 'Source: interval [0, 1] (drag x, y, z left toward 0!)', pad, 18, {colour: INK, size: 12, weight: 600});
    label(ctx, isCantor ? `Image: C_λ with λ = ${state.lambda.toFixed(2)} (dim ${cantorDimension(state.lambda).toFixed(3)})` : 'Image under x ↦ x³ (not quasisymmetric at 0)', pad, dstBar.y - 12, {colour: isCantor ? K[2] : RED, size: 12, weight: 600});

    // Draw sets
    ctx.fillStyle = '#faf9f5';
    ctx.fillRect(srcBar.x, srcBar.y, srcBar.w, srcBar.h);
    ctx.fillRect(dstBar.x, dstBar.y, dstBar.w, dstBar.h);
    if (isCantor) {
      ctx.fillStyle = K[0];
      for (const s of SRC_SAMPLES) ctx.fillRect(srcBar.x + s.x * srcBar.w - .8, srcBar.y + 2, 1.6, srcBar.h - 4);
      ctx.fillStyle = K[2];
      for (const s of dstSamples) ctx.fillRect(dstBar.x + s.x * dstBar.w - .8, dstBar.y + 2, 1.6, dstBar.h - 4);
    } else {
      ctx.fillStyle = 'rgba(49,94,180,.28)'; ctx.fillRect(srcBar.x, srcBar.y + 6, srcBar.w, srcBar.h - 12);
      ctx.fillStyle = 'rgba(180,68,54,.28)'; ctx.fillRect(dstBar.x, dstBar.y + 6, dstBar.w, dstBar.h - 12);
    }
    ctx.strokeStyle = LINE;
    ctx.strokeRect(srcBar.x, srcBar.y, srcBar.w, srcBar.h);
    ctx.strokeRect(dstBar.x, dstBar.y, dstBar.w, dstBar.h);

    // Get active triple (x, y, z) and (fx, fy, fz)
    const [sx, sy, sz] = isCantor ? state.idx.map(i => SRC_SAMPLES[i].x) : state.pts;
    const [dx, dy, dz] = isCantor ? state.idx.map(i => dstSamples[i].x) : state.pts.map(mapX);

    // Mapping arrows for x, y, z
    const names = ['x', 'y', 'z'], cols = [INK, K[1], K[3]];
    [sx, sy, sz].forEach((u, i) => {
      const v = [dx, dy, dz][i];
      const x1 = srcBar.x + u * srcBar.w, y1 = srcBar.y + srcBar.h;
      const x2 = dstBar.x + v * dstBar.w, y2 = dstBar.y;
      ctx.strokeStyle = cols[i]; ctx.lineWidth = 1.4; ctx.setLineDash([3, 3]);
      ctx.beginPath(); ctx.moveTo(x1, y1); ctx.lineTo(x2, y2); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = cols[i];
      ctx.beginPath(); ctx.arc(x1, srcBar.y + srcBar.h / 2, 5.5, 0, 7); ctx.fill();
      ctx.beginPath(); ctx.arc(x2, dstBar.y + dstBar.h / 2, 5, 0, 7); ctx.fill();
      label(ctx, names[i], x1, srcBar.y - 6, {align: 'center', colour: cols[i], size: 12, weight: 600});
      label(ctx, `f(${names[i]})`, x2, dstBar.y + dstBar.h + 15, {align: 'center', colour: cols[i], size: 11, weight: 600});
    });

    // ---- Right: Distortion plane (t, t') with envelope curve η(t) ----
    const pBox = {l: rightX + 34, r: w - pad, t: 28, b: h - 30};
    const tMax = 3.0, tpMax = 5.0;
    const P = axes(ctx, pBox, {x0: 0, x1: tMax, y0: 0, y1: tpMax});

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (const tx of [1, 2, 3]) { ctx.beginPath(); ctx.moveTo(P.X(tx), pBox.t); ctx.lineTo(P.X(tx), pBox.b); ctx.stroke(); }
    for (const ty of [1, 2, 3, 4, 5]) { ctx.beginPath(); ctx.moveTo(pBox.l, P.Y(ty)); ctx.lineTo(pBox.r, P.Y(ty)); ctx.stroke(); }
    ctx.strokeStyle = LINE;
    ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
    for (const tx of [0, 1, 2, 3]) label(ctx, String(tx), P.X(tx), pBox.b + 14, {align: 'center', size: 10});
    for (const ty of [0, 1, 2, 3, 4, 5]) label(ctx, String(ty), pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 10});
    label(ctx, 'input ratio t = |x−y|/|x−z| →', pBox.r, h - 4, {align: 'right', size: 10});
    label(ctx, 'output ratio t′ & curve η(t)', pBox.l, 18, {colour: state.lit === 'eta' ? K[2] : INK, size: 11.5, weight: 600});

    ctx.save(); ctx.beginPath(); ctx.rect(pBox.l, pBox.t, pBox.r - pBox.l, pBox.b - pBox.t); ctx.clip();
    if (isCantor) {
      const p = cantorExponent(state.lambda);
      // Sampled Cantor triples + tight η(t) = C * max(t^p, t^(1/p))
      let maxC = 1;
      const dots = [];
      for (const [i, j, k, t] of TRIPLES) {
        const tp = Math.abs(dstSamples[i].x - dstSamples[j].x) / Math.abs(dstSamples[i].x - dstSamples[k].x);
        const base = Math.max(t ** p, t ** (1 / p));
        if (tp / base > maxC) maxC = tp / base;
        dots.push([t, tp]);
      }
      const C = maxC * 1.06;
      // Curve η(t)
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'eta' ? 3.2 : 2.2; ctx.beginPath();
      for (let i = 0; i <= 150; i++) {
        const t = tMax * i / 150, y = t === 0 ? 0 : C * Math.max(t ** p, t ** (1 / p));
        i ? ctx.lineTo(P.X(t), P.Y(y)) : ctx.moveTo(P.X(t), P.Y(y));
      }
      ctx.stroke();
      ctx.fillStyle = 'rgba(49,94,180,.42)';
      for (const [t, tp] of dots) { ctx.beginPath(); ctx.arc(P.X(t), P.Y(tp), 2.2, 0, 7); ctx.fill(); }
      label(ctx, `η(t) = ${C.toFixed(1)}·max(t^${p.toFixed(2)}, t^${(1 / p).toFixed(2)})`, pBox.l + 6, pBox.t + 14, {colour: K[2], size: 10.5, weight: 600});
    } else {
      // Sampled triples near 0 for x^3 showing vertical blow-up at t = 1!
      const rand = seededRandom(9);
      ctx.fillStyle = 'rgba(180,68,54,.45)';
      for (let i = 0; i < 200; i++) {
        const x = .001 + .3 * rand() ** 2, d = .02 + .2 * rand(), y = Math.min(1, x + d), z = Math.max(0, x - d);
        if (Math.abs(x - z) < 1e-6) continue;
        const t = Math.abs(x - y) / Math.abs(x - z);
        const tp = Math.abs(mapX(x) - mapX(y)) / Math.abs(mapX(x) - mapX(z));
        ctx.beginPath(); ctx.arc(P.X(t), P.Y(Math.min(tpMax, tp)), 2.4, 0, 7); ctx.fill();
      }
      label(ctx, 'No η(t) can trap t′ near x = 0!', pBox.l + 6, pBox.t + 14, {colour: RED, size: 10.5, weight: 600});
    }

    // Active triple dot (t, t')
    const curT = Math.abs(sx - sy) / Math.max(1e-6, Math.abs(sx - sz));
    const curTp = Math.abs(dx - dy) / Math.max(1e-9, Math.abs(dx - dz));
    ctx.fillStyle = isCantor ? K[1] : RED;
    ctx.beginPath(); ctx.arc(P.X(Math.min(tMax, curT)), P.Y(Math.min(tpMax, curTp)), 5.5, 0, 7); ctx.fill();
    ctx.strokeStyle = INK; ctx.lineWidth = 1.4; ctx.stroke();
    ctx.restore();
  });

  // Drag x, y, or z on the top source bar
  fig.canvas.addEventListener('pointerdown', e => {
    const r = fig.canvas.getBoundingClientRect(), px = e.clientX - r.left, py = e.clientY - r.top;
    if (py < srcBar.y - 16 || py > srcBar.y + srcBar.h + 16) return;
    const u = Math.max(0, Math.min(1, (px - srcBar.x) / srcBar.w));
    const cur = state.mode === 'cantor' ? state.idx.map(i => SRC_SAMPLES[i].x) : state.pts;
    let best = Infinity, hit = -1;
    cur.forEach((v, i) => { const d = Math.abs(v - u); if (d < best) { best = d; hit = i; } });
    if (best < .12) { state.drag = hit; fig.canvas.setPointerCapture(e.pointerId); }
  });
  fig.canvas.addEventListener('pointermove', e => {
    if (state.drag < 0) return;
    const r = fig.canvas.getBoundingClientRect();
    const u = Math.max(.005, Math.min(.995, (e.clientX - r.left - srcBar.x) / srcBar.w));
    if (state.mode === 'cantor') {
      let best = Infinity, pick = state.idx[state.drag];
      SRC_SAMPLES.forEach((s, i) => {
        if (state.idx.includes(i) && i !== state.idx[state.drag]) return;
        const d = Math.abs(s.x - u); if (d < best) { best = d; pick = i; }
      });
      state.idx[state.drag] = pick;
    } else {
      state.pts[state.drag] = u;
    }
    fig.redraw(); report();
  });
  for (const t of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(t, () => { state.drag = -1; });

  const controls = el.querySelector('.fig-controls');
  const pickMode = choice(controls, [['cantor', 'Quasisymmetric C_{1/3} → C_λ'], ['pinch', 'Non-QS pinch x ↦ x³']], state.mode, v => {
    state.mode = v; sL.closest('.fig-slider').hidden = v !== 'cantor'; fig.redraw(); report();
  }, 'Map');
  const sL = slider(controls, {label: 'Target ratio λ', min: .04, max: .46, step: .01, value: state.lambda, play: 8,
    format: v => `λ = ${v.toFixed(2)}`, oninput: v => { state.lambda = v; fig.redraw(); report(); }});
  sL.closest('.fig-slider').hidden = state.mode !== 'cantor';

  const outs = readout(el, [['dim', 'Image dim<sub>A</sub>'], ['ratio', 'Active triple (t → t′)']]);
  const report = () => {
    if (state.mode === 'cantor') {
      const dst = cantorSamples(state.lambda, 7);
      const [sx, sy, sz] = state.idx.map(i => SRC_SAMPLES[i].x);
      const [dx, dy, dz] = state.idx.map(i => dst[i].x);
      const t = Math.abs(sx - sy) / Math.abs(sx - sz), tp = Math.abs(dx - dy) / Math.abs(dx - dz);
      outs.dim.textContent = `${cantorDimension(state.lambda).toFixed(3)} (→ 0 as λ → 0)`;
      outs.ratio.textContent = `${t.toFixed(2)} → ${tp.toFixed(2)} (bounded by η)`;
    } else {
      const [x, y, z] = state.pts;
      const t = Math.abs(x - y) / Math.max(1e-6, Math.abs(x - z));
      const tp = Math.abs(x ** 3 - y ** 3) / Math.max(1e-9, Math.abs(x ** 3 - z ** 3));
      outs.dim.textContent = '1.000 (not quasisymmetric)';
      outs.ratio.textContent = `${t.toFixed(2)} → ${tp > 99 ? '> 99' : tp.toFixed(2)} (unbounded near 0)`;
    }
  };
  report();

  return {
    set(o) {
      if (o.mode !== undefined) { state.mode = o.mode; pickMode.select(o.mode); sL.closest('.fig-slider').hidden = o.mode !== 'cantor'; }
      if (o.lambda !== undefined) { state.lambda = o.lambda; sL.setValue(o.lambda); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
