// Chapter 1: Scatter plot of log N vs log(R/r) across hundreds of windows at once,
// with draggable/slidable ceiling log N = log C + s log(R/r) so the quantifier ∃ C ∀ (x, R, r) becomes physical.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER, RED} from '../../article.mjs';
import {seededRandom} from '../../engine.mjs';
import {boxCounts} from '../../work/engine.mjs';
import {carpetDimensions, rasterCarpet, sequenceCover, sequenceGap} from '../engine.mjs';
import {GASKET, MCMULLEN, paintRaster} from './shared.mjs';

const DATA_CACHE = new Map();

function buildCloud(kind) {
  if (DATA_CACHE.has(kind)) return DATA_CACHE.get(kind);
  const rand = seededRandom(kind === 'gasket' ? 11 : kind === 'mcmullen' ? 19 : 23);
  const dots = [];
  if (kind === 'sequence') {
    // Whole-set box counts (R = 1) + windows [0, R] near 0 + windows away from 0
    for (let k = 3; k <= 14; k++) {
      const r = 2 ** -k, n = sequenceCover(1, 0, 1, r);
      dots.push({lx: Math.log10(1 / r), ly: Math.log10(n), x0: 0, y0: 0, R: 1, r, kind: 'whole'});
    }
    for (let i = 0; i < 240; i++) {
      const R = 10 ** (-3.2 * rand());
      const x0 = rand() < .55 ? 0 : rand() * (1 - R);
      const ratio = 4 * 10 ** (2.6 * rand()), r = R / ratio;
      const n = sequenceCover(1, x0, x0 + R, r);
      if (n >= 1) dots.push({lx: Math.log10(ratio), ly: Math.log10(n), x0, y0: 0, R, r, kind: x0 === 0 ? 'crowded' : 'interior'});
    }
    // Extreme fused windows at 0
    for (let j = 2; j <= 14; j++) {
      const R = 2 ** -j, r = sequenceGap(1, R), n = sequenceCover(1, 0, R, r);
      dots.push({lx: Math.log10(R / r), ly: Math.log10(n), x0: 0, y0: 0, R, r, kind: 'crowded'});
    }
    const res = {dots, dimA: 1, dimB: .5, dimL: 0, map: null};
    DATA_CACHE.set(kind, res);
    return res;
  }
  const c = kind === 'gasket' ? GASKET : MCMULLEN;
  const d = carpetDimensions(c);
  const map = rasterCarpet(c, 0, 0, 1, 128);
  const occupied = [];
  for (let py = 0; py < 128; py++) for (let px = 0; px < 128; px++) if (map[py * 128 + px]) occupied.push([(px + .5) / 128, 1 - (py + .5) / 128]);
  // Sample windows across scales, always including corners (thickest & thinnest places)
  const anchors = [[0, 0, .001], [0, 0, .01], [0, 0, .05], [1, .5, .002], [1, .5, .02], [.5, .5, 1]];
  for (let i = 0; i < 65; i++) {
    let x, y, R;
    if (i < anchors.length) { [x, y, R] = anchors[i]; }
    else {
      const pt = occupied[Math.floor(rand() * occupied.length)];
      [x, y] = pt;
      R = 2 ** (-Math.floor(rand() * 8));
    }
    const x0 = Math.max(0, Math.min(1 - R, x - R / 2)), y0 = Math.max(0, Math.min(1 - R, y - R / 2));
    const grid = rasterCarpet(c, x0, y0, R, 128);
    const counts = boxCounts(grid, 128);
    for (const row of counts) {
      if (row.size < 2 || row.size > 64 || row.count <= 0) continue;
      const ratio = 128 / row.size;
      dots.push({lx: Math.log10(ratio), ly: Math.log10(row.count), x0, y0, R, r: R / ratio, kind: R === 1 ? 'whole' : 'win'});
    }
  }
  const res = {dots, dimA: d.assouad, dimB: d.box, dimL: d.lower, map};
  DATA_CACHE.set(kind, res);
  return res;
}

export function build(el, {set = 'mcmullen', s = 1.631, C = 1.5} = {}) {
  const state = {set, s, C, selected: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let plotBox = null, proj = null;
  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const data = buildCloud(state.set);
    const pad = 12, miniW = Math.min(130, Math.floor(w * .24));
    const rightCol = w - pad - miniW;
    plotBox = {l: 42, r: rightCol - 14, t: 26, b: h - 30};
    const xMax = state.set === 'sequence' ? 3.8 : 2.0;
    const yMax = state.set === 'sequence' ? 3.8 : 3.6;
    proj = axes(ctx, plotBox, {x0: 0, x1: xMax, y0: 0, y1: yMax});

    // Grid and axes
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let x = 0; x <= xMax; x += 1) { ctx.beginPath(); ctx.moveTo(proj.X(x), plotBox.t); ctx.lineTo(proj.X(x), plotBox.b); ctx.stroke(); }
    for (let y = 0; y <= yMax; y += 1) { ctx.beginPath(); ctx.moveTo(plotBox.l, proj.Y(y)); ctx.lineTo(plotBox.r, proj.Y(y)); ctx.stroke(); }
    ctx.strokeStyle = LINE;
    ctx.beginPath(); ctx.moveTo(plotBox.l, plotBox.t); ctx.lineTo(plotBox.l, plotBox.b); ctx.lineTo(plotBox.r, plotBox.b); ctx.stroke();
    for (let x = 0; x <= xMax; x += 1) label(ctx, String(x), proj.X(x), plotBox.b + 14, {align: 'center', size: 11});
    for (let y = 0; y <= yMax; y += 1) label(ctx, String(y), plotBox.l - 6, proj.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, 'log₁₀(R / r) →', plotBox.r, h - 4, {align: 'right', size: 11});
    label(ctx, 'log₁₀ N', plotBox.l, plotBox.t - 10, {colour: state.lit === 'N' ? K[2] : INK, size: 11.5, weight: 500});

    // Reference dim_B and dim_A slopes (faint guides)
    const drawSlope = (slope, col, dash, tag) => {
      ctx.save(); ctx.beginPath(); ctx.rect(plotBox.l, plotBox.t, plotBox.r - plotBox.l, plotBox.b - plotBox.t); ctx.clip();
      ctx.strokeStyle = col; ctx.lineWidth = 1.2; ctx.setLineDash(dash);
      ctx.beginPath(); ctx.moveTo(proj.X(0), proj.Y(0)); ctx.lineTo(proj.X(xMax), proj.Y(slope * xMax)); ctx.stroke();
      ctx.restore();
      const lx = Math.min(xMax * .68, (yMax * .82) / Math.max(.1, slope));
      label(ctx, tag, proj.X(lx), proj.Y(slope * lx) + 14, {align: 'left', size: 10.5, colour: col});
    };
    drawSlope(data.dimB, MUTED, [4, 4], `dim_B = ${data.dimB.toFixed(2)}`);

    // Dots (color red if above ceiling C*(R/r)^s)
    const logC = Math.log10(state.C);
    let above = 0;
    for (const d of data.dots) {
      const fail = d.ly > logC + state.s * d.lx + 1e-6;
      if (fail) above++;
      ctx.fillStyle = fail ? RED : d.kind === 'whole' ? K[0] : 'rgba(43, 124, 108, .55)';
      ctx.beginPath(); ctx.arc(proj.X(d.lx), proj.Y(d.ly), d === state.selected ? 5.5 : fail ? 3.2 : 2.5, 0, 7); ctx.fill();
      if (d === state.selected) { ctx.strokeStyle = INK; ctx.lineWidth = 1.5; ctx.stroke(); }
    }

    // Draggable/slidable ceiling line: log N = log C + s log(R/r)
    ctx.save(); ctx.beginPath(); ctx.rect(plotBox.l, plotBox.t, plotBox.r - plotBox.l, plotBox.b - plotBox.t); ctx.clip();
    ctx.strokeStyle = above ? RED : K[3];
    ctx.lineWidth = state.lit === 's' ? 3.2 : 2.2;
    ctx.beginPath();
    ctx.moveTo(proj.X(0), proj.Y(logC));
    ctx.lineTo(proj.X(xMax), proj.Y(logC + state.s * xMax));
    ctx.stroke();
    ctx.restore();

    // Right mini-preview of the set + selected window
    const mRect = {x: rightCol, y: plotBox.t, size: miniW};
    label(ctx, state.selected ? 'Selected window' : 'Click any dot', mRect.x, plotBox.t - 10, {colour: MUTED, size: 11});
    if (data.map) {
      paintRaster(ctx, data.map, 128, mRect);
      ctx.strokeStyle = LINE; ctx.strokeRect(mRect.x, mRect.y, mRect.size, mRect.size);
      if (state.selected) {
        const d = state.selected, side = Math.max(5, d.R * mRect.size);
        const wx = mRect.x + d.x0 * mRect.size, wy = mRect.y + (1 - d.y0 - d.R) * mRect.size - Math.max(0, side - d.R * mRect.size);
        ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.strokeRect(wx, wy, side, side);
      }
    } else {
      // 1/n strip
      ctx.fillStyle = PAPER; ctx.fillRect(mRect.x, mRect.y, mRect.size, 44);
      ctx.strokeStyle = LINE; ctx.strokeRect(mRect.x, mRect.y, mRect.size, 44);
      ctx.fillStyle = K[0];
      for (let n = 1; n <= 400; n++) ctx.fillRect(mRect.x + (1 / n) * mRect.size, mRect.y + 4, 1.2, 36);
      if (state.selected) {
        const d = state.selected, wx = mRect.x + d.x0 * mRect.size, ww = Math.max(4, d.R * mRect.size);
        ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.strokeRect(wx, mRect.y + 1, ww, 42);
      }
    }
    const infoY = (data.map ? mRect.y + mRect.size : mRect.y + 44) + 18;
    label(ctx, `dim_A = ${data.dimA.toFixed(3)}`, mRect.x, infoY, {colour: K[3], size: 11.5, weight: 500});
    label(ctx, `dim_B = ${data.dimB.toFixed(3)}`, mRect.x, infoY + 16, {colour: K[0], size: 11.5});
    label(ctx, `dim_L = ${data.dimL.toFixed(3)}`, mRect.x, infoY + 32, {colour: MUTED, size: 11.5});
    if (state.selected) {
      const d = state.selected;
      label(ctx, `R = ${d.R >= .01 ? d.R.toFixed(2) : d.R.toExponential(0)}`, mRect.x, infoY + 52, {colour: K[1], size: 11});
      label(ctx, `slope = ${(d.ly / Math.max(.05, d.lx)).toFixed(2)}`, mRect.x, infoY + 67, {colour: INK, size: 11});
    }
  });

  fig.canvas.addEventListener('pointerdown', e => {
    if (!plotBox || !proj) return;
    const r = fig.canvas.getBoundingClientRect();
    const px = e.clientX - r.left, py = e.clientY - r.top;
    const data = buildCloud(state.set);
    let best = 24, pick = null;
    for (const d of data.dots) {
      const dist = Math.hypot(proj.X(d.lx) - px, proj.Y(d.ly) - py);
      if (dist < best) { best = dist; pick = d; }
    }
    if (pick) { state.selected = pick; fig.redraw(); }
  });

  const controls = el.querySelector('.fig-controls');
  const pickSet = choice(controls, [['gasket', 'Gasket'], ['mcmullen', '2 × 3 carpet'], ['sequence', 'Sequence 1/n']], state.set, v => {
    state.set = v; state.selected = null;
    const d = buildCloud(v);
    state.s = Number(d.dimA.toFixed(3)); sS.setValue(state.s);
    fig.redraw(); report();
  }, 'Set');
  const sS = slider(controls, {label: 'Ceiling slope <i class="k4">s</i>', min: .3, max: 2.0, step: .01, value: state.s,
    format: v => v.toFixed(2), oninput: v => { state.s = v; fig.redraw(); report(); }});
  const sC = slider(controls, {label: 'Constant <i>C</i>', min: .5, max: 5, step: .1, value: state.C,
    format: v => v.toFixed(1), oninput: v => { state.C = v; fig.redraw(); report(); }});

  const outs = readout(el, [['above', 'Windows breaching ceiling'], ['verdict', 'Status']]);
  const report = () => {
    const data = buildCloud(state.set), logC = Math.log10(state.C);
    const above = data.dots.filter(d => d.ly > logC + state.s * d.lx + 1e-6).length;
    outs.above.textContent = `${above} of ${data.dots.length}`;
    outs.verdict.textContent = state.s < data.dimA - .02 ? `s < dim_A (${data.dimA.toFixed(3)}): crowded windows escape` : above === 0 ? 'trapped under one constant C' : 'raise C to absorb finite-scale jitter';
  };
  report();

  return {
    set(o) {
      if (o.set !== undefined) { state.set = o.set; pickSet.select(o.set); state.selected = null; }
      if (o.s !== undefined) { state.s = o.s; sS.setValue(o.s); }
      if (o.C !== undefined) { state.C = o.C; sC.setValue(o.C); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
