// Chapter 4: Approximate squares visual + live digit tape synced with countApproximateSquares & approximateSquareFormula.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {squareLevel, countApproximateSquares, approximateSquareFormula, rasterCarpet} from '../engine.mjs';
import {getOwnCarpet, paintRaster} from './shared.mjs';

export function build(el, {K: lvlK = 1, k: lvlk = 4, col = 'thick'} = {}) {
  const state = {K: lvlK, k: lvlk, col, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .34, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const c = getOwnCarpet();
    const K0 = state.K, k0 = Math.max(K0 + 1, state.k);
    const L = squareLevel(c, K0), l = squareLevel(c, k0);
    const pad = 14, gap = 22, leftW = Math.floor((w - 2 * pad - gap) * .48);
    const rightX = pad + leftW + gap, rightW = w - rightX - pad;

    // ---- Left: Level-K pancake (width m^-K, height n^-K) sliced by levels K+1..L into approximate squares ----
    label(ctx, `Level-${K0} pancake (m⁻${K0} × n⁻${K0}) sliced to side n⁻${K0}`, pad, 16, {colour: INK, size: 12, weight: 600});
    const panX = pad, panY = 34, panW = leftW;
    const aspect = (c.m ** K0) / (c.n ** K0); // height / width of level-K cell
    const panH = Math.max(64, Math.min(h - 76, Math.round(panW * Math.max(.32, Math.min(.75, aspect * 1.15)))));

    // Draw the pancake interior by painting a strip of the carpet inside one level-K cell
    // Choose a column of densest or sparsest type for level K+1..L
    const densestCol = c.counts.indexOf(c.max), sparsestCol = c.counts.indexOf(c.min);
    const pickCol = state.col === 'thick' ? densestCol : sparsestCol;
    const nStrips = c.m ** (L - K0);
    // Render the carpet (rescaled to fill pancake) using the full pattern
    const grid = rasterCarpet(c, 0, 0, 1, 128);
    const small = document.createElement('canvas'); small.width = small.height = 128;
    const sc = small.getContext('2d'), im = sc.createImageData(128, 128);
    for (let i = 0; i < 128 * 128; i++) {
      const on = grid[i];
      im.data[4 * i] = on ? 49 : 255; im.data[4 * i + 1] = on ? 94 : 254; im.data[4 * i + 2] = on ? 180 : 250; im.data[4 * i + 3] = 255;
    }
    sc.putImageData(im, 0, 0);
    ctx.save(); ctx.imageSmoothingEnabled = false;
    ctx.drawImage(small, panX, panY, panW, panH);
    ctx.restore();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.strokeRect(panX, panY, panW, panH);

    // Vertical column slices for levels K+1..L
    const stripW = panW / nStrips;
    ctx.strokeStyle = 'rgba(32,38,42,.22)'; ctx.lineWidth = 1;
    for (let s = 1; s < nStrips; s++) {
      ctx.beginPath(); ctx.moveTo(panX + s * stripW, panY); ctx.lineTo(panX + s * stripW, panY + panH); ctx.stroke();
    }
    // Highlight the chosen approximate square (one strip of width m^-L ≈ n^-K)
    let chosenIdx = 0;
    for (let d = 0; d < L - K0; d++) chosenIdx = chosenIdx * c.m + pickCol;
    const sx = panX + chosenIdx * stripW;
    ctx.fillStyle = 'rgba(161, 76, 35, .14)'; ctx.fillRect(sx, panY, stripW, panH);
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2.4; ctx.strokeRect(sx, panY, stripW, panH);
    label(ctx, `approx. square (${state.col === 'thick' ? 'dense' : 'sparse'} col)`, panX, panY + panH + 18, {colour: K[1], size: 11.5, weight: 500});
    label(ctx, `width m⁻${L} ≈ n⁻${K0} = height`, panX, panY + panH + 34, {colour: MUTED, size: 11});

    // ---- Right: Level-by-level digit tape [1..K | K+1..L | L+1..k | k+1..l] ----
    label(ctx, `Digit tape · levels 1 … l = ${l}  (L = ${L})`, rightX, 16, {colour: INK, size: 12, weight: 600});
    const totalCols = Math.max(l, 1);
    const cellW = Math.min(44, Math.floor((rightW - 10) / totalCols));
    const tapeW = cellW * totalCols;
    const tapeY = 48, rowH = 32;

    // Zone definitions
    const colCount = state.col === 'thick' ? c.max : c.min;
    const zoneColor = j => {
      if (j <= K0) return {bg: '#ecebe4', fg: MUTED, col: 'fixed', row: 'fixed', mult: '1'};
      if (j <= Math.min(L, k0)) return {bg: 'rgba(161,76,35,.15)', fg: K[1], col: 'fixed', row: 'free', mult: String(colCount)};
      if (j <= k0) return {bg: 'rgba(43,124,108,.15)', fg: K[2], col: 'free', row: 'free', mult: String(c.N)};
      if (j <= L) return {bg: '#ecebe4', fg: MUTED, col: 'fixed', row: '—', mult: '1'};
      return {bg: 'rgba(49,94,180,.15)', fg: K[0], col: 'free', row: '—', mult: String(c.M)};
    };

    label(ctx, 'col', rightX - 2, tapeY + 19, {align: 'right', colour: MUTED, size: 10.5});
    label(ctx, 'row', rightX - 2, tapeY + rowH + 19, {align: 'right', colour: MUTED, size: 10.5});
    label(ctx, '×', rightX - 2, tapeY + 2 * rowH + 18, {align: 'right', colour: INK, size: 11, weight: 600});

    for (let j = 1; j <= totalCols; j++) {
      const z = zoneColor(j), bx = rightX + 4 + (j - 1) * cellW;
      label(ctx, String(j), bx + cellW / 2, tapeY - 8, {align: 'center', colour: j === K0 || j === L || j === k0 || j === l ? INK : MUTED, size: 10.5, weight: j === L || j === k0 ? 600 : 400});
      ctx.fillStyle = z.bg;
      ctx.fillRect(bx, tapeY, cellW - 2, rowH - 2);
      ctx.fillRect(bx, tapeY + rowH, cellW - 2, rowH - 2);
      ctx.strokeStyle = LINE; ctx.lineWidth = 1;
      ctx.strokeRect(bx, tapeY, cellW - 2, rowH - 2);
      ctx.strokeRect(bx, tapeY + rowH, cellW - 2, rowH - 2);
      label(ctx, z.col === 'fixed' ? '●' : '○', bx + cellW / 2 - 1, tapeY + 19, {align: 'center', colour: z.col === 'fixed' ? INK : z.fg, size: 13});
      label(ctx, z.row === 'fixed' ? '●' : z.row === 'free' ? '○' : '·', bx + cellW / 2 - 1, tapeY + rowH + 19, {align: 'center', colour: z.row === 'fixed' ? INK : z.fg, size: 13});
      label(ctx, z.mult, bx + cellW / 2 - 1, tapeY + 2 * rowH + 18, {align: 'center', colour: z.fg, size: 12, weight: 600});
    }

    // Legend & formula breakdown below tape
    const legY = tapeY + 2 * rowH + 38;
    label(ctx, '● locked by large square   ○ free inside small square', rightX + 4, legY, {colour: MUTED, size: 11});
    const formulaText = k0 >= L
      ? `k ≥ L:  ${colCount}^(${L - K0}) · ${c.N}^(${k0 - L}) · ${c.M}^(${l - k0})   [middle zone open]`
      : `k ≤ L:  ${colCount}^(${k0 - K0}) · ${c.M}^(${l - L})   [middle zone gone → pure dim_A!]`;
    label(ctx, formulaText, rightX + 4, legY + 22, {colour: k0 <= L ? K[3] : INK, size: 12, weight: 600});
    label(ctx, `Ochre: col locked, row free (${colCount})  ·  Green: both free (${c.N})  ·  Blue: col free (${c.M})`, rightX + 4, legY + 44, {colour: MUTED, size: 11});
  });

  const controls = el.querySelector('.fig-controls');
  const pickCol = choice(controls, [['thick', 'Fullest column'], ['thin', 'Sparsest column']], state.col, v => {
    state.col = v; fig.redraw(); report();
  }, 'Column choice');
  const sK = slider(controls, {label: 'Large level <i>K</i>', min: 1, max: 3, step: 1, value: state.K,
    format: v => `<i>K</i> = ${v}`,
    oninput: v => { state.K = v; if (state.k <= v) { state.k = v + 1; sk.setValue(state.k); } fig.redraw(); report(); }});
  const sk = slider(controls, {label: 'Small level <i>k</i>', min: 2, max: 5, step: 1, value: state.k,
    format: v => `<i>k</i> = ${v}`,
    oninput: v => { state.k = Math.max(state.K + 1, v); sk.setValue(state.k); fig.redraw(); report(); }});

  const outs = readout(el, [['enum', 'Exact max count (enumerated)'], ['form', 'Product formula'], ['regime', 'Regime (θ = K/k)']]);
  const report = () => {
    const c = getOwnCarpet(), K0 = state.K, k0 = Math.max(K0 + 1, state.k), L = squareLevel(c, K0);
    const exact = countApproximateSquares(c, K0, k0), form = approximateSquareFormula(c, K0, k0);
    outs.enum.textContent = fmt(exact);
    outs.form.textContent = fmt(form);
    const theta = K0 / k0, corner = Math.log(c.m) / Math.log(c.n);
    outs.regime.textContent = k0 >= L ? `θ = ${theta.toFixed(2)} ≤ ${corner.toFixed(2)} (middle N factor active)` : `θ = ${theta.toFixed(2)} > ${corner.toFixed(2)} (pure Assouad)`;
  };
  document.addEventListener('zoomcarpet', () => { fig.redraw(); report(); });
  report();

  return {
    set(o) {
      if (o.K !== undefined) { state.K = o.K; sK.setValue(o.K); }
      if (o.k !== undefined) { state.k = o.k; sk.setValue(o.k); }
      if (o.col !== undefined) { state.col = o.col; pickCol.select(o.col); }
      fig.redraw(); report();
    }
  };
}
