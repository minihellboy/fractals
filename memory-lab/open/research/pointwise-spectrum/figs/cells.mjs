// The two counting rules on a set without a rule (a square cut into four again and again, each part kept by chance).
// mode "window": the cells stay, the window around a point of the set shrinks; the count cannot go up.
// mode "grain": the window stays, the cells are halved; the occupied share of the cells cannot go up.
import {canvasIn, slider, readout, K, INK, LINE} from '../../../../article.mjs';
import {dust, dustCells} from '../engine.mjs';

const LEVELS = 6, FINE = 2 ** LEVELS, CELLS = dust(LEVELS);
// the point of the set that is closest to the middle of the square: the centre of the windows
const [ci, cj] = CELLS.reduce((best, c) => Math.hypot(c[0] - 31.5, c[1] - 31.5) < Math.hypot(best[0] - 31.5, best[1] - 31.5) ? c : best);
const CX = (ci + .5) / FINE, CY = (cj + .5) / FINE;

export function build(el, {mode = 'window', value} = {}) {
  const windowMode = mode === 'window';
  const state = {value: value ?? (windowMode ? 6 : 3), lit: null};
  el.classList.add('cells-figure');
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  const level = () => windowMode ? 4 : state.value, half = () => windowMode ? state.value / 16 : 2;
  const count = () => dustCells(CELLS, LEVELS, level(), {cx: CX, cy: CY, R: half()});

  const fig = canvasIn(el.querySelector('.fig-canvas'), 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const pad = 3, S = w - 2 * pad, n = 2 ** level(), cell = S / n, fine = S / FINE, X = x => pad + x * S, Y = y => pad + (1 - y) * S;
    // the occupied cells
    ctx.fillStyle = K[2]; ctx.globalAlpha = state.lit === 'N' ? .5 : .3;
    for (const key of count()) ctx.fillRect(pad + Math.floor(key / 4096) * cell, Y((key % 4096 + 1) / n), cell, cell);
    ctx.globalAlpha = 1;
    // the grid of the cells
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath();
    for (let i = 0; i <= n; i++) { const p = Math.round(pad + i * cell) + .5; ctx.moveTo(p, pad); ctx.lineTo(p, pad + S); ctx.moveTo(pad, p); ctx.lineTo(pad + S, p); }
    ctx.stroke();
    // the set
    ctx.fillStyle = INK;
    for (const [i, j] of CELLS) ctx.fillRect(pad + i * fine + .6, Y((j + 1) / FINE) + .6, fine - 1.2, fine - 1.2);
    if (windowMode) {
      const R = half(), x0 = Math.max(0, CX - R), x1 = Math.min(1, CX + R), y0 = Math.max(0, CY - R), y1 = Math.min(1, CY + R);
      ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'R' ? 3.6 : 2.2; ctx.strokeRect(X(x0), Y(y1), X(x1) - X(x0), Y(y0) - Y(y1));
      ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(CX), Y(CY), 5, 0, 7); ctx.fill();
    } else {
      ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'r' ? 3.6 : 2.2; ctx.strokeRect(pad + 1, pad + 1, cell - 1, cell - 1);
    }
  });

  const outs = readout(el, windowMode ? [['N', 'Occupied cells in the window <i class="k3">N</i> =']] : [['N', 'Occupied cells <i class="k3">N</i> ='], ['share', 'Occupied share']]);
  const report = () => {
    const N = count().size;
    outs.N.textContent = windowMode ? N : `${N} of ${4 ** level()}`;
    if (!windowMode) outs.share.textContent = `${(100 * N / 4 ** level()).toFixed(0)} %`;
  };
  const s = slider(el.querySelector('.fig-controls'), windowMode
    ? {label: 'Window <i class="k1">R</i>', min: 1, max: 8, step: 1, value: state.value, format: v => `${v} cell${v > 1 ? 's' : ''}`, oninput: v => { state.value = v; report(); fig.redraw(); }}
    : {label: 'Cell size <i class="k2">r</i>', min: 2, max: 5, step: 1, value: state.value, format: v => `1/${2 ** v}`, oninput: v => { state.value = v; report(); fig.redraw(); }});
  report();
  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);
  return {
    set(o) { if (o.value !== undefined) { state.value = o.value; s.setValue(o.value); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
