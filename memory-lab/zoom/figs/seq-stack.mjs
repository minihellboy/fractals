// Chapter 2: Six-row stack of zooms of 1/n^p with interactive mesh r and the fusion boundary x*(r).
import {canvasIn, slider, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {sequenceIndex, sequenceGap, sequenceCover, sequenceFusion} from '../engine.mjs';

const ROWS = 6;
const LABELS = ['[0, 1]', '[0, ¼]', '[0, 1/16]', '[0, 1/64]', '[0, 1/256]', '[0, 1/1024]'];

export function build(el, {p = 1, row = 3} = {}) {
  const state = {p, row, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .66, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const left = Math.min(92, Math.max(70, Math.floor(w * .17))), width = w - left - 14;
    const top = 16, bar = Math.max(20, Math.floor((h - 32) / (ROWS * 1.9)));
    const pitch = (h - 2 * top - bar) / (ROWS - 1);

    const Rwin = 4 ** -state.row;
    const rMesh = sequenceGap(state.p, Rwin);
    const xCut = sequenceFusion(state.p, rMesh);

    for (let j = 0; j < ROWS; j++) {
      const R = 4 ** -j, y = top + j * pitch;
      if (j < ROWS - 1) {
        ctx.fillStyle = 'rgba(49,94,180,.06)'; ctx.strokeStyle = LINE; ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(left, y + bar); ctx.lineTo(left + width / 4, y + bar);
        ctx.lineTo(left + width, y + pitch); ctx.lineTo(left, y + pitch); ctx.closePath(); ctx.fill(); ctx.stroke();
      }

      // Shade fused zone [0, min(R, xCut)] in ochre wash
      const fusedW = Math.min(1, xCut / R) * width;
      if (fusedW > 0) {
        ctx.fillStyle = state.lit === 'cut' ? 'rgba(161, 76, 35, .28)' : 'rgba(161, 76, 35, .15)';
        ctx.fillRect(left, y, fusedW, bar);
      }

      // Draw sequence points: ochre left of xCut (fused), blue right of xCut (isolated)
      for (let n = sequenceIndex(state.p, R), drawn = 0; ; n++, drawn++) {
        const val = n ** -state.p, x = val / R * width, next = (n + 1) ** -state.p / R * width;
        const fused = val <= xCut;
        ctx.fillStyle = fused ? K[1] : K[0];
        if (x - next < 1.1 || drawn > 5000) { ctx.fillRect(left, y, x, bar); break; }
        ctx.fillRect(left + x - .7, y, 1.4, bar);
      }

      // Fusion boundary vertical purple marker when inside this row
      if (xCut > 0 && xCut < R) {
        const cx = left + (xCut / R) * width;
        ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'cut' ? 2.8 : 1.8;
        ctx.setLineDash([3, 2]);
        ctx.beginPath(); ctx.moveTo(cx, y - 3); ctx.lineTo(cx, y + bar + 3); ctx.stroke();
        ctx.setLineDash([]);
        if (j === 0 || j === state.row) label(ctx, 'x*', cx + 3, y - 4, {colour: K[3], size: 11, weight: 600});
      }

      ctx.strokeStyle = j === state.row ? K[1] : LINE; ctx.lineWidth = j === state.row ? 2 : 1;
      ctx.strokeRect(left, y, width, bar);
      label(ctx, LABELS[j], 8, y + bar / 2 + 4, {colour: j === state.row ? K[1] : MUTED, size: 11.5, weight: j === state.row ? 600 : 400});
    }
  });

  const controls = el.querySelector('.fig-controls');
  const sP = slider(controls, {label: 'Power <i class="k2">p</i>', min: .5, max: 3, step: .25, value: state.p,
    format: v => `<i>p</i> = ${v}`, oninput: v => { state.p = v; fig.redraw(); report(); }});
  const sRow = slider(controls, {label: 'Window [0, <i>R</i>]', min: 0, max: 5, step: 1, value: state.row, play: 7,
    format: v => LABELS[v], oninput: v => { state.row = v; fig.redraw(); report(); }});

  const outs = readout(el, [['gap', 'Mesh <i>r</i> = largest gap'], ['need', 'Intervals needed'], ['solid', 'Solid segment would need']]);
  const report = () => {
    const R = 4 ** -state.row, gap = sequenceGap(state.p, R), N = sequenceCover(state.p, 0, R, gap);
    outs.gap.textContent = `${(100 * gap / R).toFixed(gap / R < .01 ? 2 : 1)}% of window`;
    outs.need.textContent = fmt(N);
    outs.solid.textContent = fmt(Math.ceil(R / gap));
  };
  report();

  return {
    set(o) {
      if (o.p !== undefined) { state.p = o.p; sP.setValue(o.p); }
      if (o.row !== undefined) { state.row = o.row; sRow.setValue(o.row); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
