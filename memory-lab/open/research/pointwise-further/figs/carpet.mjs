// The spectrum at a point of a Bedford–McMullen carpet (2 columns, 3 rows; two kept cells in the left column, one in
// the right). Left: the carpet. Right, over θ: the spectrum at a point whose column digits have the left column with
// the share q in every long window, the Assouad spectrum of the whole carpet, and the two dimensions of the carpet.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../../../article.mjs';
import {CARPET, carpetCells, carpetSpectrum, carpetWhole} from '../engine.mjs';

const CELLS = carpetCells(CARPET, 4), FIRST = carpetCells(CARPET, 1);

export function build(el, {q = .667} = {}) {
  const state = {q, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  const mean = () => state.q * CARPET.top;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .52, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const compact = w < 520, S = Math.min(h - 10, w * .4), ox = 5, oy = 5;
    // the carpet
    ctx.fillStyle = K[0]; ctx.globalAlpha = .1;
    for (const [x, y, cw, ch] of FIRST) ctx.fillRect(ox + x * S, oy + (1 - y - ch) * S, cw * S, ch * S);
    ctx.globalAlpha = 1; ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath();
    ctx.moveTo(ox + S / 2, oy); ctx.lineTo(ox + S / 2, oy + S); for (const y of [1 / 3, 2 / 3]) { ctx.moveTo(ox, oy + y * S); ctx.lineTo(ox + S, oy + y * S); }
    ctx.stroke();
    ctx.fillStyle = INK;
    for (const [x, y, cw, ch] of CELLS) ctx.fillRect(ox + x * S, oy + (1 - y - ch) * S, Math.max(1, cw * S), Math.max(.8, ch * S));
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(ox + .5, oy + .5, S - 1, S - 1);
    // the plot
    const B = {l: ox + S + 44, r: w - 10, t: 14, b: h - 34}, A = axes(ctx, B, {x0: 0, x1: 1, y0: .95, y1: 1.72}), c = CARPET;
    ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    for (const [y, text] of [[1, '1'], [c.box, '1.37'], [c.assouad, '1.63']]) {
      label(ctx, text, B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
      ctx.beginPath(); ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); ctx.stroke();
    }
    for (const x of [0, .5, 1]) label(ctx, String(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'γ', A.X(c.gamma), B.b + 16, {align: 'center', colour: INK, font: SERIF, size: 14});
    label(ctx, 'θ', B.r - 6, B.b + 30, {align: 'right', colour: INK, font: SERIF, size: 15});
    ctx.setLineDash([2, 4]); ctx.beginPath(); ctx.moveTo(A.X(c.gamma), B.t); ctx.lineTo(A.X(c.gamma), B.b); ctx.stroke(); ctx.setLineDash([]);
    if (!compact) {
      label(ctx, 'Assouad dimension of the carpet', B.r - 6, A.Y(c.assouad) - 6, {align: 'right', size: 11});
      label(ctx, 'box-counting dimension', B.r - 6, A.Y(c.box) + 14, {align: 'right', size: 11});
    }
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t, B.r - B.l, B.b - B.t); ctx.clip();
    const curve = f => { ctx.beginPath(); for (let i = 1; i <= 199; i++) { const t = i / 200; i > 1 ? ctx.lineTo(A.X(t), A.Y(f(t))) : ctx.moveTo(A.X(t), A.Y(f(t))); } ctx.stroke(); };
    ctx.setLineDash([5, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1.4; curve(t => carpetWhole(c, t)); ctx.setLineDash([]);
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'curve' ? 4 : 2.6; curve(t => carpetSpectrum(c, mean(), t));
    ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(A.X(.985), A.Y(carpetSpectrum(c, mean(), .985)), 5, 0, 7); ctx.fill();
    ctx.restore();
    if (!compact && state.q < .9) label(ctx, 'the whole carpet', A.X(.3), A.Y(carpetWhole(c, .3)) - 8, {align: 'right', size: 11});
  });

  const outs = readout(el, [['value', 'Spectrum at the point for <i>θ</i> ≥ γ ='], ['top', 'Pointwise Assouad dimension at a typical point ='], ['box', 'Box-counting dimension =']]);
  const report = () => { outs.value.textContent = carpetSpectrum(CARPET, mean(), .9).toFixed(3); outs.top.textContent = CARPET.assouad.toFixed(3); outs.box.textContent = CARPET.box.toFixed(3); };
  const qs = slider(el.querySelector('.fig-controls'), {label: 'Share of the left column in the windows', min: 0, max: 1, step: .001, value: state.q, format: v => v.toFixed(2), play: 9,
    oninput: v => { state.q = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) { if (o.q !== undefined) { state.q = o.q; qs.setValue(o.q); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
