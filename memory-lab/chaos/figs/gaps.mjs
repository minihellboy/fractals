// The doublings come faster and faster. R_n is the r where the loop of length 2ⁿ runs through x = ½ (computed by
// Newton's method in the engine). Left: the gaps R_n − R_{n−1} on a logarithmic scale: a straight line, because each
// gap is about δ times shorter than the one before. Right: the ratio of two neighbouring gaps, which settles at δ.
import {canvasIn, animate, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {MAPS, DELTA, superstable, cascadeTable} from '../engine-cascade.mjs';

export function build(el, {count = 12} = {}) {
  const rows = cascadeTable(superstable(MAPS.logistic, count)).filter(o => o.n >= 1);
  const state = {shown: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .42, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const k = Math.min(rows.length, Math.floor(state.shown));
    // left: gaps, log scale
    const A = {l: 50, r: w * .5 - 16, t: 14, b: h - 30}, lo = -8, hi = 2;
    const X = n => A.l + (n - .5) / (rows.length) * (A.r - A.l), Y = v => A.b - (Math.log10(v) - lo) / (hi - lo) * (A.b - A.t);
    ctx.strokeStyle = LINE; ctx.strokeRect(A.l, A.t, A.r - A.l, A.b - A.t);
    const sup = e => String(e).split('').map(c => c === '-' ? '⁻' : '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join('');
    for (let e = lo; e <= hi; e += 2) label(ctx, e === 0 ? '1' : `10${sup(e)}`, A.l - 6, Y(10 ** e) + 4, {align: 'right', size: 11});
    const bw = (A.r - A.l) / rows.length * .55;
    for (let i = 0; i < k; i++) {
      const o = rows[i]; ctx.fillStyle = state.lit === 'gap' ? K[1] : K[0];
      ctx.fillRect(X(o.n) - bw / 2, Y(o.gap), bw, A.b - Y(o.gap));
    }
    for (let i = 0; i < rows.length; i += 2) label(ctx, String(rows[i].n), X(rows[i].n), A.b + 15, {align: 'center', size: 11});
    label(ctx, 'gap Rₙ − Rₙ₋₁', A.r - 6, A.t + 14, {align: 'right', colour: K[1]});
    label(ctx, 'n →', A.r, h - 6, {align: 'right'});
    // right: ratios
    const B = {l: w * .5 + 44, r: w - 10, t: 14, b: h - 30}, y0 = 4.6, y1 = 4.75;
    const XB = n => B.l + (n - 1.5) / (rows.length - 1) * (B.r - B.l), YB = v => B.b - (Math.min(y1, Math.max(y0, v)) - y0) / (y1 - y0) * (B.b - B.t);
    ctx.strokeStyle = LINE; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.setLineDash([5, 4]); ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'delta' ? 2.4 : 1.3; ctx.beginPath(); ctx.moveTo(B.l, YB(DELTA)); ctx.lineTo(B.r, YB(DELTA)); ctx.stroke(); ctx.setLineDash([]); ctx.lineWidth = 1;
    label(ctx, `δ = ${DELTA.toFixed(6)}…`, B.r - 6, YB(DELTA) + 14, {align: 'right', colour: K[2]});
    for (const v of [4.6, 4.65, 4.7, 4.75]) label(ctx, v.toFixed(2), B.l - 6, YB(v) + 4, {align: 'right', size: 11});
    ctx.strokeStyle = K[0]; ctx.beginPath(); let started = false;
    for (let i = 1; i < k; i++) { const o = rows[i]; if (!Number.isFinite(o.ratio)) continue; started ? ctx.lineTo(XB(o.n), YB(o.ratio)) : ctx.moveTo(XB(o.n), YB(o.ratio)); started = true; }
    ctx.stroke();
    for (let i = 1; i < k; i++) { const o = rows[i]; ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(XB(o.n), YB(o.ratio), 3.5, 0, 7); ctx.fill(); }
    for (let i = 1; i < rows.length; i += 2) label(ctx, String(rows[i].n), XB(rows[i].n), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'ratio of two gaps', B.l + 8, B.t + 14, {colour: INK});
    label(ctx, 'n →', B.r, h - 6, {align: 'right'});
  });
  const run = animate(el, dt => { state.shown += dt * 3; fig.redraw(); return state.shown < rows.length; });
  el.addEventListener('onscreen', () => { if (!state.shown) run.start(); });
  return {highlight(key) { state.lit = key; fig.redraw(); }, set() { state.shown = 0; run.start(); }};
}
