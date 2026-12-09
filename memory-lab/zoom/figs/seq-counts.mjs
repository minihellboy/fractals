// Chapter 2: Covering count log-log plot comparing whole set (box dim), shrinking windows (Assouad dim), and 2^-n.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {fitLine} from '../../exhibit.mjs';
import {sequenceCover, sequenceGap, expCover} from '../engine.mjs';

export function build(el, {p = 1} = {}) {
  const state = {p, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const compute = p => {
    const whole = [], local = [], geom = [];
    for (let k = 4; k <= 16; k++) {
      const r = 2 ** -k;
      whole.push({x: Math.log10(1 / r), y: Math.log10(sequenceCover(p, 0, 1, r))});
      geom.push({x: Math.log10(1 / r), y: Math.log10(expCover(0, 1, r))});
    }
    for (let j = 2; j <= 14; j++) {
      const Rj = 2 ** (-j * p), r = sequenceGap(p, Rj);
      local.push({x: Math.log10(Rj / r), y: Math.log10(sequenceCover(p, 0, Rj, r))});
    }
    return {whole, local, geom};
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .64, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const {whole, local, geom} = compute(state.p);
    const bx = {l: 44, r: w - 16, t: 22, b: h - 32};
    const allX = [...whole, ...local].map(q => q.x), allY = [...whole, ...local].map(q => q.y);
    const xMax = Math.max(4.5, Math.ceil(Math.max(...allX))), yMax = Math.max(3.5, Math.ceil(Math.max(...allY)));
    const P = axes(ctx, bx, {x0: 0, x1: xMax, y0: 0, y1: yMax});

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let x = 1; x <= xMax; x++) { ctx.beginPath(); ctx.moveTo(P.X(x), bx.t); ctx.lineTo(P.X(x), bx.b); ctx.stroke(); }
    for (let y = 1; y <= yMax; y++) { ctx.beginPath(); ctx.moveTo(bx.l, P.Y(y)); ctx.lineTo(bx.r, P.Y(y)); ctx.stroke(); }
    ctx.strokeStyle = LINE;
    ctx.beginPath(); ctx.moveTo(bx.l, bx.t); ctx.lineTo(bx.l, bx.b); ctx.lineTo(bx.r, bx.b); ctx.stroke();
    for (let x = 0; x <= xMax; x++) label(ctx, String(x), P.X(x), bx.b + 14, {align: 'center', size: 11});
    for (let y = 0; y <= yMax; y++) label(ctx, String(y), bx.l - 6, P.Y(y) + 4, {align: 'right', size: 11});
    label(ctx, 'log₁₀(R / r) →', bx.r, h - 4, {align: 'right', size: 11});
    label(ctx, 'log₁₀ N', bx.l, bx.t - 8, {colour: INK, size: 11.5, weight: 500});

    const trace = (pts, col, tag) => {
      ctx.strokeStyle = col; ctx.lineWidth = 2.2; ctx.beginPath();
      pts.forEach((q, i) => i ? ctx.lineTo(P.X(q.x), P.Y(q.y)) : ctx.moveTo(P.X(q.x), P.Y(q.y)));
      ctx.stroke();
      ctx.fillStyle = col;
      for (const q of pts) { ctx.beginPath(); ctx.arc(P.X(q.x), P.Y(q.y), 2.8, 0, 7); ctx.fill(); }
      const last = pts.at(-1);
      label(ctx, tag, P.X(last.x) - 4, P.Y(last.y) - 8, {align: 'right', colour: col, size: 11, weight: 500});
    };
    trace(local, K[1], 'shrinking windows (slope 1)');
    trace(whole, K[0], `whole set (slope ${(1 / (1 + state.p)).toFixed(2)})`);
    trace(geom, K[2], '2⁻ⁿ (logarithmic, slope 0)');
  });

  const controls = el.querySelector('.fig-controls');
  const sP = slider(controls, {label: 'Power <i class="k2">p</i>', min: .5, max: 3, step: .25, value: state.p,
    format: v => `<i>p</i> = ${v}`, oninput: v => { state.p = v; fig.redraw(); report(); }});
  const outs = readout(el, [['box', 'Whole-set slope (dim<sub>B</sub>)'], ['local', 'Shrinking-window slope (dim<sub>A</sub>)']]);
  const report = () => {
    const {whole, local} = compute(state.p);
    outs.box.textContent = `${fitLine(whole.slice(-8)).slope.toFixed(3)} · exact ${(1 / (1 + state.p)).toFixed(3)}`;
    outs.local.textContent = `${fitLine(local.slice(-8)).slope.toFixed(3)} · exact 1.000`;
  };
  report();

  return {
    set(o) { if (o.p !== undefined) { state.p = o.p; sP.setValue(o.p); fig.redraw(); report(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
