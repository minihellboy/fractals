// Chapter 6: Overlap zoom for Fraser's three-map IFS x ↦ αx, βx, γx + 1 − γ, and covered share up to ×10^60.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {rasterOverlap, overlapShare, similarityDimension} from '../engine.mjs';
import {superscript} from './shared.mjs';

const GAMMA = 1 / 4, MAX = 60;
const SYSTEMS = {
  free: {label: 'α = ⅓, β = ¼', ratios: [1 / 3, 1 / 4]},
  tied: {label: 'α = ¼, β = ⅛', ratios: [1 / 4, 1 / 8]}
};
let SHARES = null;
const getShares = () => {
  if (!SHARES) {
    SHARES = Object.fromEntries(Object.entries(SYSTEMS).map(([k, s]) =>
      [k, Array.from({length: MAX + 1}, (_, j) => overlapShare(...s.ratios, GAMMA, j * Math.LN10))]
    ));
  }
  return SHARES;
};

export function build(el, {kind = 'free', j = 0} = {}) {
  const state = {kind, j, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .42, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const [alpha, beta] = SYSTEMS[state.kind].ratios;
    const shares = getShares();
    const pad = 14, gap = 24;
    const leftW = Math.floor((w - 2 * pad - gap) * .6);
    const rightX = pad + leftW + gap;

    // Left: top whole set + zoom trapezoid + enlarged window [0, 10^-j]
    const topY = 28, topH = Math.max(26, Math.round(h * .16));
    const botY = Math.round(h * .46), botH = Math.max(60, h - botY - 30);
    const marks = (row, x, y, width, height) => {
      const step = width / row.length;
      ctx.fillStyle = K[0];
      for (let k = 0; k < row.length; k++) if (row[k]) ctx.fillRect(x + k * step, y, Math.max(1, step + .25), height);
    };
    const edge = pad + Math.max(3, leftW * 10 ** -state.j);
    ctx.fillStyle = 'rgba(49,94,180,.07)'; ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(pad, topY + topH); ctx.lineTo(edge, topY + topH);
    ctx.lineTo(pad + leftW, botY); ctx.lineTo(pad, botY); ctx.closePath(); ctx.fill(); ctx.stroke();

    marks(rasterOverlap(alpha, beta, GAMMA, 0, 500), pad, topY, leftW, topH);
    marks(rasterOverlap(alpha, beta, GAMMA, state.j * Math.LN10, 512), pad, botY, leftW, botH);
    ctx.strokeStyle = LINE; ctx.strokeRect(pad, topY, leftW, topH); ctx.strokeRect(pad, botY, leftW, botH);

    // Outer-half ochre bracket
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(pad + leftW / 2, botY + botH + 5); ctx.lineTo(pad + leftW / 2, botY + botH + 11);
    ctx.lineTo(pad + leftW, botY + botH + 11); ctx.lineTo(pad + leftW, botY + botH + 5); ctx.stroke();
    label(ctx, 'The set in [0, 1]', pad, 18, {colour: MUTED, size: 11.5});
    label(ctx, `Window [0, 10${superscript(-state.j)}] enlarged`, pad, botY - 8, {colour: INK, size: 12, weight: 500});
    label(ctx, 'outer half (covered share counted here)', pad + leftW, botY + botH + 24, {align: 'right', colour: K[1], size: 10.5});

    // Right: covered share vs magnification plot
    const pBox = {l: rightX + 34, r: w - pad, t: 28, b: h - 30};
    const P = axes(ctx, pBox, {x0: 0, x1: MAX, y0: 0, y1: 1.06});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
    for (const tx of [0, 20, 40, 60]) label(ctx, `10${superscript(tx)}`, P.X(tx), pBox.b + 14, {align: 'center', size: 10});
    for (const [ty, lab] of [[.5, '50%'], [1, '100%']]) label(ctx, lab, pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 10});
    label(ctx, 'Share of outer half covered', pBox.l, 18, {colour: INK, size: 11.5, weight: 500});

    const drawCurve = (k, col, thick) => {
      ctx.strokeStyle = col; ctx.lineWidth = thick; ctx.beginPath();
      shares[k].forEach((s, i) => i ? ctx.lineTo(P.X(i), P.Y(s)) : ctx.moveTo(P.X(i), P.Y(s)));
      ctx.stroke();
    };
    drawCurve('tied', '#8d969f', 1.6);
    drawCurve('free', K[0], 2.2);
    const curS = shares[state.kind][state.j];
    ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(P.X(state.j), P.Y(curS), 5, 0, 7); ctx.fill();
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(SYSTEMS).map(([k, v]) => [k, v.label]), state.kind, v => {
    state.kind = v; fig.redraw(); report();
  }, 'Contraction ratios');
  const sJ = slider(controls, {label: 'Magnification', min: 0, max: MAX, step: 1, value: state.j, play: 10,
    format: v => `× 10${superscript(v)}`, oninput: v => { state.j = v; fig.redraw(); report(); }});

  const outs = readout(el, [['share', 'Outer half covered'], ['moran', 'Similarity dim bound'], ['dimA', 'Exact dim<sub>A</sub>']]);
  const report = () => {
    const [alpha, beta] = SYSTEMS[state.kind].ratios;
    const share = getShares()[state.kind][state.j];
    outs.share.textContent = `${Math.round(100 * share)}%`;
    outs.moran.textContent = similarityDimension([alpha, beta, GAMMA]).toFixed(3);
    outs.dimA.textContent = state.kind === 'free' ? '1.000 (WSP fails)' : `= dim_H ≤ ${similarityDimension([alpha, beta, GAMMA]).toFixed(3)} (WSP holds)`;
  };
  report();

  return {
    set(o) {
      if (o.kind !== undefined) { state.kind = o.kind; pick.select(o.kind); }
      if (o.j !== undefined) { state.j = o.j; sJ.setValue(o.j); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
