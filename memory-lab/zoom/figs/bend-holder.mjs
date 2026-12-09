// Chapter 7: Bi-Hölder pullback explosion vs snowflake cancellation (Fraser–Yu spectrum factor).
// Left: two log-scale rulers comparing target gap (r, R = r^θ) with source pullback (r^(1/α), R^(1/β)).
// Right: curve of (1/α − θ/β)/(1 − θ) on θ ∈ (0, 1).
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER, RED} from '../../article.mjs';
import {biHolderFactor} from '../engine.mjs';

const MODES = {
  bilip: {label: 'Bi-Lipschitz (1, 1)', alpha: 1, beta: 1},
  snow: {label: 'Snowflake (0.79, 0.79)', alpha: .79, beta: .79},
  holder: {label: 'Bi-Hölder (0.7, 1.3)', alpha: .7, beta: 1.3}
};

export function build(el, {alpha = .7, beta = 1.3, theta = .65} = {}) {
  const state = {alpha, beta, theta, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .44, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 16, gap = 28;
    const leftW = Math.floor((w - 2 * pad - gap) * .48);
    const rightX = pad + leftW + gap;
    const snow = Math.abs(state.alpha - state.beta) < .005;

    // ---- Left: Target vs pulled-back source log-scale rulers ----
    // Fix log10(1/r) = 6, so log10(1/R) = 6*theta; pullback gives log10(1/R') = 6*theta/beta, log10(1/r') = 6/alpha.
    label(ctx, 'Log-scale pullback of (R, r) through f⁻¹', pad, 18, {colour: INK, size: 12, weight: 600});
    const maxLog = 12;
    const rBox = {l: pad + 10, r: pad + leftW - 10, t: 36, b: h - 30};
    const S = axes(ctx, rBox, {x0: 0, x1: maxLog, y0: 0, y1: 1});
    const yT = Math.round(h * .36), yS = Math.round(h * .68);
    const Lr = 6, LR = 6 * state.theta;
    const LpR = LR / state.beta, Lpr = Lr / state.alpha;

    const drawRuler = (y, a, b, title, colA, colB, tagA, tagB) => {
      label(ctx, title, rBox.l, y - 22, {colour: MUTED, size: 11});
      ctx.strokeStyle = LINE; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(rBox.l, y); ctx.lineTo(rBox.r, y); ctx.stroke();
      const xa = S.X(Math.min(maxLog, a)), xb = S.X(Math.min(maxLog, b));
      ctx.fillStyle = 'rgba(43,124,108,.18)';
      ctx.fillRect(xa, y - 9, Math.max(2, xb - xa), 18);
      ctx.strokeStyle = K[2]; ctx.lineWidth = 2.4;
      ctx.beginPath(); ctx.moveTo(xa, y); ctx.lineTo(xb, y); ctx.stroke();
      ctx.fillStyle = colA; ctx.beginPath(); ctx.arc(xa, y, 5, 0, 7); ctx.fill();
      ctx.fillStyle = colB; ctx.beginPath(); ctx.arc(xb, y, 5, 0, 7); ctx.fill();
      label(ctx, tagA, xa, y + 18, {align: 'center', colour: colA, size: 10.5, weight: 600});
      label(ctx, tagB, xb, y + 18, {align: 'center', colour: colB, size: 10.5, weight: 600});
      label(ctx, `gap = ${(b - a).toFixed(2)}`, (xa + xb) / 2, y - 11, {align: 'center', colour: K[2], size: 10.5, weight: 600});
    };

    drawRuler(yT, LR, Lr, 'Target scales (log₁₀ 1/scale):', K[1], K[0], `R = r^θ`, 'r');
    drawRuler(yS, LpR, Lpr, 'Pulled-back source scales:', K[1], K[0], 'R^(1/β)', 'r^(1/α)');

    // Dashed pullback connectors
    ctx.strokeStyle = 'rgba(85,96,106,.35)'; ctx.lineWidth = 1; ctx.setLineDash([3, 3]);
    ctx.beginPath(); ctx.moveTo(S.X(LR), yT + 7); ctx.lineTo(S.X(Math.min(maxLog, LpR)), yS - 7); ctx.stroke();
    ctx.beginPath(); ctx.moveTo(S.X(Lr), yT + 7); ctx.lineTo(S.X(Math.min(maxLog, Lpr)), yS - 7); ctx.stroke();
    ctx.setLineDash([]);

    const factor = biHolderFactor(state.alpha, state.beta, state.theta);
    label(ctx, `Ratio of log-gaps = ${factor.toFixed(2)}×`, rBox.l, h - 10, {colour: snow ? K[2] : factor > 4 ? RED : K[3], size: 12, weight: 600});

    // ---- Right: Fraser–Yu factor (1/α − θ/β)/(1 − θ) against θ ----
    const pBox = {l: rightX + 34, r: w - pad, t: 26, b: h - 30};
    const yMax = 8;
    const P = axes(ctx, pBox, {x0: 0, x1: 1, y0: 0, y1: yMax});
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (const ty of [1, 2, 4, 6, 8]) {
      ctx.beginPath(); ctx.moveTo(pBox.l, P.Y(ty)); ctx.lineTo(pBox.r, P.Y(ty)); ctx.stroke();
      label(ctx, String(ty), pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 10});
    }
    ctx.strokeStyle = LINE;
    ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
    for (const tx of [0, .2, .4, .6, .8, 1]) label(ctx, tx.toFixed(1).replace('.0', ''), P.X(tx), pBox.b + 14, {align: 'center', size: 10});
    label(ctx, 'θ →', pBox.r, h - 4, {align: 'right', size: 10.5});
    label(ctx, 'Fraser–Yu factor (1/α − θ/β) / (1 − θ)', pBox.l, 18, {colour: state.lit === 'factor' ? K[2] : INK, size: 11.5, weight: 600});

    // Flat reference 1/α (snowflake / box bound)
    const invA = 1 / state.alpha;
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(pBox.l, P.Y(invA)); ctx.lineTo(pBox.r, P.Y(invA)); ctx.stroke();
    ctx.setLineDash([]);
    label(ctx, `1/α = ${invA.toFixed(2)}`, pBox.r - 4, P.Y(invA) - 5, {align: 'right', colour: MUTED, size: 10});

    // Curve
    ctx.save(); ctx.beginPath(); ctx.rect(pBox.l, pBox.t, pBox.r - pBox.l, pBox.b - pBox.t); ctx.clip();
    ctx.strokeStyle = snow ? K[2] : K[0]; ctx.lineWidth = 2.4; ctx.beginPath();
    for (let i = 0; i <= 180; i++) {
      const t = .985 * i / 180, y = biHolderFactor(state.alpha, state.beta, t);
      i ? ctx.lineTo(P.X(t), P.Y(y)) : ctx.moveTo(P.X(t), P.Y(y));
    }
    ctx.stroke();
    ctx.restore();

    // Active dot
    const cy = Math.min(yMax, factor);
    ctx.fillStyle = factor > yMax ? RED : K[3];
    ctx.beginPath(); ctx.arc(P.X(state.theta), P.Y(cy), 5, 0, 7); ctx.fill();
    if (!snow) label(ctx, '→ ∞ as θ → 1', pBox.r - 4, pBox.t + 14, {align: 'right', colour: RED, size: 10.5, weight: 600});
    else label(ctx, '(1 − θ) cancels!', pBox.r - 4, pBox.t + 14, {align: 'right', colour: K[2], size: 10.5, weight: 600});
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, Object.entries(MODES).map(([k, v]) => [k, v.label]), 'holder', k => {
    const m = MODES[k]; state.alpha = m.alpha; state.beta = m.beta;
    sA.setValue(state.alpha); sB.setValue(state.beta); fig.redraw(); report();
  }, 'Map preset');
  const sA = slider(controls, {label: 'Upper exp α', min: .4, max: 1, step: .01, value: state.alpha,
    format: v => v.toFixed(2), oninput: v => { state.alpha = v; if (state.beta < v) { state.beta = v; sB.setValue(v); } fig.redraw(); report(); }});
  const sB = slider(controls, {label: 'Lower exp β', min: .4, max: 2, step: .01, value: state.beta,
    format: v => v.toFixed(2), oninput: v => { state.beta = Math.max(state.alpha, v); sB.setValue(state.beta); fig.redraw(); report(); }});
  const sT = slider(controls, {label: '<i class="k4">θ</i>', min: .05, max: .95, step: .01, value: state.theta, play: 8,
    format: v => v.toFixed(2), oninput: v => { state.theta = v; fig.redraw(); report(); }});

  const outs = readout(el, [['fac', 'Spectrum factor'], ['kind', 'Behaviour as θ → 1']]);
  const report = () => {
    const f = biHolderFactor(state.alpha, state.beta, state.theta);
    const snow = Math.abs(state.alpha - state.beta) < .005;
    outs.fac.textContent = `${f.toFixed(2)}×`;
    outs.kind.textContent = snow ? `constant 1/α = ${(1 / state.alpha).toFixed(2)} (controls dim_A!)` : `blows up like ${((1 / state.alpha - 1 / state.beta)).toFixed(2)}/(1 − θ) → ∞`;
  };
  report();

  return {
    set(o) {
      if (o.alpha !== undefined) { state.alpha = o.alpha; sA.setValue(o.alpha); }
      if (o.beta !== undefined) { state.beta = o.beta; sB.setValue(o.beta); }
      if (o.theta !== undefined) { state.theta = o.theta; sT.setValue(o.theta); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
