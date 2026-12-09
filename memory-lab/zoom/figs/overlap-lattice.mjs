// Chapter 6: Near coincidences on the (a, b) integer lattice and residual strip b log(1/β) − a log(1/α).
import {canvasIn, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {nearCoincidences} from '../engine.mjs';

const SYSTEMS = {
  free: {alpha: 1 / 3, beta: 1 / 4, label: 'α = ⅓, β = ¼ (irrational log ratio)'},
  tied: {alpha: 1 / 4, beta: 1 / 8, label: 'α = ¼, β = ⅛ (log 4 / log 8 = 2/3)'}
};

export function build(el, {kind = 'free'} = {}) {
  const state = {kind, selected: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let records = [], pts = [];
  const fig = canvasIn(el.querySelector('.fig-canvas'), .72, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const {alpha, beta} = SYSTEMS[state.kind];
    const A = -Math.log(alpha), B = -Math.log(beta), slope = A / B;
    records = nearCoincidences(alpha, beta, 200);
    const split = Math.round(h * .62);

    // ---- Top: (a, b) lattice against line b = (log(1/α) / log(1/β)) a ----
    const bx = {l: 38, r: w - 16, t: 24, b: split - 18};
    const maxA = 20, maxB = Math.ceil(maxA * slope) + 2;
    const P = axes(ctx, bx, {x0: 0, x1: maxA, y0: 0, y1: maxB});

    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let a = 0; a <= maxA; a += 5) { ctx.beginPath(); ctx.moveTo(P.X(a), bx.t); ctx.lineTo(P.X(a), bx.b); ctx.stroke(); }
    for (let b = 0; b <= maxB; b += 5) { ctx.beginPath(); ctx.moveTo(bx.l, P.Y(b)); ctx.lineTo(bx.r, P.Y(b)); ctx.stroke(); }

    // Safety corridor for tied case
    ctx.save(); ctx.beginPath(); ctx.rect(bx.l, bx.t, bx.r - bx.l, bx.b - bx.t); ctx.clip();
    if (state.kind === 'tied') {
      const band = Math.log(2) / B;
      ctx.fillStyle = 'rgba(43, 124, 108, .12)';
      ctx.beginPath();
      ctx.moveTo(P.X(0), P.Y(band)); ctx.lineTo(P.X(maxA), P.Y(maxA * slope + band));
      ctx.lineTo(P.X(maxA), P.Y(maxA * slope - band)); ctx.lineTo(P.X(0), P.Y(-band));
      ctx.closePath(); ctx.fill();
    }
    // Line b = (A/B) a
    ctx.strokeStyle = K[3]; ctx.lineWidth = 1.8;
    ctx.beginPath(); ctx.moveTo(P.X(0), P.Y(0)); ctx.lineTo(P.X(maxA), P.Y(maxA * slope)); ctx.stroke();
    ctx.restore();

    // Draw lattice points
    const recSet = new Set(records.map(r => `${r.a},${r.b}`));
    pts = [];
    for (let a = 1; a <= maxA; a++) for (let b = 1; b <= maxB; b++) {
      const gap = Math.abs(b * B - a * A);
      const exact = gap < 1e-10, isRec = recSet.has(`${a},${b}`);
      const sx = P.X(a), sy = P.Y(b);
      ctx.fillStyle = exact ? K[2] : isRec ? K[1] : gap < .35 ? 'rgba(49,94,180,.55)' : '#c7c6be';
      const rad = exact || isRec ? 4.6 : 2;
      ctx.beginPath(); ctx.arc(sx, sy, rad, 0, 7); ctx.fill();
      if (exact || isRec) {
        pts.push({a, b, gap: b * B - a * A, ratio: Math.exp(b * B - a * A), sx, sy, exact});
        if (a <= 19) label(ctx, `(${a},${b})`, sx + 5, sy - 4, {colour: exact ? K[2] : K[1], size: 10, weight: 600});
      }
    }
    ctx.strokeStyle = LINE; ctx.strokeRect(bx.l, bx.t, bx.r - bx.l, bx.b - bx.t);
    for (let a = 0; a <= maxA; a += 5) label(ctx, String(a), P.X(a), bx.b + 12, {align: 'center', size: 10});
    for (let b = 0; b <= maxB; b += 5) label(ctx, String(b), bx.l - 5, P.Y(b) + 3, {align: 'right', size: 10});
    label(ctx, 'Steps a of S₁ →', P.X(maxA * .62), bx.b + 12, {align: 'center', size: 10, colour: MUTED});
    label(ctx, 'Lattice (a, b) near a·log(1/α) = b·log(1/β)', bx.l, 15, {colour: INK, size: 11.5, weight: 600});

    // ---- Bottom: Residual strip b·log(1/β) − a·log(1/α) around 0 ----
    const sb = {l: 38, r: w - 16, t: split + 20, b: h - 22};
    const Q = axes(ctx, sb, {x0: -1.1, x1: 1.1, y0: 0, y1: 1});
    label(ctx, 'Log-scale gap b·log(1/β) − a·log(1/α)  (0 = exact overlap)', sb.l, sb.t - 6, {colour: MUTED, size: 10.5});
    ctx.fillStyle = '#faf9f5'; ctx.fillRect(sb.l, sb.t, sb.r - sb.l, sb.b - sb.t);

    if (state.kind === 'tied') {
      const g = Math.log(2);
      ctx.fillStyle = 'rgba(43,124,108,.12)';
      ctx.fillRect(Q.X(-g), sb.t, Q.X(g) - Q.X(-g), sb.b - sb.t);
      label(ctx, 'empty corridor (±log 2)', Q.X(0), sb.t + 14, {align: 'center', colour: K[2], size: 10.5, weight: 500});
    }
    // Zero centerline
    ctx.strokeStyle = K[3]; ctx.lineWidth = 1.6;
    ctx.beginPath(); ctx.moveTo(Q.X(0), sb.t); ctx.lineTo(Q.X(0), sb.b); ctx.stroke();

    // Ticks for all pairs up to a=35
    for (let a = 1; a <= 35; a++) {
      const b = Math.max(1, Math.round(a * A / B)), diff = b * B - a * A;
      if (Math.abs(diff) > 1.08) continue;
      const exact = Math.abs(diff) < 1e-10;
      const isRec = recSet.has(`${a},${b}`);
      ctx.strokeStyle = exact ? K[2] : isRec ? K[1] : 'rgba(49,94,180,.4)';
      ctx.lineWidth = exact || isRec ? 2.2 : 1;
      ctx.beginPath(); ctx.moveTo(Q.X(diff), sb.t + (isRec ? 4 : 14)); ctx.lineTo(Q.X(diff), sb.b - 4); ctx.stroke();
    }
    ctx.strokeStyle = LINE; ctx.strokeRect(sb.l, sb.t, sb.r - sb.l, sb.b - sb.t);
    for (const v of [-1, -.5, 0, .5, 1]) label(ctx, v === 0 ? '0' : String(v).replace('-', '−'), Q.X(v), sb.b + 13, {align: 'center', size: 10});
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [['free', 'α = ⅓, β = ¼'], ['tied', 'α = ¼, β = ⅛']], state.kind, v => {
    state.kind = v; fig.redraw(); report();
  }, 'Contraction ratios');
  const outs = readout(el, [['best', 'Closest non-exact pair (a ≤ 200)'], ['wsp', 'Weak separation']]);
  const report = () => {
    const {alpha, beta} = SYSTEMS[state.kind], recs = nearCoincidences(alpha, beta, 200);
    if (recs.exact) {
      outs.best.textContent = `S₁^${recs.exact.a} = S₂^${recs.exact.b} (exact); next closest ×2.000`;
      outs.wsp.textContent = 'holds (0 is isolated)';
    } else {
      const last = recs.at(-1);
      outs.best.textContent = `S₁^${last.a} vs S₂^${last.b} · ratio ${last.ratio.toFixed(5)}`;
      outs.wsp.textContent = 'fails (ratios creep to 1)';
    }
  };
  report();

  return {
    set(o) { if (o.kind !== undefined) { state.kind = o.kind; pick.select(o.kind); fig.redraw(); report(); } }
  };
}
