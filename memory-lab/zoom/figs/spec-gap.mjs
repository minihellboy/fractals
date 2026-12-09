// Chapter 5: The quasi-Assouad gap — comparing 1/n, exp(-√n), and 2^-n in log-scale space and spectrum.
import {canvasIn, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';

const CASES = [
  {id: 'poly', name: '1 / n (polynomial)', col: K[0], dimB: .5, dimQ: 1, dimA: 1,
    curve: x => 2 * x, // log(1/r) = 2 log(1/R) (slope 2, i.e. θ* = 1/2)
    spec: t => Math.min(.5 / (1 - t), 1),
    note: 'Fusion boundary is a straight line of slope 2: every ray with θ ≥ ½ enters it.'},
  {id: 'sub', name: 'exp(−√n) (sub-exponential)', col: K[3], dimB: 0, dimQ: 0, dimA: 1,
    // r ≈ R / (2 ln(1/R)) ⇒ log10(1/r) = log10(1/R) + log10(2 ln(10) log10(1/R))
    curve: x => x <= .05 ? .1 : x + Math.log10(2 * Math.LN10 * Math.max(.2, x)),
    spec: () => 0,
    note: 'Fusion curve hugs the diagonal R = r beneath every ray of slope 1/θ > 1: dim_qA = 0 yet dim_A = 1!'},
  {id: 'exp', name: '2⁻ⁿ (exponential)', col: K[2], dimB: 0, dimQ: 0, dimA: 0,
    curve: null,
    spec: () => 0,
    note: 'Relative gap stays 50% at every scale: no solid wedge exists at all, so dim_A = 0.'}
];

export function build(el, {pick = 'sub'} = {}) {
  const state = {pick};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .44, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 12, gap = 16, panelW = Math.floor((w - 2 * pad - 2 * gap) / 3);
    const topH = Math.floor(h * .52);

    CASES.forEach((c, idx) => {
      const ox = pad + idx * (panelW + gap), active = c.id === state.pick;
      // Panel card highlight
      ctx.fillStyle = active ? 'rgba(49,94,180,.035)' : PAPER;
      ctx.fillRect(ox - 4, 4, panelW + 8, h - 8);
      ctx.strokeStyle = active ? c.col : LINE; ctx.lineWidth = active ? 1.8 : 1;
      ctx.strokeRect(ox - 4, 4, panelW + 8, h - 8);

      label(ctx, c.name, ox + 2, 20, {colour: active ? c.col : INK, size: 12, weight: 600});

      // Top mini-plot: log-scale plane (log 1/R, log 1/r)
      const b1 = {l: ox + 24, r: ox + panelW - 4, t: 30, b: topH - 6};
      const P = axes(ctx, b1, {x0: 0, x1: 12, y0: 0, y1: 12});
      ctx.fillStyle = '#ecebe4';
      ctx.beginPath(); ctx.moveTo(P.X(0), P.Y(0)); ctx.lineTo(P.X(12), P.Y(0)); ctx.lineTo(P.X(12), P.Y(12)); ctx.closePath(); ctx.fill();

      // Solid-fusion wedge above diagonal
      if (c.curve) {
        ctx.save(); ctx.beginPath(); ctx.rect(b1.l, b1.t, b1.r - b1.l, b1.b - b1.t); ctx.clip();
        ctx.fillStyle = c.id === 'sub' ? 'rgba(138,79,140,.22)' : 'rgba(49,94,180,.16)';
        ctx.beginPath(); ctx.moveTo(P.X(0), P.Y(0));
        for (let i = 0; i <= 60; i++) { const x = 12 * i / 60; ctx.lineTo(P.X(x), P.Y(Math.min(12, c.curve(x)))); }
        ctx.lineTo(P.X(12), P.Y(12)); ctx.closePath(); ctx.fill();
        ctx.strokeStyle = c.col; ctx.lineWidth = 2; ctx.beginPath();
        for (let i = 0; i <= 60; i++) {
          const x = 12 * i / 60, y = c.curve(x);
          i ? ctx.lineTo(P.X(x), P.Y(y)) : ctx.moveTo(P.X(x), P.Y(y));
        }
        ctx.stroke();
        // Sample θ-rays (θ = 0.5 and θ = 0.8)
        ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([3, 3]);
        for (const t of [.5, .8]) {
          ctx.beginPath(); ctx.moveTo(P.X(0), P.Y(0)); ctx.lineTo(P.X(12 * t), P.Y(12)); ctx.stroke();
        }
        ctx.setLineDash([]);
        ctx.restore();
      }
      ctx.strokeStyle = LINE; ctx.strokeRect(b1.l, b1.t, b1.r - b1.l, b1.b - b1.t);
      label(ctx, 'log 1/R', b1.r, b1.b + 11, {align: 'right', size: 9.5});
      label(ctx, 'log 1/r', b1.l - 22, b1.t + 8, {size: 9.5});

      // Bottom mini-plot: Assouad spectrum θ ↦ dim_A^θ + dim_A dot at θ = 1
      const b2 = {l: ox + 24, r: ox + panelW - 10, t: topH + 22, b: h - 22};
      const Q = axes(ctx, b2, {x0: 0, x1: 1, y0: -.06, y1: 1.18});
      ctx.strokeStyle = LINE; ctx.lineWidth = 1;
      ctx.beginPath(); ctx.moveTo(b2.l, b2.t); ctx.lineTo(b2.l, b2.b); ctx.lineTo(b2.r, b2.b); ctx.stroke();
      for (const ty of [0, 1]) label(ctx, String(ty), b2.l - 5, Q.Y(ty) + 3, {align: 'right', size: 9.5});
      label(ctx, 'dim_A^θ (0 < θ < 1)', b2.l + 3, b2.t - 5, {colour: MUTED, size: 9.5});

      // Spectrum curve
      ctx.strokeStyle = c.col; ctx.lineWidth = 2.4; ctx.beginPath();
      for (let i = 0; i <= 80; i++) {
        const t = .99 * i / 80, y = c.spec(t);
        i ? ctx.lineTo(Q.X(t), Q.Y(y)) : ctx.moveTo(Q.X(t), Q.Y(y));
      }
      ctx.stroke();

      // Open circle at (1, dim_qA) and filled circle at (1, dim_A) — shows jump for exp(-√n)!
      if (c.dimQ !== c.dimA) {
        ctx.fillStyle = PAPER; ctx.strokeStyle = c.col; ctx.lineWidth = 1.8;
        ctx.beginPath(); ctx.arc(Q.X(1), Q.Y(c.dimQ), 4, 0, 7); ctx.fill(); ctx.stroke();
      }
      ctx.fillStyle = c.col;
      ctx.beginPath(); ctx.arc(Q.X(1), Q.Y(c.dimA), 4.5, 0, 7); ctx.fill();
      label(ctx, `dim_qA=${c.dimQ} · dim_A=${c.dimA}`, b2.r, b2.b + 13, {align: 'right', colour: c.col, size: 10, weight: 600});
    });
  });

  const controls = el.querySelector('.fig-controls');
  const pickBtn = choice(controls, CASES.map(c => [c.id, c.name]), state.pick, v => {
    state.pick = v; fig.redraw(); report();
  }, 'Sequence');
  const outs = readout(el, [['summary', 'Why']]);
  const report = () => { outs.summary.textContent = CASES.find(c => c.id === state.pick).note; };
  report();

  return {
    set(o) { if (o.pick !== undefined) { state.pick = o.pick; pickBtn.select(o.pick); fig.redraw(); report(); } }
  };
}
