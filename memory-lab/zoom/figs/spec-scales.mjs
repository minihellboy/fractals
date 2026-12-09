// Chapter 5 trio: the rule R = r^θ on 1/n^p at a fixed mesh r, comparing R to the fusion threshold x*(r).
import {canvasIn, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {sequenceIndex, sequenceFusion, sequenceSpectrum} from '../engine.mjs';

export function build(el, {p = 1, theta = .5} = {}) {
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  const r = 1e-4, R = r ** theta, xCut = sequenceFusion(p, r);
  const specVal = sequenceSpectrum(p, theta);

  canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 12, bw = w - 2 * pad, barY = 36, barH = Math.max(44, h - 78);

    label(ctx, `R = r^${theta} = ${R >= .01 ? R.toFixed(3) : R.toExponential(1)}`, pad, 18, {colour: K[3], size: 12, weight: 600});
    label(ctx, `dim = ${specVal.toFixed(2)}`, w - pad, 18, {align: 'right', colour: INK, size: 12, weight: 600});

    // Fused zone inside [0, R]
    const fusedFrac = Math.min(1, xCut / R);
    ctx.fillStyle = 'rgba(161, 76, 35, .18)';
    ctx.fillRect(pad, barY, fusedFrac * bw, barH);

    // Draw points of 1/n^p inside [0, R]
    for (let n = sequenceIndex(p, R), drawn = 0; ; n++, drawn++) {
      const val = n ** -p, u = val / R * bw, next = (n + 1) ** -p / R * bw;
      ctx.fillStyle = val <= xCut ? K[1] : K[0];
      if (u - next < 1.1 || drawn > 3000) { ctx.fillRect(pad, barY, Math.min(bw, u), barH); break; }
      ctx.fillRect(pad + u - .65, barY, 1.3, barH);
    }

    // Fusion threshold marker x*
    if (xCut <= R) {
      const cx = pad + fusedFrac * bw;
      ctx.strokeStyle = K[3]; ctx.lineWidth = 2; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(cx, barY - 4); ctx.lineTo(cx, barY + barH + 4); ctx.stroke();
      ctx.setLineDash([]);
      label(ctx, 'x*(r)', Math.min(w - pad - 24, cx + 3), barY + barH + 16, {colour: K[3], size: 11, weight: 600});
    } else {
      label(ctx, 'entire window inside [0, x*(r)]', pad, barY + barH + 16, {colour: K[1], size: 11, weight: 500});
    }
    ctx.strokeStyle = K[1]; ctx.lineWidth = 1.6; ctx.strokeRect(pad, barY, bw, barH);
    label(ctx, 'mesh r = 10⁻⁴', w - pad, h - 6, {align: 'right', colour: MUTED, size: 10.5});
  });
  return {};
}
