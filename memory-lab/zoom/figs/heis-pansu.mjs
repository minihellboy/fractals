// Chapter 9: Pansu's commutator trap — blow-up (rescaled by 1/ε) of an ε×ε square loop in ℍ¹ vs its linear derivative in ℝ^N.
import {canvasIn, slider, readout, label, K, INK, MUTED, LINE, PAPER, RED} from '../../article.mjs';

export function build(el, {eps = .4} = {}) {
  const state = {eps, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .56, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 14, gap = 22, half = Math.floor((w - 2 * pad - gap) / 2);

    // ---- Left: Blow-up in ℍ¹ (Carnot dilation δ_{1/ε} keeps the square at side 1 AND height at 1!) ----
    // Rescaled 3D projection of the square loop (+x, +y, -x, -y) climbing steadily to z = 1 in dilated coordinates!
    const draw3dBox = (ox, title, col, closed) => {
      label(ctx, title, ox, 18, {colour: col, size: 12, weight: 600});
      const cx = ox + half / 2, cy = Math.round(h * .62), S = Math.min(half * .32, h * .28);
      // Isometric projection of (x, y, z)
      const P = (x, y, z) => [cx + S * (x - .65 * y), cy - S * (z - .42 * y - .15 * x)];

      // Shadow square in z = 0 plane
      const sq = [[-.5, -.5], [.5, -.5], [.5, .5], [-.5, .5], [-.5, -.5]];
      ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.setLineDash([4, 3]);
      ctx.beginPath(); sq.forEach(([x, y], i) => i ? ctx.lineTo(...P(x, y, 0)) : ctx.moveTo(...P(x, y, 0))); ctx.stroke();
      ctx.setLineDash([]);

      // Lifted commutator loop: in ℍ¹ z rises linearly to 1 (fixed Carnot height 2√π in 1/ε units!);
      // in ℝ^N, as ε → 0 the non-commutativity vanishes and the endpoint collapses toward 0!
      const endZ = closed ? Math.max(0, .18 * state.eps) : 1.0;
      const lifted = [
        [-.5, -.5, 0],
        [.5, -.5, endZ * .25],
        [.5, .5, endZ * .5],
        [-.5, .5, endZ * .75],
        [-.5, -.5, endZ]
      ];
      ctx.strokeStyle = closed ? RED : K[0]; ctx.lineWidth = 2.6; ctx.lineJoin = 'round';
      ctx.beginPath(); lifted.forEach((pt, i) => i ? ctx.lineTo(...P(...pt)) : ctx.moveTo(...P(...pt))); ctx.stroke();

      // Start & end markers + vertical gap bar
      const p0 = P(-.5, -.5, 0), p1 = P(-.5, -.5, endZ);
      ctx.strokeStyle = closed ? RED : K[3]; ctx.lineWidth = 2.4; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(...p0); ctx.lineTo(...p1); ctx.stroke(); ctx.setLineDash([]);
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(...p0, 4.5, 0, 7); ctx.fill();
      ctx.fillStyle = closed ? RED : K[3]; ctx.beginPath(); ctx.arc(...p1, 5, 0, 7); ctx.fill();
      if (!closed) label(ctx, '2√π', p0[0] - 8, (p0[1] + p1[1]) / 2 + 4, {align: 'right', colour: K[3], size: 11.5, weight: 600});

      // Step labels
      label(ctx, '+x', ...P(0, -.68, 0), {align: 'center', colour: MUTED, size: 10.5});
      label(ctx, '+y', ...P(.72, 0, endZ * .35), {colour: MUTED, size: 10.5});
      label(ctx, '−x', ...P(0, .82, endZ * .75), {align: 'center', colour: MUTED, size: 10.5});

      if (!closed) {
        label(ctx, 'Carnot jump = 2√π ≈ 3.54', ox + 6, h - 22, {colour: K[3], size: 11.5, weight: 600});
        label(ctx, '(never shrinks as ε → 0)', ox + 6, h - 7, {colour: MUTED, size: 10.5});
      } else {
        label(ctx, `Df(+x)+Df(+y)+Df(−x)+Df(−y) = 0`, ox + 6, h - 22, {colour: RED, size: 11, weight: 600});
        label(ctx, `rescaled separation → ${(endZ * 3.54).toFixed(2)} → 0!`, ox + 6, h - 7, {colour: RED, size: 10.5});
      }
    };

    draw3dBox(pad, `In ℍ¹ (rescaled × 1/ε = ${(1 / state.eps).toFixed(0)})`, K[0], false);
    draw3dBox(pad + half + gap, 'Image under blow-up Df in ℝᴺ', RED, true);
  });

  const controls = el.querySelector('.fig-controls');
  const sE = slider(controls, {label: 'Square side <i class="k4">ε</i>', min: .05, max: 1, step: .01, value: state.eps, play: 7,
    format: v => `<i>ε</i> = ${v.toFixed(2)}`, oninput: v => { state.eps = v; fig.redraw(); report(); }});

  const outs = readout(el, [['heis', 'ℍ¹ distance / ε'], ['euc', 'Euclidean blow-up / ε']]);
  const report = () => {
    outs.heis.textContent = `${(2 * Math.sqrt(Math.PI)).toFixed(3)} (constant!)`;
    outs.euc.textContent = `${(.18 * state.eps * 2 * Math.sqrt(Math.PI)).toFixed(3)} → 0 (collapses)`;
  };
  report();

  return {
    set(o) { if (o.eps !== undefined) { state.eps = o.eps; sE.setValue(o.eps); fig.redraw(); report(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
