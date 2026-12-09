// "Symmetry under zoom", the spiral. Two panels with the same zoom b about the centre. Left: the copy is only zoomed,
// so it looks turned against the spiral, and it fits only when b is a power of 3. Right: the copy is zoomed and then
// turned by ln b / c, and it lies on the spiral for every b. The dots are the images of the points where the spiral
// crosses the ray to the right: the zoom moves them, the curve stays.
import {canvasIn, animate, slider, readout, label, K, MUTED, LINE, SERIF} from '../../article.mjs';
import {SPIRAL_C, spiralPoint, spiralTurn, spiralMismatch, zoomOf, log3} from '../engine-symmetry.mjs';

const U_TOP = 2, PERIOD = 9;                       // the slider gives u = log₃ b from 0 to 2; one sweep takes 9 s
const R_MIN = 1e-3, R_MAX = 1.9;
const bText = u => { const b = zoomOf(u), k = Math.round(u); return Math.abs(u - k) < 1e-9 ? String(3 ** k) : b.toFixed(3); };

export function build(el, {u = .5} = {}) {
  const state = {u, lit: null, t: 0, touched: false};
  const cap = el.querySelector('figcaption');
  const put = html => { const d = document.createElement('div'); d.innerHTML = html; const n = d.firstElementChild; cap ? cap.before(n) : el.append(n); return n; };
  put('<div class="fig-canvas"></div>');

  // the curve as a polyline in a panel: centre (cx, cy), radius 1 at R pixels
  const curve = (ctx, cx, cy, R, b, phi) => {
    const lo = (Math.log(R_MIN) - Math.log(b)) / SPIRAL_C, hi = (Math.log(R_MAX) - Math.log(b)) / SPIRAL_C;
    ctx.beginPath();
    for (let th = lo, first = true; th <= hi + .04; th += .04, first = false) {
      const [x, y] = spiralPoint(Math.min(th, hi), {b, phi});
      first ? ctx.moveTo(cx + R * x, cy - R * y) : ctx.lineTo(cx + R * x, cy - R * y);
    }
    ctx.stroke();
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .52, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = zoomOf(state.u), gap = 14, side = Math.min((w - gap) / 2, h - 22);
    for (const [i, turned] of [[0, false], [1, true]]) {
      const x0 = i ? w - side : 0, y0 = 20, cx = x0 + side / 2, cy = y0 + side / 2, R = side * .4;
      const phi = turned ? spiralTurn(b) : 0;
      ctx.save(); ctx.beginPath(); ctx.rect(x0, y0, side, side); ctx.clip();
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(x0 + side, cy); ctx.stroke();
      // the spiral: a wide pale band; the copy: a thin line on top of it
      ctx.lineCap = 'round'; ctx.lineJoin = 'round';
      ctx.strokeStyle = K[0]; ctx.globalAlpha = .26; ctx.lineWidth = Math.max(4, side / 70); curve(ctx, cx, cy, R, 1, 0);
      ctx.globalAlpha = 1; ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'b' ? 2.6 : 1.5; curve(ctx, cx, cy, R, b, phi);
      // the images of the crossings 3^k of the ray to the right
      ctx.fillStyle = K[1];
      for (let k = -6; k <= 0; k++) {
        const [x, y] = spiralPoint(2 * Math.PI * k, {b, phi}); if (Math.hypot(x, y) > R_MAX || Math.hypot(x, y) < .012) continue;
        ctx.beginPath(); ctx.arc(cx + R * x, cy - R * y, 3.6, 0, 7); ctx.fill();
      }
      // the turn back, as an arc of the angle ln b / c (full circle at exact whole turns b = 3, 9)
      if (turned && phi > 1e-6) {
        const a = phi % (2 * Math.PI), rr = side * .46, full = a < 1e-6 || 2 * Math.PI - a < 1e-6;
        ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'phi' ? 3.2 : 1.8; ctx.beginPath();
        if (full) ctx.arc(cx, cy, rr, 0, 2 * Math.PI); else ctx.arc(cx, cy, rr, 0, -a, true);
        ctx.stroke();
        const aa = full ? 0 : a, ex = cx + rr * Math.cos(aa), ey = cy - rr * Math.sin(aa), tx = -Math.sin(aa), ty = -Math.cos(aa);
        ctx.fillStyle = K[2]; ctx.beginPath(); ctx.moveTo(ex + 7 * tx, ey + 7 * ty); ctx.lineTo(ex + 3.5 * ty, ey - 3.5 * tx); ctx.lineTo(ex - 3.5 * ty, ey + 3.5 * tx); ctx.fill();
      }
      ctx.restore();
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(x0 + .5, y0 + .5, side - 1, side - 1);
      label(ctx, turned ? (side < 300 ? 'zoom, then turn back' : 'zoom by b, then turn back by ln b / c') : 'zoom by b only', x0, 13, {colour: MUTED});
      const fits = turned || spiralMismatch(b) === 0;
      label(ctx, fits ? 'copy = spiral' : 'copy ≠ spiral', x0 + side - 8, y0 + side - 10, {align: 'right', colour: fits ? K[3] : MUTED, weight: fits ? 600 : ''});
    }
  });

  const controls = put('<div class="fig-controls"></div>');
  const outs = readout(el, [['turn', 'turn back <span class="k3">ln <i>b</i> / <i>c</i></span> ='], ['left', 'left copy fits:']]);
  if (cap) cap.before(el.querySelector('.fig-readout'));
  const report = () => {
    const b = zoomOf(state.u);
    outs.turn.textContent = `${(360 * state.u).toFixed(0)}°`;
    outs.left.textContent = spiralMismatch(b) === 0 ? `yes, ${bText(state.u)} is a power of 3` : 'no';
  };
  const us = slider(controls, {label: 'zoom <i class="k2">b</i>', min: 0, max: U_TOP, step: 'any', value: state.u, format: v => `b = ${bText(v)}`, play: 9,
    oninput: v => { state.touched = true; run.stop(); state.u = v; report(); fig.redraw(); }});
  const setU = v => { state.u = Math.max(0, Math.min(U_TOP, v)); us.setValue(state.u); report(); fig.redraw(); };

  // the animation: b grows from 1 to 9 and starts again, until the reader takes the slider
  const run = animate(el, dt => {
    if (state.touched) return false;
    if (dt > 100) { setU(.5); return false; }      // reduced motion: one still frame
    state.t = (state.t + dt / PERIOD) % 1; setU(U_TOP * state.t); return true;
  });
  state.t = state.u / U_TOP;
  report();
  return {
    set(o) { state.touched = true; run.stop(); if (o.b !== undefined) setU(log3(o.b)); else if (o.u !== undefined) setU(o.u); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
