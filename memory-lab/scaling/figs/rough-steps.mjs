// "A curve rough at every scale", figure 2: four sums side by side, N = 1, 2, 4, 8 waves. Top: the sum over
// [−1, 1], with a purple box around x = 0.3. Bottom: the box, b³ = 27 times wider, its height fitted to the curve.
// A sum that looks straight in the box has a slope there. No controls. Four panels in a row, or two by two on a
// narrow screen.
import {label, K, INK, MUTED, LINE} from '../../article.mjs';
import {partialSum} from '../engine-rough.mjs';
import {plotRange} from './rough.mjs';

const A = .7, B = 3, X0 = .3, HALF = 1 / 27;

export function build(el, {Ns = [1, 2, 4, 8]} = {}) {
  const state = {lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  // the canvas: four panels in a row, or two by two when the figure is narrower than 620 pixels
  const box = el.querySelector('.fig-canvas'), canvas = document.createElement('canvas'), ctx = canvas.getContext('2d');
  canvas.setAttribute('role', 'img'); canvas.setAttribute('aria-label', 'Four sums of N = 1, 2, 4 and 8 waves, each with a box around x = 0.3 shown 27 times wider below it.');
  box.append(canvas);
  const draw = () => {
    const w = Math.max(160, Math.round(box.clientWidth)), cols = w < 620 ? 2 : 4, rows = Ns.length / cols, pw = w / cols, ph = Math.round(pw * .95), h = ph * rows;
    const dpr = Math.min(2, window.devicePixelRatio || 1);
    canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr); ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);
    const top = 1 / (1 - A) * 1.05;
    Ns.forEach((N, i) => {
      const ox = (i % cols) * pw, oy = Math.floor(i / cols) * ph, l = ox + 12, r = ox + pw - 12;
      // top: the whole sum
      const T = {t: oy + 26, b: oy + ph * .44}, ty = v => (T.t + T.b) / 2 - v / top * (T.b - T.t) / 2, X = x => l + (x + 1) / 2 * (r - l);
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, T.t, r - l, T.b - T.t);
      const f = x => partialSum(A, B, N, x);
      plotRange(ctx, f, -1, 1, l, r, ty, {colour: K[0], width: state.lit === 'W' ? 2 : 1.2});
      label(ctx, `N = ${N}`, l, oy + 16, {colour: INK, weight: 500, size: 13});
      // the box
      let lo = Infinity, hi = -Infinity;
      for (let k = 0; k <= 400; k++) { const v = f(X0 - HALF + 2 * HALF * k / 400); lo = Math.min(lo, v); hi = Math.max(hi, v); }
      const pad = Math.max(.02, (hi - lo) * .12); lo -= pad; hi += pad;
      ctx.strokeStyle = K[3]; ctx.lineWidth = 1.4; ctx.strokeRect(X(X0 - HALF) - 1, ty(hi), X(X0 + HALF) - X(X0 - HALF) + 2, Math.max(4, ty(lo) - ty(hi)));
      // bottom: the box enlarged
      const Z = {t: oy + ph * .55, b: oy + ph - 10}, zy = v => Z.b - (v - lo) / (hi - lo) * (Z.b - Z.t);
      ctx.strokeStyle = K[3]; ctx.lineWidth = 1.2; ctx.strokeRect(l, Z.t, r - l, Z.b - Z.t);
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.setLineDash([3, 3]);
      ctx.beginPath(); ctx.moveTo(X(X0 - HALF), ty(lo)); ctx.lineTo(l, Z.t); ctx.moveTo(X(X0 + HALF), ty(lo)); ctx.lineTo(r, Z.t); ctx.stroke(); ctx.setLineDash([]);
      plotRange(ctx, f, X0 - HALF, X0 + HALF, l + 1, r - 1, zy, {colour: K[0], width: state.lit === 'W' ? 2 : 1.4});
      label(ctx, '× 27 across', r - 4, Z.t - 5, {align: 'right', colour: MUTED, size: 11});
    });
  };
  let lastW = 0;
  new ResizeObserver(() => { if (box.clientWidth !== lastW) { lastW = box.clientWidth; draw(); } }).observe(box);
  draw();
  return {highlight(key) { state.lit = key; draw(); }};
}
