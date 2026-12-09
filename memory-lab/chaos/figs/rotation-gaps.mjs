// The three-gap theorem. Left: the first n points 0, α, 2α, … of the rotation on the circle, with each gap
// coloured by its length class (shortest, middle, longest). Right: one row for each n from 1 to N, the circle cut
// open at 0, in the same colours. No row has more than three colours. Click a row, or use the slider, to choose n.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {GOLDEN, SQRT2, rotationOrbit, circleGaps, gapLengths, gapClasses} from '../engine-rotation.mjs';
import {onCircle, arc, dot} from './rotation.mjs';

export const ALPHAS = {golden: [GOLDEN, '(√5 − 1)/2'], root2: [SQRT2, '√2 − 1'], pi: [Math.PI - 3, 'π − 3']};
// Shortest, middle, longest: three shades of the colour of the state.
export const SHADES = ['#b9c9e8', '#6f8fc9', '#1f3d78'];
const f4 = v => v.toFixed(4);

// The gaps of the first n points: their class colours, in circle order, and the distinct lengths.
export function row(alpha, n) {
  const pts = rotationOrbit(alpha, n), {order, gaps} = circleGaps(pts), lengths = gapLengths(gaps), cls = gapClasses(gaps, lengths);
  const shade = c => lengths.length === 3 ? SHADES[c] : lengths.length === 2 ? SHADES[c ? 2 : 0] : SHADES[1];
  return {pts, order, gaps, lengths, colours: cls.map(shade)};
}

export function build(el, {alpha = 'golden', n = 12, N = 55} = {}) {
  const state = {alpha, n, lit: null};
  let rows = [];
  const compute = () => { rows = Array.from({length: N}, (_, i) => row(ALPHAS[state.alpha][0], i + 1)); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  let stack = null;   // where the rows are drawn, for clicks

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? 1.2 : .4, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const narrow = w < 560, cur = rows[state.n - 1];
    // left: the circle
    const r = narrow ? Math.min(w * .24, h * .16) : Math.min((h - 46) * .42, w * .15), cx = narrow ? w / 2 : r + 34, cy = narrow ? r + 18 : (h - 24) / 2;
    const thick = state.lit === 'theta' ? 14 : 12;
    ctx.lineWidth = thick;
    cur.order.forEach((idx, i) => { ctx.strokeStyle = cur.colours[i]; arc(ctx, cx, cy, r, cur.pts[idx], Math.max(0, cur.gaps[i] - .0015)); ctx.stroke(); });
    for (let j = 0; j < cur.pts.length; j++) {
      const t = cur.pts[j], newest = j === state.n - 1;
      const [x0, y0] = onCircle(cx, cy, r - thick / 2 - (newest ? 5 : 3), t), [x1, y1] = onCircle(cx, cy, r + thick / 2 + (newest ? 5 : 3), t);
      ctx.strokeStyle = newest ? K[0] : INK; ctx.lineWidth = newest ? 2.4 : 1.2; ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
    }
    const [lx, ly] = onCircle(cx, cy, r - thick / 2 - 11, cur.pts[state.n - 1]);
    dot(ctx, lx, ly, state.lit === 'theta' ? 5.5 : 4.2, K[0]);
    label(ctx, `n = ${state.n}`, cx, cy + 5, {align: 'center', font: SERIF, size: 17, colour: INK});
    // right: one row for each n
    const L = narrow ? 30 : cx + r + 70, R = w - (narrow ? 58 : 92), T = narrow ? cy + r + 52 : 14, B = h - 22, rh = (B - T) / N;
    // the key of the shades (the dark theme turns light shades dark, so the names are drawn here)
    let kx = narrow ? 30 : 14; const ky = narrow ? cy + r + 30 : h - 14;
    for (const [i, name] of [[0, 'shortest'], [1, 'middle'], [2, 'longest']]) {
      ctx.fillStyle = SHADES[i]; ctx.fillRect(kx, ky - 9, 16, 10); label(ctx, name, kx + 21, ky, {size: 11.5});
      ctx.font = '11.5px Geist, system-ui, sans-serif'; kx += 21 + ctx.measureText(name).width + 14;
    }
    stack = {L, R, T, B, rh};
    for (let i = 0; i < N; i++) {
      const o = rows[i], y = T + i * rh;
      o.order.forEach((idx, j) => { ctx.fillStyle = o.colours[j]; const a = o.pts[idx]; ctx.fillRect(L + a * (R - L), y, o.gaps[j] * (R - L), Math.max(1, rh - (rh > 4 ? 1 : 0))); });
      if (o.lengths.length === 2) dot(ctx, R + 8, y + rh / 2, Math.min(3, rh / 2), K[3]);
      if ((i + 1) % 10 === 0 || i === 0) label(ctx, String(i + 1), L - 6, y + rh / 2 + 4, {align: 'right', size: 11});
    }
    // the chosen row
    const y = T + (state.n - 1) * rh;
    ctx.strokeStyle = INK; ctx.lineWidth = 1.6; ctx.strokeRect(L - 1, y - 1, R - L + 2, rh + 2);
    label(ctx, narrow ? `◀ ${state.n}` : `◀ n = ${state.n}`, R + 16, y + rh / 2 + 4, {size: 12, colour: INK});
    label(ctx, '0', L, B + 15, {align: 'center', size: 11}); label(ctx, '1', R, B + 15, {align: 'center', size: 11});
    label(ctx, 'the circle cut open at 0 →', (L + R) / 2, B + 15, {align: 'center', size: 11});
    if (!narrow) label(ctx, 'n ↓', L - 6, T - 3, {align: 'right', size: 11});
  });

  const outs = readout(el, [['count', 'Different lengths'], ['lengths', 'Lengths'], ['sum', 'Check']]);
  const report = () => {
    const ls = rows[state.n - 1].lengths.map(l => l.length);
    outs.count.textContent = String(ls.length);
    outs.lengths.textContent = ls.map(f4).join(', ');
    outs.sum.textContent = ls.length === 3 ? `${f4(ls[0])} + ${f4(ls[1])} = ${f4(ls[0] + ls[1])}` : ls.length === 2 ? 'two lengths only' : 'one gap';
  };
  const controls = el.querySelector('.fig-controls');
  const ns = slider(controls, {label: 'Points <i>n</i>', min: 1, max: N, step: 1, value: state.n, format: v => String(v), play: 10,
    oninput: v => { state.n = v; report(); fig.redraw(); }});
  const picks = choice(controls, Object.entries(ALPHAS).map(([k, [, t]]) => [k, `α = ${t}`]), state.alpha, v => { state.alpha = v; compute(); report(); fig.redraw(); }, 'Step α');
  report();

  // click on a row to choose n
  fig.canvas.addEventListener('click', e => {
    if (!stack) return;
    const rect = fig.canvas.getBoundingClientRect(), x = e.clientX - rect.left, y = e.clientY - rect.top;
    if (x < stack.L - 30 || x > stack.R + 60 || y < stack.T || y > stack.B) return;
    state.n = Math.min(N, Math.max(1, 1 + Math.floor((y - stack.T) / stack.rh))); ns.setValue(state.n); report(); fig.redraw();
  });

  return {
    set(o) {
      if (o.alpha && o.alpha !== state.alpha) { state.alpha = o.alpha; picks.select(o.alpha); compute(); }
      if (o.n) { state.n = o.n; ns.setValue(o.n); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
