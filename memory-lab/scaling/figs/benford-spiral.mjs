// The logarithm wound up. The axis of log₁₀ x from 1 to 1000 is a spiral that makes one turn for each power of
// ten, so the turn number is the exponent k and the angle is the position u = log₁₀ S of the significand. The ring
// outside is the wheel: digit d owns the arc from log₁₀ d to log₁₀(d + 1). A slider moves the number x.
import {canvasIn, animate, slider, readout, label, K, INK, MUTED, FAINT, SERIF} from '../../article.mjs';
import {EDGES, LAW, onWheel} from '../engine-benford.mjs';
import {angle, at, drawSectors} from './benford-wheel.mjs';

const TOP = 3;                                       // three decades: 1 to 1000
const show = x => x >= 100 ? x.toFixed(0) : x >= 10 ? x.toFixed(1) : x.toFixed(2);

export function build(el, {x = 200} = {}) {
  const state = {v: Math.log10(x), lit: null, intro: true};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const cx = w / 2, cy = h / 2, Rw = w * .44, Rin = Rw - Math.max(14, w * .035), R = Rin - 10, r0 = R * .2;
    const rad = L => r0 + (R - r0) * L / TOP, pos = L => at(cx, cy, L % 1, rad(L));
    const {k, u, d} = onWheel(10 ** state.v);
    // the wheel: a ring of nine sectors, the sector of the current digit tinted
    drawSectors(ctx, cx, cy, Rw, Rin, {lit: state.lit, mark: d, size: Math.max(12, w * .026)});
    // rays at the sector ends, through all turns
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let j = 1; j <= 9; j++) { const [a, b] = at(cx, cy, EDGES[j - 1], r0 * .6), [c, e] = at(cx, cy, EDGES[j - 1], Rin); ctx.beginPath(); ctx.moveTo(a, b); ctx.lineTo(c, e); ctx.stroke(); }
    // the spiral: the axis of log₁₀ x; the turn of exponent k drawn darker
    for (let turn = 0; turn < TOP; turn++) {
      const on = turn === k;
      ctx.strokeStyle = on ? INK : MUTED; ctx.globalAlpha = on ? 1 : .45; ctx.lineWidth = on && state.lit === 'k' ? 3 : on ? 1.8 : 1.2;
      ctx.beginPath();
      for (let i = 0; i <= 200; i++) { const [px, py] = pos(turn + i / 200 * .9999); i ? ctx.lineTo(px, py) : ctx.moveTo(px, py); }
      ctx.stroke(); ctx.globalAlpha = 1;
    }
    // ticks at 1, 2, …, 9 times each power of ten; labels at 1, 2, 5
    const size = Math.max(10, w * .021);
    for (let turn = 0; turn <= TOP; turn++) for (let j = 1; j <= 9; j++) {
      if (turn === TOP && j > 1) break;
      const L = turn + Math.log10(j), [px, py] = pos(L);
      ctx.fillStyle = turn === k ? INK : MUTED; ctx.beginPath(); ctx.arc(px, py, j === 1 ? 3 : 2, 0, 7); ctx.fill();
      if (j === 1 || j === 2 || j === 5) {
        const [lx, ly] = at(cx, cy, L % 1, rad(L) - size * .95);
        label(ctx, String(j * 10 ** turn), lx, ly, {align: 'center', base: 'middle', size, colour: turn === k ? INK : MUTED});
      }
    }
    // the number x: its point on the spiral, the ray to the wheel, and the arc u on the wheel
    const [px, py] = pos(state.v), [qx, qy] = at(cx, cy, u, Rin), litU = state.lit === 'u';
    ctx.setLineDash([4, 4]); ctx.strokeStyle = K[0]; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(qx, qy); ctx.stroke(); ctx.setLineDash([]);
    ctx.strokeStyle = K[0]; ctx.lineWidth = litU ? 5 : 3; ctx.beginPath(); ctx.arc(cx, cy, Rin - 4, angle(0), angle(Math.max(u, 1e-4))); ctx.stroke(); ctx.lineWidth = 1;
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(px, py, state.lit === 'x' ? 7.5 : 5.5, 0, 7); ctx.fill();
    ctx.beginPath(); ctx.arc(qx, qy, 3.5, 0, 7); ctx.fill();
    label(ctx, 'x', px + 9, py - 7, {colour: K[0], font: SERIF, size: 16});
    label(ctx, 'u = 0', cx + 6, cy - Rw - 4, {size: 11});
  });

  const outs = readout(el, [['log', 'log<sub>10</sub> <i class="k1">x</i> = <i>k</i> + <i class="k1">u</i>'], ['d', 'First digit <i class="k4">d</i>'], ['P', 'Sector length <i class="k3">P</i>(<i class="k4">d</i>)']]);
  const report = () => {
    const {k, u, d} = onWheel(10 ** state.v);
    outs.log.textContent = `${k} + ${u.toFixed(3)}`; outs.d.textContent = String(d); outs.P.textContent = LAW[d - 1].toFixed(3);
    fig.redraw();
  };
  const xs = slider(el.querySelector('.fig-controls'), {label: 'Number <i class="k1">x</i>', min: 0, max: 2.999, step: .001, value: state.v,
    format: v => show(10 ** v), oninput: v => { state.intro = false; state.v = v; report(); }});
  for (const type of ['pointerdown', 'keydown']) xs.addEventListener(type, () => { state.intro = false; });
  report();

  // On the first view x runs along the spiral from 1 to its value, so the reader sees the turns.
  let t = 0; const goal = state.v;
  const intro = animate(el, dt => {
    if (!state.intro) return false;
    t = Math.min(1, t + dt / 4.5); state.v = goal * t; xs.setValue(state.v); report();
    if (t >= 1) { state.intro = false; return false; }
    return true;
  });
  el.addEventListener('onscreen', () => { if (state.intro && t === 0) intro.start(); });

  return {
    set(o) { if (o.x !== undefined) { state.intro = false; state.v = Math.log10(o.x); xs.setValue(state.v); report(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
