// Murray's angles of minimum work (1926) at one fork with Murray's law. The parent splits into two branches with
// the shares p and 1 − p of the flow, so with the diameters p^(1/3) and (1 − p)^(1/3). The branches turn away from
// the direction of the parent (dashed) by the angles x and y; the thicker branch turns less.
import {canvasIn, slider, readout, label, K, INK, MUTED, SERIF} from '../../article.mjs';
import {diameterRatios, forkAngles, degrees, MURRAY} from '../engine-branch.mjs';

export function build(el, {p = .5} = {}) {
  const state = {p, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .56, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const [x, y] = forkAngles(state.p), [r1, r2] = diameterRatios(MURRAY, state.p);
    const L = h * .5, W = Math.min(30, h * .085), jx = w / 2, jy = h * .66;
    const tip = (a, len) => [jx + len * Math.sin(a), jy - len * Math.cos(a)];
    // the vessels
    ctx.strokeStyle = K[0]; ctx.lineCap = 'butt'; ctx.lineWidth = W; ctx.beginPath(); ctx.moveTo(jx, h); ctx.lineTo(jx, jy); ctx.stroke();
    ctx.lineCap = 'round';
    for (const [a, r] of [[-x, r1], [y, r2]]) {
      const [tx, ty] = tip(a, L); ctx.lineWidth = W * r; ctx.beginPath(); ctx.moveTo(jx, jy); ctx.lineTo(tx, ty); ctx.stroke();
    }
    // the direction of the parent, and the two angles
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([5, 4]); ctx.beginPath(); ctx.moveTo(jx, jy); ctx.lineTo(jx, jy - L); ctx.stroke(); ctx.setLineDash([]);
    const R = L * .78;
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'angle' ? 3.6 : 2.2;
    ctx.beginPath(); ctx.arc(jx, jy, R, -Math.PI / 2 - x, -Math.PI / 2); ctx.stroke();
    ctx.beginPath(); ctx.arc(jx, jy, R, -Math.PI / 2, -Math.PI / 2 + y); ctx.stroke();
    const [lx, ly] = tip(-x / 2, R + 14), [mx, my] = tip(y / 2, R + 14);
    if (x < .28) label(ctx, 'x', jx - R * Math.sin(x) - W * r1 / 2 - 10, jy - R * Math.cos(x), {align: 'right', base: 'middle', colour: K[2], font: SERIF, size: 18});
    else label(ctx, 'x', lx, ly, {align: 'center', base: 'middle', colour: K[2], font: SERIF, size: 18});
    if (y < .28) label(ctx, 'y', jx + R * Math.sin(y) + W * r2 / 2 + 10, jy - R * Math.cos(y), {align: 'left', base: 'middle', colour: K[2], font: SERIF, size: 18});
    else label(ctx, 'y', mx, my, {align: 'center', base: 'middle', colour: K[2], font: SERIF, size: 18});
    // the shares of the flow, beside the ends of the branches
    const [ax, ay] = tip(-x, L), [bx, by] = tip(y, L);
    const pCol = state.lit === 'p' ? K[1] : INK, pW = state.lit === 'p' ? 600 : '';
    label(ctx, `share ${state.p.toFixed(2)}`, ax - W * r1 / 2 - 8, ay + 4, {align: 'right', colour: pCol, weight: pW, size: 12});
    label(ctx, `share ${(1 - state.p).toFixed(2)}`, bx + W * r2 / 2 + 8, by + 4, {colour: pCol, weight: pW, size: 12});
  });

  const outs = readout(el, [['x', 'left turn <i class="k3">x</i>'], ['y', 'right turn <i class="k3">y</i>'], ['sum', 'angle of the fork <i class="k3">x</i> + <i class="k3">y</i>']]);
  const report = () => {
    const [x, y] = forkAngles(state.p).map(degrees);
    outs.x.textContent = `${x.toFixed(1)}°`; outs.y.textContent = `${y.toFixed(1)}°`; outs.sum.textContent = `${(x + y).toFixed(1)}°`;
  };
  const ps = slider(el.querySelector('.fig-controls'), {label: 'share of the flow to the left, <i class="k2">p</i>', min: .05, max: .95, step: .01, value: state.p, format: v => v.toFixed(2), play: 8,
    oninput: v => { state.p = v; report(); fig.redraw(); }});
  report();
  const cap = el.querySelector(':scope > figcaption'); if (cap) el.append(cap);
  return {
    set(o) { if (o.p !== undefined) { state.p = o.p; ps.setValue(o.p); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
