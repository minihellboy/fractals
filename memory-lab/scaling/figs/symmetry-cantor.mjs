// "Symmetry under zoom", the Cantor set. Top: the middle-third Cantor set C in the window from 0 to 1, drawn to the
// resolution of the screen. The ochre funnel shows the zoom by b: the part of C from 0 to 1/b is stretched to fill
// the window. Middle: the copy b·C. Bottom: both, C in the upper half and the copy in the lower half, with the
// mismatch (the Hausdorff distance) as a red bar between the two points that are farthest from the other set.
import {canvasIn, slider, readout, label, K, INK, MUTED, LINE, RED, SERIF} from '../../article.mjs';
import {cantorLeftEnds, zoomedCantor, cantorMismatch, zoomOf, log3} from '../engine-symmetry.mjs';

const U_TOP = 3.2;
const bText = u => { const k = Math.round(u); return Math.abs(u - k) < 1e-9 ? String(3 ** k) : zoomOf(u).toFixed(3); };

export function build(el, {b = 2} = {}) {
  const state = {u: log3(b), lit: null};
  const cap = el.querySelector('figcaption');
  const before = node => { cap ? cap.before(node) : el.append(node); return node; };
  const box = before(Object.assign(document.createElement('div'), {className: 'fig-canvas'}));

  const bars = (ctx, list, X, y, hgt, colour) => {
    ctx.fillStyle = colour;
    for (const [a, c] of list) { const x = X(a), wd = Math.max(1, X(c) - x); ctx.fillRect(x, y, wd, hgt); }
  };

  const fig = canvasIn(box, .4, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = zoomOf(state.u), L = 34, Rr = w - 12, X = x => L + x * (Rr - L);
    const unit = h / 100, row = 13 * unit;
    const yC = 6 * unit, yFun = yC + row, yCopy = 44 * unit, yBoth = 70 * unit, yAx = yBoth + row + 4;
    // the resolution of the screen: intervals of about one pixel
    const n = Math.max(2, Math.min(12, Math.round(Math.log(Rr - L) / Math.log(3)))), nb = Math.max(2, Math.min(13, Math.round(Math.log(b * (Rr - L)) / Math.log(3))));
    const C = Array.from(cantorLeftEnds(n), a => [a, a + 3 ** -n]), copy = zoomedCantor(b, nb);
    // guides at 1/3 and 2/3
    ctx.strokeStyle = LINE; ctx.setLineDash([3, 4]); ctx.lineWidth = 1;
    for (const x of [1 / 3, 2 / 3]) { ctx.beginPath(); ctx.moveTo(X(x), yC - 2); ctx.lineTo(X(x), yBoth + row + 2); ctx.stroke(); }
    ctx.setLineDash([]);
    // the funnel: [0, 1/b] of C is stretched onto [0, 1]
    const f = Math.min(1, 1 / b);
    ctx.fillStyle = K[1]; ctx.globalAlpha = state.lit === 'b' ? .22 : .12;
    ctx.fillRect(X(0), yC - 3, X(f) - X(0), row + 6);
    ctx.beginPath(); ctx.moveTo(X(0), yFun + 3); ctx.lineTo(X(f), yFun + 3); ctx.lineTo(X(1), yCopy - 3); ctx.lineTo(X(0), yCopy - 3); ctx.fill();
    ctx.globalAlpha = 1; ctx.strokeStyle = K[1]; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(X(f), yFun + 3); ctx.lineTo(X(1), yCopy - 3); ctx.stroke();
    label(ctx, `1/b`, X(f), yC - 6 > 8 ? yC - 2 : yC + row + 12, {align: 'center', colour: K[1], size: 11});
    // the rows
    bars(ctx, C, X, yC, row, K[0]);
    bars(ctx, copy, X, yCopy, row, K[1]);
    bars(ctx, C, X, yBoth, row / 2, K[0]);
    bars(ctx, copy, X, yBoth + row / 2, row / 2, K[1]);
    label(ctx, 'C', L - 8, yC + row * .72, {align: 'right', colour: K[0], font: SERIF, size: 16});
    label(ctx, 'b·C', L - 8, yCopy + row * .72, {align: 'right', colour: K[1], font: SERIF, size: 15});
    label(ctx, 'both', L - 8, yBoth + row * .66, {align: 'right', colour: MUTED, size: 11});
    for (const [x, t] of [[0, '0'], [1 / 3, '1/3'], [2 / 3, '2/3'], [1, '1']]) label(ctx, t, X(x), yAx + 10, {align: 'center', size: 11});
    // the mismatch
    const m = cantorMismatch(b);
    if (m.d > 0) {
      const ya = m.inCopy ? yBoth + row * .75 : yBoth + row * .25, yb = m.inCopy ? yBoth + row * .25 : yBoth + row * .75, xm = Math.min(X(m.from), X(m.to)), xM = Math.max(X(m.from), X(m.to));
      ctx.strokeStyle = RED; ctx.fillStyle = RED; ctx.lineWidth = state.lit === 'd' ? 3.4 : 2.2;
      ctx.beginPath(); ctx.moveTo(X(m.from), ya); ctx.lineTo(X(m.from), yBoth - 5); ctx.lineTo(X(m.to), yBoth - 5); ctx.lineTo(X(m.to), yb); ctx.stroke();
      label(ctx, `d = ${m.d.toFixed(3)}`, Math.max(L + 34, Math.min(Rr - 34, (xm + xM) / 2)), yBoth - 9, {align: 'center', colour: RED, weight: 600});
    } else {
      label(ctx, 'd = 0: the copy is C', X(.5), yBoth - 9, {align: 'center', colour: K[3], weight: 600});
    }
  });

  const controls = before(Object.assign(document.createElement('div'), {className: 'fig-controls'}));
  const us = slider(controls, {label: 'zoom <i class="k2">b</i>', min: 0, max: U_TOP, step: 'any', value: state.u, format: v => `b = ${bText(v)}`, play: 16,
    oninput: v => { state.u = v; report(); fig.redraw(); }});
  const outs = readout(el, [['d', 'mismatch <i>d</i> ='], ['pow', 'log<sub>3</sub> <i class="k2">b</i> =']]);
  before(el.querySelector('.fig-readout'));
  const report = () => {
    const m = cantorMismatch(zoomOf(state.u));
    outs.d.textContent = m.d.toFixed(3);
    outs.pow.textContent = state.u.toFixed(3);
  };
  report();
  return {
    set(o) { if (o.b !== undefined) state.u = log3(o.b); us.setValue(state.u); report(); fig.redraw(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
