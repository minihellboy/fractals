// A set with a chosen dimension at every point of a segment X. The segment is at the bottom; the height is the extra
// coordinate. At each of four heights ρ there are blocks above X: square grids with the spacing ρ / 2^n and about 2^k
// points, where k/n is the largest value of this kind that is at most the target ψ at the base point of the block.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE} from '../../../../article.mjs';
import {TARGETS, blocks} from '../engine.mjs';

const LEVELS = 4, NAMES = [['step', '1 on the left, 2 on the right'], ['ramp', 'From 1 to 2'], ['mid', '3/2 everywhere']];

export function build(el, {target = 'step', n = 4} = {}) {
  const state = {target, n, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .59, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const psi = TARGETS[state.target].psi, l = 44, r = w - 8, S = r - l, strip = 44, base = h - strip - 8, X = x => l + x * S, Y = y => base - y * S;
    // the heights
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.setLineDash([2, 4]);
    for (let level = 1; level <= LEVELS; level++) {
      const rho = 2 ** -(level + 1), y = Math.round(Y(rho)) + .5;
      ctx.beginPath(); ctx.moveTo(l - 4, y); ctx.lineTo(r, y); ctx.stroke();
      if (level < 4) label(ctx, `1/${2 ** (level + 1)}`, l - 7, y + 4, {align: 'right', size: 10.5});
    }
    ctx.setLineDash([]);
    label(ctx, 'height', l - 7, Y(.25) - 14, {align: 'right', size: 10.5});
    // the blocks
    ctx.fillStyle = INK;
    for (let level = 1; level <= LEVELS; level++) for (const b of blocks(psi, level, state.n)) {
      const step = b.rho / 2 ** b.n * S, side = (b.side - 1) * step, x0 = X(b.x) - side / 2, y0 = Y(b.rho);
      if (step >= 2.4) {
        const dot = Math.min(2.2, Math.max(1.3, step * .42));
        for (let i = 0; i < b.side; i++) for (let j = 0; j < b.side; j++) ctx.fillRect(x0 + i * step - dot / 2, y0 - j * step - dot / 2, dot, dot);
      } else {
        ctx.globalAlpha = Math.min(.85, .3 + .09 * b.k); ctx.fillRect(x0 - .7, y0 - side - .7, side + 1.4, side + 1.4); ctx.globalAlpha = 1;
      }
    }
    // the segment X
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'X' ? 5 : 3; ctx.beginPath(); ctx.moveTo(X(0), base); ctx.lineTo(X(1), base); ctx.stroke();
    label(ctx, 'X', l - 7, base + 4, {align: 'right', colour: K[0], size: 12, weight: '600'});
    // the target function ψ under the segment
    const top = base + 12, bottom = h - 6, P = v => bottom - (v - 1) * (bottom - top);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l + .5, Math.round(top) + .5, S - 1, Math.round(bottom - top));
    label(ctx, '2', l - 7, top + 5, {align: 'right', size: 10.5}); label(ctx, '1', l - 7, bottom + 1, {align: 'right', size: 10.5});
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2.2; ctx.beginPath();
    for (let i = 0; i <= 400; i++) { const x = i / 400, y = Math.min(bottom - 1.2, Math.max(top + 1.2, P(psi(x)))); i ? ctx.lineTo(X(x), y) : ctx.moveTo(X(x), y); }
    ctx.stroke();
    label(ctx, 'the target ψ', X(.012), top + 12, {colour: K[1], size: 11});
  });

  const outs = readout(el, [['left', 'A block above the left end: points ='], ['right', 'A block above the right end: points ='], ['values', 'Their values <i>k</i>/<i>n</i> =']]);
  const report = () => {
    const list = blocks(TARGETS[state.target].psi, 1, state.n), a = list[0], b = list.at(-1);
    outs.left.textContent = String(a.side ** 2); outs.right.textContent = String(b.side ** 2);
    outs.values.textContent = `${a.k}/${a.n} and ${b.k}/${b.n}`;
  };
  const controls = el.querySelector('.fig-controls');
  const targets = choice(controls, NAMES, state.target, v => { state.target = v; report(); fig.redraw(); }, 'The target function');
  const ns = slider(controls, {label: 'Denominator <i>n</i>', min: 2, max: 5, step: 1, value: state.n, format: v => String(v), oninput: v => { state.n = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) {
      if (o.target !== undefined) { state.target = o.target; targets.select(o.target); }
      if (o.n !== undefined) { state.n = o.n; ns.setValue(o.n); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
