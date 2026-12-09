// "Avalanches", a pile from one point: n = 2^k grains on the centre of an empty grid, toppled in slices per frame.
// A cell with h ≥ 4 topples ⌊h/4⌋ times at once. Blue shades: heights 0 … 3. Purple: cells with h ≥ 4 while the
// pile still topples. The stable piles are kept; a larger pile starts from the largest one already made and adds
// the missing grains on the centre (by the abelian property the result is the same).
import {canvasIn, animate, choice, readout, label, K, MUTED} from '../../article.mjs';
import {createPointPile, pointRadius, pileRadius} from '../engine-sandpile.mjs';
import {paintGrid, heightKey, int} from './sandpile.mjs';

export const KS = [10, 12, 14, 16];
const CAP = 2 ** 16, BUDGET = 9, FRAMES = 150;

export function build(el, {k = 14} = {}) {
  const caption = el.querySelector('figcaption');
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const state = {k, lit: null};
  const cache = new Map();             // k → the stable pile of 2^k grains
  let pile = null;

  const choose = () => {
    const n = 2 ** state.k;
    if (cache.has(state.k)) { pile = cache.get(state.k); return; }
    const from = [...cache.keys()].filter(j => j < state.k).sort((a, b) => b - a)[0];
    const start = from ? cache.get(from) : null;
    pile = createPointPile(n - (start ? start.n : 0), CAP, start);
  };
  choose();

  const fig = canvasIn(el.querySelector('.fig-canvas'), 1.06, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const size = Math.min(w, h - 26), ox = (w - size) / 2, R = pointRadius(2 ** state.k) - 4, n = 2 * R + 1;
    paintGrid(ctx, pile.h, pile.L, {x: ox, y: 0, size}, {win: {x0: pile.R - R, y0: pile.R - R, n}});
    if (state.lit === 'n') {
      ctx.strokeStyle = K[1]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.arc(w / 2, size / 2, Math.max(7, size * .04), 0, 7); ctx.stroke();
      label(ctx, `n = ${int(2 ** state.k)} at centre`, ox + 8, 18, {colour: K[1], weight: 600, size: 12.5});
    }
    heightKey(ctx, ox, h - 6, {unstable: true});
    label(ctx, `${n} × ${n} cells`, (w + size) / 2, h - 6, {align: 'right', colour: MUTED, size: 11.5});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, KS.map(j => [j, `<i>n</i> = 2<sup>${j}</sup>`]), state.k, v => { state.k = Number(v); choose(); report(); run.start(); }, 'Number of grains');
  const outs = readout(el, [['n', 'Grains <i class="k2">n</i>'], ['t', 'Topplings'], ['r', 'Radius']]);
  const report = () => {
    outs.n.textContent = int(2 ** state.k);
    outs.t.textContent = int(pile.topplings);
    outs.r.textContent = pile.done ? `${pileRadius(pile)} cells` : '…';
    el.dataset.done = String(pile.done); el.dataset.k = state.k;
    fig.redraw();
  };

  const run = animate(el, dt => {
    if (pile.done) return false;
    const jump = dt > 100, cap = Math.max(200, .0122 * 4 ** state.k / FRAMES), start = performance.now();
    if (jump) pile.relax();
    else for (let visits = 0; !pile.done && visits < cap && performance.now() - start < BUDGET; visits += 5000) pile.relax(Math.min(5000, cap - visits));
    if (pile.done) cache.set(state.k, pile);
    report();
    return !pile.done;
  });
  report();
  el.addEventListener('onscreen', () => { if (!pile.done) run.start(); });

  if (caption) el.append(caption);
  return {
    set(o) { if (o.k !== undefined) { state.k = o.k; picks.select(o.k); choose(); } report(); run.start(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
