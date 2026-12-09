// "Avalanches", order does not matter: the same unstable pile relaxed twice. Left, the work list is a queue (first
// in, first out); right, a stack (last in, first out). Blue shades: heights 0 … 3. Purple: cells with h ≥ 4, which
// wait in the list. A purple trail marks the cells that toppled lately. At the end both grids and both tables of
// topplings per cell are compared cell by cell.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED} from '../../article.mjs';
import {criticalPile, makePile, createRelaxer} from '../engine-sandpile.mjs';
import {paintGrid, heightKey, int} from './sandpile.mjs';

const L = 32, SECONDS = 7, TRAIL = 1.6;

export function build(el, {seed = 1, extra = 16} = {}) {
  const caption = el.querySelector('figcaption');
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const state = {seed, extra, t: 0, total: 0, lit: null};
  let sides = [];
  const reset = () => {
    const {pile} = criticalPile(L, state.seed), h = Int32Array.from(pile.h);
    h[(L / 2) * L + L / 2] += state.extra;
    sides = ['queue', 'stack'].map(order => { const p = makePile(L, h); return {order, pile: p, relax: createRelaxer(p, order), trail: new Float32Array(L * L)}; });
    // the length of the run, to pace the animation: the same for both orders
    state.total = createRelaxer(makePile(L, h), 'queue').run().topplings;
    state.t = 0;
    el.dataset.seed = state.seed;
  };
  reset();

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 600 ? .68 : .58, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const gap = Math.max(14, w * .04), size = Math.min((w - gap) / 2, h - 58);
    const maxU = state.lit === 'u' ? Math.max(1, ...sides.flatMap(s => [...s.relax.counts])) : 1;
    sides.forEach((s, k) => {
      const x = k * (size + gap);
      const wide = size > 260;
      label(ctx, s.order === 'queue' ? (wide ? 'queue: oldest unstable cell first' : 'queue: oldest first') : (wide ? 'stack: newest unstable cell first' : 'stack: newest first'), x, 14, {colour: MUTED, size: 12.5});
      const glow = state.lit === 'h' ? null : state.lit === 'u' ? i => (s.relax.counts[i] ? Math.min(1, .25 + .75 * Math.log1p(s.relax.counts[i]) / Math.log1p(maxU)) : 0) : i => s.trail[i];
      paintGrid(ctx, s.pile.h, L, {x, y: 22, size}, {glow});
      label(ctx, wide ? `${int(s.relax.topplings)} topplings, ${int(s.relax.pending)} waiting` : `${int(s.relax.pending)} waiting`, x, 22 + size + 17, {colour: state.lit === 'u' ? K[3] : s.relax.done ? INK : MUTED, weight: state.lit === 'u' ? 600 : '', size: 12});
    });
    heightKey(ctx, 0, h - 4, {unstable: true});
  });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [[16, '+16 grains'], [64, '+64'], [256, '+256']], state.extra, v => { state.extra = Number(v); reset(); report(); run.start(); }, 'Grains added on the centre');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed++; reset(); report(); run.start(); });
  const replay = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  replay.addEventListener('click', () => { reset(); report(); run.start(); });
  controls.append(again, replay);
  const outs = readout(el, [['q', 'Topplings, queue'], ['s', 'Topplings, stack'], ['eq', 'Same result']]);
  const report = () => {
    const [a, b] = sides;
    outs.q.textContent = int(a.relax.topplings); outs.s.textContent = int(b.relax.topplings);
    const done = a.relax.done && b.relax.done;
    outs.eq.textContent = done ? (a.pile.h.every((v, i) => v === b.pile.h[i]) && a.relax.counts.every((v, i) => v === b.relax.counts[i]) ? 'yes' : 'no') : '…';
    el.dataset.done = String(done);
    fig.redraw();
  };

  const run = animate(el, dt => {
    const jump = dt > 100;
    state.t += jump ? SECONDS : dt;
    const goal = Math.min(state.total, Math.ceil(state.t / SECONDS * state.total));
    for (const s of sides) {
      if (!jump) for (let i = 0; i < s.trail.length; i++) if (s.trail[i]) s.trail[i] = Math.max(0, s.trail[i] - dt / TRAIL);
      while (s.relax.topplings < goal && !s.relax.done) { const j = s.relax.step(); if (j >= 0) s.trail[j] = 1; }
      if (jump) s.trail.fill(0);
    }
    report();
    return !(sides[0].relax.done && sides[1].relax.done) || sides.some(s => s.trail.some(v => v > 0));
  });
  report();
  el.addEventListener('onscreen', () => { if (!sides[0].relax.done || !sides[1].relax.done) run.start(); });

  if (caption) el.append(caption);
  return {
    set(o) {
      if (o.extra !== undefined) { state.extra = o.extra; picks.select(o.extra); }
      if (o.seed !== undefined) state.seed = o.seed;
      reset(); report(); run.start();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
