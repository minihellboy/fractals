// "A walk hits a wall", the first figure: 200 random walks from the same start k, drawn as position against step,
// until each hits a wall (0 or N = 48). A walk that ends at 0 gets a purple dot on the lower wall, a walk that ends at
// N one on the upper wall. The readings count the walks that ended at 0 and compare the fraction with the exact
// u_k = 1 − k/N. The time axis grows with the animation, so that the long walks stay in view.
// Also exports the drawing helpers of the chapter.
import {canvasIn, animate, slider, readout, label, K, INK, LINE, FAINT, SERIF} from '../../article.mjs';
import {sampleWalks, ruinExact, WALKS} from '../engine-ruin.mjs';

export const fmt = (v, d = 3) => v.toFixed(d).replace('-', '−');
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹';
// 9.9 · 10⁻⁵ for small numbers
export const sci = (v, d = 1) => { const [m, e] = v.toExponential(d).split('e'); return `${m} · 10${e.startsWith('-') ? '⁻' : ''}${[...e.replace(/[-+]/, '')].map(c => SUP[c]).join('')}`; };
// a probability: three decimals, or 1 − (a small number) when it is very close to 1
export const prob = v => 1 - v < 5e-4 && v < 1 ? `1 − ${sci(1 - v)}` : fmt(v);
export const group = n => String(n).replace(/\B(?=(\d{3})+(?!\d))/g, ',');

// A light frame with horizontal grid lines at the given values.
export function grid(ctx, box, Y, ys, yfmt = String) {
  ctx.lineWidth = 1;
  for (const v of ys) { const py = Math.round(Y(v)) + .5; ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(box.l, py); ctx.lineTo(box.r, py); ctx.stroke(); label(ctx, yfmt(v), box.l - 6, py + 4, {align: 'right', size: 11}); }
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l + .5, box.t + .5, box.r - box.l, box.b - box.t);
}
export function newButton(parent, text, onclick) {
  const b = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: text});
  b.addEventListener('click', onclick); parent.append(b); return b;
}

const FOLLOW = 5;          // walks drawn strong

export function build(el, {k = WALKS.k, seed = WALKS.seed} = {}) {
  const {N, p, count} = WALKS;
  const state = {k, seed, t: 0, lit: null};
  let sample = sampleWalks(state.k, N, p, count, state.seed);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  let outs = null;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 84, t: 14, b: h - 30}, lit = state.lit;
    const tmax = Math.min(sample.longest * 1.04, Math.max(300, state.t * 1.12));
    const X = t => box.l + t / tmax * (box.r - box.l), Y = v => box.b - v / N * (box.b - box.t);
    grid(ctx, box, Y, [0, 12, 24, 36, 48]);
    // time ticks
    const step = [100, 200, 500, 1000, 2000].find(s => tmax / s <= 6) || 5000;
    for (let t = 0; t <= tmax; t += step) label(ctx, group(t), X(t), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'step t →', box.r, box.b + 28, {align: 'right', size: 11});
    // the walls
    ctx.strokeStyle = K[3]; ctx.lineWidth = lit === 'N' ? 4 : 2.4;
    for (const v of [0, N]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); }
    // the walks, up to the current step; a pixel holds several steps when the axis is long
    const t = Math.floor(state.t), stride = Math.max(1, Math.floor(tmax / (box.r - box.l) / 2));
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t - 3, box.r - box.l, box.b - box.t + 6); ctx.clip();
    // all walks faint; the first few are drawn strong, so that single paths can be followed
    ctx.strokeStyle = K[0]; ctx.lineJoin = 'round';
    for (let i = sample.walks.length - 1; i >= 0; i--) {
      const w = sample.walks[i], last = Math.min(t, w.steps), path = w.path, follow = i < FOLLOW;
      ctx.globalAlpha = follow ? (last < w.steps ? 1 : .55) : last < w.steps ? (lit === 'k' ? .3 : .16) : .07;
      ctx.lineWidth = follow ? (lit === 'k' ? 2.2 : 1.5) : 1;
      const st = follow ? Math.max(1, Math.floor(stride / 2)) : stride;
      ctx.beginPath(); ctx.moveTo(X(0), Y(path[0]));
      for (let j = st; j < last; j += st) ctx.lineTo(X(j), Y(path[j]));
      ctx.lineTo(X(last), Y(path[last])); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    // where the walks that have ended hit a wall
    let ruined = 0, won = 0;
    ctx.fillStyle = K[3];
    for (const w of sample.walks) if (w.steps <= t) {
      w.end === 0 ? ruined++ : won++;
      ctx.beginPath(); ctx.arc(X(w.steps), Y(w.end), 2.6, 0, 7); ctx.fill();
    }
    ctx.restore();
    // the start (drawn inside the left frame edge so it never overlaps the y-axis labels)
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.moveTo(box.l + 9, Y(state.k)); ctx.lineTo(box.l + 1, Y(state.k) - 4.5); ctx.lineTo(box.l + 1, Y(state.k) + 4.5); ctx.fill();
    // the tally beside each wall
    const tx = box.r + 8;
    label(ctx, `N = ${N}`, tx, Y(N) + 4, {colour: K[3], font: SERIF, size: 14});
    label(ctx, `${won} won`, tx, Y(N) + 20, {colour: INK, size: 11.5});
    label(ctx, '0', tx, Y(0) + 4, {colour: K[3], font: SERIF, size: 14});
    label(ctx, `${ruined} ruined`, tx, Y(0) - 10, {colour: INK, size: 11.5});
    const still = count - ruined - won;
    if (still) label(ctx, `${still} still`, tx, Y(N / 2) - 2, {colour: K[0], size: 11.5});
    if (still) label(ctx, 'walking', tx, Y(N / 2) + 12, {colour: K[0], size: 11.5});
    report(ruined, won);
  });

  outs = readout(el, [['ruined', 'Ended at <i class="k4">0</i>'], ['fraction', 'Fraction'], ['exact', 'Exact <i class="k3">u</i><sub><i class="k1">k</i></sub> = 1 − <i class="k1">k</i>/<i class="k4">N</i>']]);
  function report(ruined, won) {
    if (!outs) return;
    const done = ruined + won;
    outs.ruined.textContent = `${ruined} of ${done}`;
    outs.fraction.textContent = done ? fmt(ruined / done) : '…';
    outs.exact.textContent = fmt(ruinExact(state.k, N, p));
    el.dataset.done = String(done === count);
  }

  const run = animate(el, dt => {
    state.t += dt * (150 + .8 * state.t);
    if (state.t >= sample.longest) state.t = sample.longest;
    fig.redraw();
    return state.t < sample.longest;
  });
  fig.redraw();
  const restart = () => { sample = sampleWalks(state.k, N, p, count, state.seed); state.t = 0; fig.redraw(); run.start(); };
  const controls = el.querySelector('.fig-controls');
  const kSlider = slider(controls, {label: 'Start <i class="k1">k</i>', min: 1, max: N - 1, step: 1, value: state.k, oninput: v => { state.k = v; restart(); }});
  newButton(controls, '↻ New sample', () => { state.seed++; restart(); });
  const cap = el.querySelector('figcaption'); if (cap) el.append(cap);
  // before the walks start, show them a little way in, so that the first view is not empty
  state.t = 60; fig.redraw();
  el.addEventListener('onscreen', () => { if (state.t < sample.longest) run.start(); });

  return {
    set(o) { if (o.k !== undefined) { state.k = o.k; kSlider.setValue(o.k); } if (o.seed !== undefined) state.seed = o.seed; restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
