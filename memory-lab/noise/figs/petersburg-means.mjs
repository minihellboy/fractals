// "The St. Petersburg game": the running mean S_n / n of several seeded runs against the number of games n, on a
// log axis of n up to 2^20. Blue: each run (thin) and the median of the runs (thick). Purple: record payouts, where
// a run jumps. Green: log₂ n. The runs grow side by side from left to right, a few milliseconds of games per frame.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, SERIF} from '../../article.mjs';
import {run, logGrid, median, N_MAX, MEANS} from '../engine-petersburg.mjs';
import {grid, group, num, pow2, newSample, lockstep} from './petersburg.mjs';

const GRID = logGrid(N_MAX, 48), LAST = GRID.length - 1;
const cache = new Map();                  // seed → run, shared by every copy of the figure
const runFor = seed => { if (!cache.has(seed)) cache.set(seed, run(seed, GRID)); return cache.get(seed); };
const YMAX = 44;

export function build(el, {runs = 6, first = MEANS.first} = {}) {
  const state = {runs, first, target: 1, lit: null};
  let list = [];
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  // the grid index of the largest n that every run has reached
  const reached = () => { let g = 0; const n = Math.min(...list.map(r => r.n)); while (g < LAST && GRID[g + 1] <= n) g++; return GRID[g] <= n ? g : -1; };

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .8 : el.clientWidth < 900 ? .6 : .44, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 14, t: 12, b: h - 32}, lit = state.lit, small = w < 600;
    const X = n => box.l + Math.log2(n) / 20 * (box.r - box.l), Y = v => box.b - Math.min(v, YMAX * 1.05) / YMAX * (box.b - box.t);
    const xs = []; for (let e = 0; e <= 20; e += small ? 5 : 2) xs.push([X(2 ** e), e < 11 ? group(2 ** e) : pow2(e)]);
    const ys = []; for (let v = 0; v <= YMAX; v += 10) ys.push([Y(v), String(v)]);
    grid(ctx, box, xs, ys, {size: 11});
    label(ctx, 'games n (log scale) →', box.r - 4, box.b + 29, {align: 'right', size: 11});
    label(ctx, 'mean payout Sₙ / n', box.l + 6, box.t + 14, {colour: K[0], size: 12});
    const g = reached();
    // green: log₂ n
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'log' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(X(1), Y(0)); ctx.lineTo(X(N_MAX), Y(20)); ctx.stroke();
    label(ctx, 'log₂ n', box.r - 6, Y(19.4) + 24, {align: 'right', colour: K[2], size: 14, font: SERIF, weight: 500});
    if (g < 0) return;
    const nNow = GRID[g];
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // each run: the grid means, with a vertical jump at each record
    const thick = list.length === 1;
    for (const r of list) {
      ctx.strokeStyle = K[0]; ctx.globalAlpha = thick ? 1 : lit === 'S' ? .8 : .4; ctx.lineWidth = thick ? 2.2 : 1.2; ctx.beginPath();
      let q = 0, started = false;
      const to = (n, v) => { started ? ctx.lineTo(X(n), Y(v)) : ctx.moveTo(X(n), Y(v)); started = true; };
      for (let i = 0; i <= g; i++) {
        while (q < r.records.length && r.records[q].n <= GRID[i]) { const rec = r.records[q++]; if (rec.n > 1 && rec.n <= nNow) { to(rec.n - 1, rec.before); to(rec.n, rec.after); } }
        to(GRID[i], r.means[i]);
      }
      ctx.stroke();
    }
    ctx.globalAlpha = 1;
    // the median of the runs
    if (!thick) {
      ctx.strokeStyle = K[0]; ctx.lineWidth = lit === 'S' ? 3.6 : 2.6; ctx.beginPath();
      for (let i = 0; i <= g; i++) { const m = median(list.map(r => r.means[i])); i ? ctx.lineTo(X(GRID[i]), Y(m)) : ctx.moveTo(X(GRID[i]), Y(m)); }
      ctx.stroke();
    }
    // purple: the records that move the mean visibly
    ctx.fillStyle = K[3];
    for (const r of list) for (const rec of r.records) {
      if (rec.n > nNow || rec.n < 2 || rec.after - rec.before < .6) continue;
      ctx.beginPath(); ctx.arc(X(rec.n), Y(rec.after), lit === 'rec' ? 4.6 : 3, 0, 7); ctx.fill();
    }
    ctx.restore();
  });

  const outs = readout(el, [['n', 'Games <i>n</i>'], ['log', '<i class="k3">log₂ n</i>'], ['median', 'Median of the runs']]);
  const report = () => {
    const g = reached();
    outs.n.textContent = g < 0 ? '–' : group(GRID[g]);
    outs.log.textContent = g < 0 ? '–' : num(Math.log2(GRID[g]));
    outs.median.textContent = g < 0 ? '–' : num(median(list.map(r => r.means[g])));
    el.dataset.n = g < 0 ? 0 : GRID[g]; el.dataset.runs = list.length; el.dataset.first = state.first;
  };

  const anim = animate(el, dt => {
    const all = dt > 1;
    if (all) state.target = N_MAX;
    const done = lockstep(list, state.target, all ? 1e9 : 9);
    if (done) {
      if (state.target >= N_MAX) { report(); fig.redraw(); return false; }
      state.target = Math.min(N_MAX, Math.ceil(state.target * 1.12) + 1);
    }
    report(); fig.redraw();
    return true;
  });
  const start = () => {
    list = Array.from({length: state.runs}, (_, i) => runFor(state.first + i));
    state.target = Math.max(1, Math.min(...list.map(r => r.n)));
    report(); fig.redraw(); anim.start();
  };
  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, MEANS.runs.map(k => [k, k === 1 ? '1 run' : `${k} runs`]), state.runs, v => { state.runs = Number(v); start(); }, 'Number of runs');
  newSample(controls, () => { state.first += 100; start(); });
  list = Array.from({length: state.runs}, (_, i) => runFor(state.first + i));
  report();
  el.addEventListener('onscreen', () => { if (Math.min(...list.map(r => r.n)) < N_MAX) anim.start(); });

  return {
    set(o) { if (o.runs !== undefined) { state.runs = o.runs; picks.select(o.runs); } if (o.first !== undefined) state.first = o.first; start(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
