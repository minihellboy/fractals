// "The St. Petersburg game": Feller's weak law. The ratio S_n / (n log₂ n) of 64 seeded runs against n on a log
// axis. Blue: the band from the 10th to the 90th percentile of the runs, and their median. Green: the limit 1.
// The runs grow side by side, a few milliseconds of games per frame.
import {canvasIn, animate, readout, label, K, SERIF} from '../../article.mjs';
import {run, logGrid, ratioAt, N_MAX, RATIO} from '../engine-petersburg.mjs';
import {grid, group, num, pow2, newSample, lockstep} from './petersburg.mjs';

const GRID = logGrid(N_MAX, 24), LAST = GRID.length - 1, FROM = GRID.indexOf(4);
const YMAX = 3;

export function build(el, {first = RATIO.first, runs = RATIO.runs} = {}) {
  const state = {first, target: 4, lit: null, rows: []};      // rows[g] = [q10, q50, q90] at GRID[g]
  let list = [];
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const reached = () => { const n = Math.min(...list.map(r => r.n)); let g = FROM - 1; while (g < LAST && GRID[g + 1] <= n) g++; return g; };
  const update = () => { const g = reached(); for (let i = Math.max(FROM, state.rows.length); i <= g; i++) state.rows[i] = ratioAt(list, GRID, i); };

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .8 : .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 36, r: w - 12, t: 12, b: h - 38}, lit = state.lit, small = w < 480;
    const X = n => box.l + (Math.log2(n) - 2) / 18 * (box.r - box.l), Y = v => box.b - Math.min(v, YMAX * 1.1) / YMAX * (box.b - box.t);
    const xs = []; for (let e = 2; e <= 20; e += small ? 6 : 3) xs.push([X(2 ** e), e < 10 ? group(2 ** e) : pow2(e)]);
    grid(ctx, box, xs, [0, .5, 1, 1.5, 2, 2.5, 3].map(v => [Y(v), String(v)]), {size: 11});
    label(ctx, 'games n (log scale) →', box.r, box.b + 31, {align: 'right', size: 11});
    label(ctx, 'Sₙ / (n log₂ n)', box.l + 6, box.t + 15, {colour: K[0], size: 13, font: SERIF});
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'one' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(box.l, Y(1)); ctx.lineTo(box.r, Y(1)); ctx.stroke();
    label(ctx, 'limit 1', box.r - 6, Y(1) + 16, {align: 'right', colour: K[2], size: 12, weight: 500});
    const rows = state.rows, g = rows.length - 1;
    if (g < FROM) return;
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.fillStyle = K[0]; ctx.globalAlpha = lit === 'band' ? .3 : .17; ctx.beginPath();
    for (let i = FROM; i <= g; i++) i === FROM ? ctx.moveTo(X(GRID[i]), Y(rows[i][2])) : ctx.lineTo(X(GRID[i]), Y(rows[i][2]));
    for (let i = g; i >= FROM; i--) ctx.lineTo(X(GRID[i]), Y(rows[i][0]));
    ctx.closePath(); ctx.fill(); ctx.globalAlpha = 1;
    ctx.strokeStyle = K[0]; ctx.lineWidth = lit === 'S' ? 3.4 : 2.2; ctx.beginPath();
    for (let i = FROM; i <= g; i++) i === FROM ? ctx.moveTo(X(GRID[i]), Y(rows[i][1])) : ctx.lineTo(X(GRID[i]), Y(rows[i][1]));
    ctx.stroke();
    ctx.restore();
  });

  const outs = readout(el, [['n', 'Games <i>n</i>'], ['median', 'Median ratio'], ['band', 'Middle 80%']]);
  const report = () => {
    const g = state.rows.length - 1, r = state.rows[g];
    outs.n.textContent = g < FROM ? '–' : group(GRID[g]);
    outs.median.textContent = g < FROM ? '–' : num(r[1]);
    outs.band.textContent = g < FROM ? '–' : `${num(r[0])} to ${num(r[2])}`;
    el.dataset.n = g < FROM ? 0 : GRID[g]; el.dataset.first = state.first;
  };
  const anim = animate(el, dt => {
    const all = dt > 1;
    if (all) state.target = N_MAX;
    const done = lockstep(list, state.target, all ? 1e9 : 9);
    if (done) {
      update();
      if (state.target >= N_MAX) { report(); fig.redraw(); return false; }
      state.target = Math.min(N_MAX, Math.ceil(state.target * 1.12) + 1);
    }
    report(); fig.redraw();
    return true;
  });
  const start = () => {
    list = Array.from({length: runs}, (_, i) => run(state.first + i, GRID));
    state.rows = []; state.target = 4; report(); fig.redraw(); anim.start();
  };
  newSample(el.querySelector('.fig-controls'), () => { state.first += runs; start(); });
  list = Array.from({length: runs}, (_, i) => run(state.first + i, GRID));
  report();
  el.addEventListener('onscreen', () => { if (state.target < N_MAX || state.rows.length <= LAST) anim.start(); });

  return {
    set(o) { if (o.first !== undefined) state.first = o.first; start(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
