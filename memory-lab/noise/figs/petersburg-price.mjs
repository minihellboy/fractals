// "The St. Petersburg game": a price for n games. 200 seeded runs of 100,000 games, played a few milliseconds per
// frame. For n = 10 … 100,000 the table gives the fee log₂ n + c per game (green), the median of the mean payout
// S_n / n (blue) and the share of runs in which the mean payout is above the fee. The plot under it shows the same.
import {canvasIn, animate, slider, label, K, SERIF} from '../../article.mjs';
import {study, logGrid, priceTable, seedList, PRICE} from '../engine-petersburg.mjs';
import {grid, group, num, newSample} from './petersburg.mjs';

const N = PRICE.sizes.at(-1), GRID = logGrid(N, 12, PRICE.sizes);

export function build(el, {first = PRICE.first, offset = 0} = {}) {
  const state = {first, offset, runs: null, rows: null, done: 0, it: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<table class="data-table petersburg-table">
      <thead><tr><th>games <i>n</i></th><th class="petersburg-fee-head">fee <i class="k3">log₂ n</i></th><th>median of <i class="k1">Sₙ/n</i></th><th>runs ahead</th></tr></thead>
      <tbody></tbody></table>
    <div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const body = el.querySelector('tbody'), feeHead = el.querySelector('.petersburg-fee-head');
  const offsetStr = c => c ? `+ ${c.toFixed(2).replace(/\.?0+$/, '')}` : '';

  const fill = () => {
    feeHead.innerHTML = state.offset ? `fee <i class="k3">log₂ n ${offsetStr(state.offset)}</i>` : 'fee <i class="k3">log₂ n</i>';
    body.innerHTML = PRICE.sizes.map((n, i) => {
      const r = state.rows?.[i];
      return `<tr><td>${group(n)}</td><td class="k3">${num(Math.log2(n) + state.offset)}</td><td class="k1">${r ? num(r.median) : '…'}</td><td>${r ? Math.round(r.ahead * 100) + '%' : '…'}</td></tr>`;
    }).join('');
    el.dataset.first = state.first; el.dataset.done = state.rows ? 'true' : 'false'; el.dataset.offset = state.offset;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .62 : .42, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 34, r: w - 12, t: 10, b: h - 24}, lit = state.lit;
    const X = n => box.l + (Math.log10(n) - .7) / 4.6 * (box.r - box.l), Y = v => box.b - v / 24 * (box.b - box.t);
    grid(ctx, box, PRICE.sizes.map(n => [X(n), group(n)]), [0, 8, 16, 24].map(v => [Y(v), String(v)]), {size: 10.5});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'fee' ? 3.2 : 2; ctx.beginPath();
    ctx.moveTo(X(5), Y(Math.log2(5) + state.offset)); ctx.lineTo(X(2e5), Y(Math.log2(2e5) + state.offset)); ctx.stroke();
    if (state.rows) {
      ctx.fillStyle = K[0];
      for (const r of state.rows) { ctx.beginPath(); ctx.arc(X(r.n), Y(r.median), lit === 'med' ? 5.5 : 4.2, 0, 7); ctx.fill(); }
    }
    ctx.restore();
    const feeLbl = state.offset ? `log₂ n ${offsetStr(state.offset)}` : 'log₂ n';
    label(ctx, feeLbl, X(3e3), Math.min(box.b - 6, Y(Math.log2(3e3) + state.offset) + 18), {colour: K[2], size: 13, font: SERIF});
    if (!state.rows) { label(ctx, `playing run ${state.done + 1} of ${PRICE.runs} …`, box.r - 6, box.b - 8, {align: 'right', size: 11}); return; }
    label(ctx, 'median of Sₙ / n', box.l + 8, box.t + 16, {colour: K[0], size: 12});
  });

  const anim = animate(el, dt => {
    if (!state.it) return false;
    const until = performance.now() + (dt > 1 ? 1e9 : 9);
    let step;
    do step = state.it.next(); while (!step.done && performance.now() < until);
    const runs = step.value, done = runs.filter(r => r.n >= N).length;
    if (step.done) { state.runs = runs; state.rows = priceTable(runs, GRID, PRICE.sizes, state.offset); state.it = null; fill(); }
    if (done !== state.done || step.done) { state.done = done; fig.redraw(); }
    return !step.done;
  });
  const start = () => { state.runs = null; state.rows = null; state.done = 0; state.it = study(seedList(state.first, PRICE.runs), GRID, 25000); fill(); fig.redraw(); anim.start(); };
  const controls = el.querySelector('.fig-controls');
  const os = slider(controls, {label: 'Fee offset <i class="k3">c</i>', min: 0, max: 6, step: .25, value: state.offset,
    format: v => v ? `+${v.toFixed(2)}` : '0',
    oninput: v => { state.offset = v; if (state.runs) state.rows = priceTable(state.runs, GRID, PRICE.sizes, state.offset); fill(); fig.redraw(); }});
  newSample(controls, () => { state.first += PRICE.runs; start(); });
  state.it = study(seedList(state.first, PRICE.runs), GRID, 25000);
  fill();

  return {
    set(o) {
      if (o.offset !== undefined) { state.offset = o.offset; os.setValue(o.offset); }
      if (o.first !== undefined && o.first !== state.first) { state.first = o.first; start(); return; }
      if (state.runs) state.rows = priceTable(state.runs, GRID, PRICE.sizes, state.offset);
      fill(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
