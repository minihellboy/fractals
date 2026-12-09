// "The St. Petersburg game", the first figure: games played one by one. Each bar is one game; its height is the
// payout 2^J on a log scale. Purple bars are records (larger than every payout before). The dark line is the mean
// payout so far, the dashed line the median so far. Also the helpers that the other figures of the chapter share.
import {canvasIn, animate, readout, label, K, INK, MUTED, LINE, FAINT} from '../../article.mjs';
import {games, median, GAMES} from '../engine-petersburg.mjs';

// ——— shared helpers ———
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const pow2 = k => '2' + [...String(k)].map(c => SUP[c]).join('');
export const group = n => String(Math.round(n)).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
export const num = (v, d = 2) => v.toFixed(d).replace('-', '−');
// a payout as a plain number up to a million, then as a power of 2
export const money = y => y < 1e6 ? group(y) : pow2(Math.round(Math.log2(y)));
export const newSample = (parent, onclick, text = '↻ New sample') => {
  const b = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: text});
  b.addEventListener('click', onclick); parent.append(b); return b;
};
// A frame with light grid lines and labels: xs and ys are [value, text] pairs in pixel coordinates already mapped.
export function grid(ctx, box, xs, ys, {size = 11.5} = {}) {
  ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
  for (const [px, text] of xs) {
    const p = Math.round(px) + .5, align = box.r - p < 14 ? 'right' : p - box.l < 14 ? 'left' : 'center';
    ctx.beginPath(); ctx.moveTo(p, box.t); ctx.lineTo(p, box.b); ctx.stroke();
    label(ctx, text, align === 'right' ? box.r : align === 'left' ? box.l : p, box.b + 15, {align, size});
  }
  for (const [py, text] of ys) { const p = Math.round(py) + .5; ctx.beginPath(); ctx.moveTo(box.l, p); ctx.lineTo(box.r, p); ctx.stroke(); label(ctx, text, box.l - 5, p + 4, {align: 'right', size}); }
  ctx.strokeStyle = LINE; ctx.strokeRect(box.l + .5, box.t + .5, box.r - box.l, box.b - box.t);
}
// Play runs side by side: bring every run to `target` games, a chunk at a time, until `ms` milliseconds are used.
// Returns true when every run has reached the target.
export function lockstep(runs, target, ms) {
  const until = performance.now() + ms;
  for (;;) {
    let behind = false;
    for (const r of runs) if (r.n < target) { r.play(Math.min(20000, target - r.n)); behind = behind || r.n < target; }
    if (!behind) return true;
    if (performance.now() > until) return false;
  }
}

// ——— the figure ———
const START = 12;                       // the replay starts with this many games, so the plot is never empty

export function build(el, {seed = 2, n = GAMES} = {}) {
  const state = {seed, t: 0, shown: 0, lit: null};
  let data = games(n, state.seed);
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  // running mean, running median and records of the games shown
  const stats = k => {
    const pays = data.pays.subarray(0, k);
    let s = 0, best = 0; const means = [], recs = [];
    for (let i = 0; i < k; i++) { s += pays[i]; means.push(s / (i + 1)); if (pays[i] > best) { best = pays[i]; recs.push(i); } }
    return {means, recs, best, total: s, median: k ? median(pays) : NaN, mean: k ? s / k : NaN};
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .85 : .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const k = state.shown, {means, recs} = stats(k), lit = state.lit;
    let top = 10; for (let i = 0; i < k; i++) top = Math.max(top, data.js[i] + 1);
    top = Math.ceil(top / 2) * 2;
    const box = {l: 46, r: w - 12, t: 12, b: h - 30}, bw = (box.r - box.l) / n;
    const X = i => box.l + i * bw, Y = lg => box.b - lg / top * (box.b - box.t);   // lg = log₂ of a payout
    const ys = []; for (let e = 0; e <= top; e += top > 14 ? 4 : 2) ys.push([Y(e), e < 20 ? group(2 ** e) : pow2(e)]);
    const xs = [0, 50, 100, 150, 200].filter(v => v <= n).map(v => [X(v), String(v)]);
    grid(ctx, box, xs, ys, {size: 11});
    label(ctx, 'game →', box.r - 4, box.b + 26, {align: 'right', size: 11});
    label(ctx, 'payout Y (log scale)', box.l + 6, box.t + 14, {colour: K[0], size: 12});
    // the bars
    const isRec = new Set(recs);
    for (let i = 0; i < k; i++) {
      const rec = isRec.has(i);
      ctx.fillStyle = rec ? K[3] : K[0];
      ctx.globalAlpha = rec ? 1 : lit === 'Y' ? 1 : lit === 'rec' ? .35 : .75;
      const x = X(i) + bw * .12, top = Y(data.js[i]);
      ctx.fillRect(x, top, Math.max(1, bw * .76), box.b - top);
      if (rec && (lit === 'rec' || i === recs.at(-1))) { ctx.beginPath(); ctx.arc(X(i) + bw / 2, top - 5, 3.2, 0, 7); ctx.fill(); }
    }
    ctx.globalAlpha = 1;
    if (!k) return;
    // the running median (dashed) and the running mean (dark line)
    let s = [];
    const medLine = []; for (let i = 1; i <= k; i++) { s.push(data.pays[i - 1]); if (i % 4 === 0 || i === k) medLine.push([i, median(s)]); }
    ctx.setLineDash([5, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = lit === 'med' ? 2.6 : 1.5; ctx.beginPath();
    medLine.forEach(([i, m], q) => q ? ctx.lineTo(X(i), Y(Math.log2(m))) : ctx.moveTo(X(i), Y(Math.log2(m))));
    ctx.stroke(); ctx.setLineDash([]);
    ctx.strokeStyle = INK; ctx.lineWidth = lit === 'mean' ? 3.2 : 2; ctx.beginPath();
    means.forEach((m, i) => i ? ctx.lineTo(X(i + 1), Y(Math.log2(m))) : ctx.moveTo(X(1), Y(Math.log2(m))));
    ctx.stroke();
    const last = Math.log2(means[k - 1]);
    label(ctx, 'mean', Math.min(X(k) + 6, box.r - 30), Y(last) - 6, {colour: INK, size: 12, weight: 500});
  });

  const outs = readout(el, [['games', 'Games played'], ['median', 'Median payout'], ['mean', 'Mean so far'], ['share', '<span class="k4">Top game</span> (share of sum)']]);
  const report = () => {
    const {median: m, mean, best, total} = stats(state.shown);
    outs.games.textContent = String(state.shown);
    outs.median.textContent = state.shown ? group(m) : '–';
    outs.mean.textContent = state.shown ? num(mean) : '–';
    outs.share.textContent = state.shown && total > 0 ? `${money(best)} (${Math.round(100 * best / total)} %)` : '–';
    el.dataset.seed = state.seed; el.dataset.shown = state.shown;
  };
  // games come slowly at first, then faster: about 6 seconds for 200 games
  const run = animate(el, dt => {
    state.t += dt * (5 + state.t * .9);
    const k = Math.min(n, Math.floor(state.t));
    if (k !== state.shown) { state.shown = k; report(); fig.redraw(); }
    return k < n;
  });
  const restart = () => { data = games(n, state.seed); state.t = START; state.shown = START; report(); fig.redraw(); run.start(); };
  newSample(el.querySelector('.fig-controls'), () => { state.seed++; restart(); });
  // the first view already shows a full sample; the animation replays it when the figure comes on the screen
  state.shown = n; state.t = n; report(); fig.redraw();
  let first = true;
  el.addEventListener('onscreen', () => { if (first) { first = false; state.t = START; state.shown = START; report(); fig.redraw(); run.start(); } });

  return {
    set(o) { if (o.seed !== undefined) state.seed = o.seed; restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
