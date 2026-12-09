// "Count the words": a program reads Alice's Adventures in Wonderland word by word into a hash map, and the figure
// plots the count f of each word against its rank r, while the program runs. Zipf's table for Ulysses (purple)
// and the line f = C / r of slope −1 through the counts of Alice (green) are drawn on the same axes.
import {canvasIn, animate, choice, readout, label, K, MUTED, LINE, FAINT} from '../../article.mjs';
import {wordsOf, ranked, rankSteps, fitSlope, zipfConstant, ULYSSES} from '../engine-zipf.mjs';
import {TEXT} from './zipf-text.mjs';
import {logAxes, int, minus, TABLE_RANKS, tableHTML} from './zipf-plot.mjs';

const WORDS = wordsOf(TEXT), RATE = 5000;           // words read per second
const LIN = {ranks: 60, top: 3000};                  // the window of the linear axes

export function build(el, {axes = 'log'} = {}) {
  const caption = el.querySelector('figcaption');
  const state = {axes, read: 0, t: 0, lit: null};
  let counts = new Map(), steps = [], C = null;
  el.innerHTML = `<div class="zipf-split">
      <div class="zipf-left">
        <pre class="zipf-code" aria-label="The program"><span class="zipf-note">// a hash map: word → count</span>
count = {}
<b>for</b> word <b>in</b> text:
    count[word] += 1
<span class="zipf-note">// largest count first</span>
ranked = sort(count)</pre>
        <p class="zipf-trace" aria-live="off"></p>
        <div class="zipf-rows"></div>
      </div>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>`;
  const trace = el.querySelector('.zipf-trace'), rows = el.querySelector('.zipf-rows'), controls = el.querySelector('.fig-controls');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .74, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 50, r: w - 14, t: 12, b: h - 38}, lit = state.lit;
    let X, Y;
    if (state.axes === 'log') ({X, Y} = logAxes(ctx, box, {x0: 0, x1: 4.6, y0: -.25, y1: 4, litX: lit === 'r'}));
    else {
      X = r => box.l + (r - .5) / LIN.ranks * (box.r - box.l); Y = f => box.b - f / LIN.top * (box.b - box.t);
      ctx.lineWidth = 1;
      for (let f = 0; f <= LIN.top; f += 1000) { ctx.strokeStyle = f ? FAINT : LINE; ctx.beginPath(); ctx.moveTo(box.l, Y(f)); ctx.lineTo(box.r, Y(f)); ctx.stroke(); label(ctx, int(f), box.l - 6, Y(f) + 4, {align: 'right', size: 11}); }
      for (const r of [1, 10, 20, 30, 40, 50, 60]) label(ctx, String(r), X(r), box.b + 15, {align: 'center', size: 11, colour: lit === 'r' ? K[0] : undefined, weight: lit === 'r' ? 600 : ''});
      ctx.strokeStyle = LINE; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
      if (lit === 'r') { ctx.strokeStyle = K[0]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke(); }
      label(ctx, 'rank r →', box.r, box.b + 30, {align: 'right', colour: lit === 'r' ? K[0] : undefined, weight: lit === 'r' ? 600 : ''}); label(ctx, 'count f', box.l + 8, box.t + 16);
    }
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // the line f = C / r through the counts of Alice
    if (C) {
      ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'C' ? 3 : 1.6; ctx.setLineDash([6, 4]); ctx.beginPath();
      for (let i = 0; i <= 200; i++) { const r = state.axes === 'log' ? 10 ** (4.6 * i / 200) : .5 + LIN.ranks * i / 200; i ? ctx.lineTo(X(r), Y(C / r)) : ctx.moveTo(X(r), Y(C / r)); }
      ctx.stroke(); ctx.setLineDash([]);
    }
    // Zipf's table for Ulysses
    ctx.fillStyle = K[3];
    for (const [r, f] of ULYSSES.table) { ctx.beginPath(); ctx.arc(X(r), Y(f), lit === 'U' ? 5.5 : 4, 0, 7); ctx.fill(); }
    // the counts of Alice: one step per count; all words with that count share it
    ctx.strokeStyle = K[0]; ctx.fillStyle = K[0]; ctx.lineCap = 'round'; ctx.lineWidth = lit === 'f' ? 4.5 : 3;
    for (const s of steps) {
      if (state.axes === 'linear' && s.from > LIN.ranks) break;
      const end = Math.min(s.to, state.axes === 'log' ? 1e9 : LIN.ranks);
      if (end === s.from) { ctx.beginPath(); ctx.arc(X(s.from), Y(s.count), ctx.lineWidth / 2 + .4, 0, 7); ctx.fill(); continue; }
      ctx.beginPath(); ctx.moveTo(X(s.from), Y(s.count)); ctx.lineTo(X(end), Y(s.count)); ctx.stroke();
    }
    ctx.restore();
    // legend
    const lx = box.r - 10, ly = box.t + 18;
    label(ctx, 'Alice, counted here', lx, ly, {align: 'right', colour: K[0]});
    label(ctx, 'Ulysses, Zipf’s table (1949)', lx, ly + 17, {align: 'right', colour: K[3]});
    if (C) label(ctx, `f = C / r,  C = ${int(C)}`, lx, ly + 34, {align: 'right', colour: K[2]});
    if (state.axes === 'linear') label(ctx, 'first 60 ranks', box.l + 8, box.t + 34, {colour: MUTED});
  });

  const outs = readout(el, [['n', 'Words read'], ['d', 'Different words'], ['s', 'Fitted slope']]);
  const show = () => {
    steps = rankSteps(counts); C = state.read > 2000 ? zipfConstant(steps) : null;
    const n = state.read, w = WORDS[Math.max(0, n - 1)];
    trace.innerHTML = n ? `word ${int(n)} of ${int(WORDS.length)}: <b>“${w}”</b> → count = ${counts.get(w)}` : 'not started';
    const table = ranked(counts);
    rows.innerHTML = tableHTML(TABLE_RANKS.map(r => ({r, ...(table[r - 1] || {})})));
    outs.n.textContent = int(n); outs.d.textContent = int(counts.size);
    const fit = n > 2000 ? fitSlope(steps, n) : null;
    outs.s.textContent = fit ? minus(fit.slope.toFixed(2)) : '–';
    fig.redraw();
  };
  const readTo = k => { for (let i = state.read; i < k; i++) counts.set(WORDS[i], (counts.get(WORDS[i]) || 0) + 1); state.read = Math.max(state.read, k); };

  const run = animate(el, dt => {
    state.t += dt * RATE;
    const k = Math.min(WORDS.length, Math.floor(state.t));
    if (k > state.read) { readTo(k); show(); }
    return k < WORDS.length;
  });
  const restart = () => { counts = new Map(); state.read = 0; state.t = 0; show(); run.start(); };

  const picks = choice(controls, [['log', 'log–log axes'], ['linear', 'linear axes']], state.axes, v => { state.axes = v; fig.redraw(); }, 'Axes');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Read again'});
  again.addEventListener('click', restart); controls.append(again);
  show();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });
  if (caption) el.append(caption);
  return {
    set(o) { if (o.axes) { state.axes = o.axes; picks.select(o.axes); } if (o.all) { readTo(WORDS.length); state.t = WORDS.length; show(); } fig.redraw(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
