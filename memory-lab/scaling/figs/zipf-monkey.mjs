// "A program with no meaning": a seeded random typist (Miller's monkey) types N words with M equally likely letters
// and a space after each letter with probability q. The same counting program ranks its words. Blue: the counts.
// Thin dark steps: the expected count N·p(n) of each word of n letters. Green: the curve N·C(r + B)^(−a), of slope
// close to −a. Purple: the last rank R(n) of each word length, where the curve touches the steps.
// With {mini: true} the figure is a small plot without the program and without controls.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED} from '../../article.mjs';
import {Q_MIN, Q_MAX, wordsFor, exponent, envelope, modelSteps, createTypist, rankSteps, stepValue, fitSlope, wordOf, lastRank} from '../engine-zipf.mjs';
import {logAxes, int, minus, TABLE_RANKS, tableHTML} from './zipf-plot.mjs';

const BUDGET = 10, SECONDS = 3;                      // milliseconds of typing per frame; seconds to type the text
const qText = q => Math.abs(q - 1 / 3) < 1e-3 ? '1/3' : q.toFixed(2);

export function build(el, {M = 5, q = .2, n = 5, seed = 1, mini = false} = {}) {
  const caption = el.querySelector('figcaption');
  const state = {M, q, n, N: wordsFor(n), seed, lit: null, t: 0};
  let typist = null, steps = [], done = false;
  el.insertAdjacentHTML('afterbegin', mini ? `<div class="fig-canvas"></div>` : `<div class="zipf-split">
      <div class="zipf-left">
        <p class="zipf-typed" aria-label="The start of the random text"></p>
        <div class="zipf-rows"></div>
      </div>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>`);
  const typed = el.querySelector('.zipf-typed'), rows = el.querySelector('.zipf-rows');

  const fig = canvasIn(el.querySelector('.fig-canvas'), mini ? .82 : el.clientWidth < 700 ? .8 : .56, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {M, q, N} = state, e = envelope(M, q), lit = state.lit;
    const box = {l: mini ? 40 : 50, r: w - 12, t: 10, b: h - 38};
    const x1 = Math.max(3, Math.log10(N) + .3), y1 = Math.ceil(Math.log10(N * q / M) + .3);
    const {X, Y} = logAxes(ctx, box, {x0: 0, x1, y0: -.25, y1, litX: lit === 'r'});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    const rMax = 10 ** x1;
    // the expected counts of the model, one step per word length
    ctx.strokeStyle = INK; ctx.lineWidth = 1.1;
    for (const s of modelSteps(M, q, rMax)) { ctx.beginPath(); ctx.moveTo(X(s.from), Y(N * s.p)); ctx.lineTo(X(Math.min(s.to, rMax)), Y(N * s.p)); if (s.to < rMax) ctx.lineTo(X(s.to), Y(N * s.p * (1 - q) / M)); ctx.stroke(); }
    // the curve N·C(r + B)^(−a)
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'a' ? 3.2 : 1.8; ctx.beginPath();
    for (let i = 0; i <= 160; i++) { const r = 10 ** (x1 * i / 160); i ? ctx.lineTo(X(r), Y(N * e.at(r))) : ctx.moveTo(X(r), Y(N * e.at(r))); }
    ctx.stroke();
    // the counts of the typed text
    ctx.strokeStyle = K[0]; ctx.fillStyle = K[0]; ctx.lineCap = 'round'; ctx.lineWidth = lit === 'f' ? 4.5 : mini ? 2.6 : 3;
    for (const s of steps) {
      if (s.from === s.to) { ctx.beginPath(); ctx.arc(X(s.from), Y(s.count), ctx.lineWidth / 2 + .4, 0, 7); ctx.fill(); continue; }
      ctx.beginPath(); ctx.moveTo(X(s.from), Y(s.count)); ctx.lineTo(X(s.to), Y(s.count)); ctx.stroke();
    }
    // the last rank of each word length
    ctx.fillStyle = K[3];
    for (let k = 1; lastRank(M, k) < rMax; k++) { ctx.beginPath(); ctx.arc(X(lastRank(M, k)), Y(N * e.at(lastRank(M, k))), lit === 'R' ? 5.5 : 3.6, 0, 7); ctx.fill(); }
    ctx.restore();
    const lx = box.r - 10, ly = box.t + 18;
    if (mini || w < 560) { label(ctx, `slope ≈ −a = ${minus((-e.a).toFixed(3))}`, lx, ly, {align: 'right', colour: K[2]}); return; }
    label(ctx, `the typed text, ${int(typist ? typist.words : 0)} of ${int(N)} words`, lx, ly, {align: 'right', colour: K[0]});
    label(ctx, 'expected counts N · p(n), one step per length n', lx, ly + 17, {align: 'right', colour: INK});
    label(ctx, `curve of slope ≈ −a = ${minus((-e.a).toFixed(3))}`, lx, ly + 34, {align: 'right', colour: K[2]});
  });

  let outs = null, qs = null, ns = null, picks = null;
  if (!mini) {
    const controls = el.querySelector('.fig-controls');
    qs = slider(controls, {label: 'Space, <i class="k2">q</i>', min: Q_MIN, max: Q_MAX, step: .001, value: state.q, format: qText, play: 10, oninput: v => { state.q = v; restart(); }});
    ns = slider(controls, {label: 'Words, <i>N</i>', min: 3, max: 6, step: .25, value: state.n, format: v => int(wordsFor(v)), oninput: v => { state.n = v; state.N = wordsFor(v); restart(); }});
    picks = choice(controls, [[2, '<i>M</i> = 2'], [3, '3'], [5, '5'], [10, '10'], [26, '26']], state.M, v => { state.M = Number(v); restart(); }, 'Number of letters M');
    const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New text'});
    again.addEventListener('click', () => { state.seed++; el.dataset.seed = state.seed; restart(); }); controls.append(again);
    outs = readout(el, [['a', 'Exponent <i class="k3">a</i> = 1 − ln(1 − <i class="k2">q</i>)/ln <i class="k2">M</i>'], ['s', 'Fitted slope'], ['d', 'Different words']]);
  }

  const report = () => {
    steps = rankSteps(typist.counts);
    if (!mini) {
      typed.textContent = typist.sample.slice(0, 170) + ' …';
      outs.a.textContent = exponent(state.M, state.q).toFixed(4);
      outs.d.textContent = int(typist.counts.size);
      const fit = done ? fitSlope(steps, typist.words) : null;
      outs.s.textContent = done ? (fit ? minus(fit.slope.toFixed(3)) : 'too few repeats') : '…';
      {
        // the words at the chosen ranks (words with equal counts are in an arbitrary order)
        const least = stepValue(steps, 1000)?.count ?? 1;
        const top = [...typist.counts].filter(x => x[1] >= least).sort((x, y) => y[1] - x[1]);
        rows.innerHTML = tableHTML(TABLE_RANKS.map(r => top[r - 1] ? {r, word: wordOf(state.M, top[r - 1][0]), count: top[r - 1][1]} : {r}));
      }
    }
    el.dataset.done = String(done);
    fig.redraw();
  };

  let last = 0;
  const run = animate(el, dt => {
    const jump = dt > 100, goal = jump ? state.N : Math.min(state.N, Math.ceil((state.t += dt) / SECONDS * state.N));
    const start = performance.now();
    while (typist.words < goal && (jump || performance.now() - start < BUDGET)) typist.type(Math.min(goal - typist.words, 2000));
    done = typist.words >= state.N;
    const now = performance.now();
    if (done || now - last > 120) { last = now; report(); }
    return !done;
  });
  function restart() {
    typist = createTypist(state.M, state.q, state.seed); state.t = 0; done = false;
    typist.type(Math.min(state.N, 1000)); done = typist.words >= state.N; report(); if (!done) run.start();
  }
  typist = createTypist(state.M, state.q, state.seed); typist.type(Math.min(state.N, 200)); report();
  el.dataset.seed = state.seed;
  el.addEventListener('onscreen', () => { if (!done && !run.running) run.start(); });

  if (caption) el.append(caption);
  return {
    set(o) {
      if (o.M !== undefined) { state.M = o.M; picks?.select(o.M); }
      if (o.q !== undefined) { state.q = o.q; qs?.setValue(o.q); }
      if (o.n !== undefined) { state.n = o.n; state.N = wordsFor(o.n); ns?.setValue(o.n); }
      restart();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
