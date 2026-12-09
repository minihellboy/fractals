// A program that reads a list of numbers and counts their first digits. Left: the program, with the number it
// reads now. Right: the share of each first digit so far (blue bars) and Benford's law (green marks).
// Two lists: random numbers spread over six decades (a seeded generator), and the powers of 2, computed exactly.
import {canvasIn, animate, choice, readout, label, K} from '../../article.mjs';
import {makeData, leadingDigit, powerOf2, firstDigitsOfPowersOf2} from '../engine-benford.mjs';
import {drawBars, pct} from './benford-wheel.mjs';

const N = 2000;
const esc = s => s.replace(/</g, '&lt;');
// how many numbers are read after t seconds: ten slowly, then faster and faster
const readAfter = t => t < 2.6 ? Math.floor(t * 4) : Math.min(N, 10 + Math.floor(((t - 2.6) / 5) ** 2 * (N - 10)));

const lists = {};
function listOf(kind) {
  if (lists[kind]) return lists[kind];
  if (kind === 'powers') return lists[kind] = {digits: firstDigitsOfPowersOf2(N), show: n => powerOf2(n)};
  const {logs} = makeData('lognormal', 1938), xs = Array.from(logs.slice(0, N), l => 10 ** l);
  return lists[kind] = {digits: Uint8Array.from(xs, leadingDigit), show: n => xs[n]};
}

export function build(el, {data = 'random'} = {}) {
  const state = {kind: data, t: 0, read: 0, lit: null};
  el.innerHTML = `<div class="bf-tally">
      <pre class="bf-code" aria-label="The program"></pre>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>
    <figcaption>Left: the program and the number it reads now. Right: the share of each first digit <i class="k4">d</i> so far (blue) and Benford's law (green marks).</figcaption>`;
  const code = el.querySelector('.bf-code');
  const counts = () => { const c = new Array(9).fill(0), {digits} = listOf(state.kind); for (let i = 0; i < state.read; i++) c[digits[i] - 1]++; return c; };

  const writeCode = () => {
    const n = Math.max(0, state.read - 1), {digits, show} = listOf(state.kind), d = digits[n], D = `<span class="k4">${d}</span>`;
    if (state.kind === 'powers') {
      const s = show(n), cut = s.length > 22 ? `${s.slice(0, 20)}… (${s.length} digits)` : s;
      code.innerHTML = `count = [0] * 10
x = 1               <span class="bf-note"># exact integer</span>
for n in range(${N}):
    d = int(str(x)[0])  <span class="bf-note"># first digit</span>
    count[d] += 1
    x = 2 * x

<span class="bf-note">n = ${n}:
  x = <span class="k1">${esc(cut)}</span>
  d = ${D}</span>`;
    } else {
      const x = show(n), s = x.toExponential(6);
      code.innerHTML = `count = [0] * 10
for x in data:      <span class="bf-note"># ${N} numbers</span>
    s = f"{x:e}"    <span class="bf-note"># 1.234e+05</span>
    d = int(s[0])   <span class="bf-note"># first digit</span>
    count[d] += 1

<span class="bf-note">number ${n + 1}:
  x = <span class="k1">${x < 1 ? x.toPrecision(4) : x.toFixed(1)}</span>
  s = "<span class="k4">${s[0]}</span>${s.slice(1).replace('e+', 'e+0').replace('e-', 'e-0')}"
  d = ${D}</span>`;
    }
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const c = counts(), n = state.read;
    label(ctx, 'share of each first digit', 40, 16, {size: 12});
    drawBars(ctx, {l: 40, r: w - 8, t: 30, b: h - 26}, n ? c.map(v => v / n) : new Array(9).fill(0), {lit: state.lit});
  });

  const outs = readout(el, [['n', 'Numbers read'], ['one', 'First digit 1'], ['nine', 'First digit 9']]);
  const report = () => {
    const c = counts(), n = state.read;
    outs.n.textContent = n.toLocaleString('en-US');
    outs.one.textContent = n ? pct(c[0] / n) : '–'; outs.nine.textContent = n ? pct(c[8] / n) : '–';
    writeCode(); fig.redraw();
  };

  const run = animate(el, dt => {
    state.t += dt; const k = Math.max(1, readAfter(state.t));
    if (k !== state.read) { state.read = k; report(); }
    return k < N;
  });
  const restart = () => { state.t = 0; state.read = 1; report(); run.start(); };
  const picks = choice(el.querySelector('.fig-controls'), [['random', 'Random, six decades'], ['powers', 'Powers of 2']], state.kind, v => { state.kind = v; restart(); }, 'List of numbers');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); el.querySelector('.fig-controls').append(again);
  state.read = 1; report();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) { if (o.data) { state.kind = o.data; picks.select(o.data); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
