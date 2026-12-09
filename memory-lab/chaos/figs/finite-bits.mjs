// "Chaos on a computer": the doubling map x ← (2x) % 1 run on real JavaScript doubles. Each row is the state after
// one more pass, written in binary after the point; a blue cell is a 1 bit. Each pass shifts the row one place to the
// left and drops the bit that passes the point. The ochre band marks the 53 significant bits that the double stored at
// the start; it slides out to the left, and when it is gone the state is 0. Buttons choose the start; pointing at a
// row reads its value, and for a fraction also the value of the exact run on paper.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE, FAINT, PAPER, MONO} from '../../article.mjs';
import {floatDoublingRun, binaryDigits, bitSpan, exactDoubling} from '../engine-finite.mjs';

const COLS = 60;
export const STARTS = {
  '0.1': {x: .1, exact: [1, 10], name: '0.1'},
  '0.3': {x: .3, exact: [3, 10], name: '0.3'},
  '1/3': {x: 1 / 3, exact: [1, 3], name: '1/3'},
  'pi': {x: Math.PI - 3, exact: null, name: 'π − 3'},
  'random': {x: null, exact: null, name: 'Math.random()'}
};
const show = v => v === 0 ? '0' : String(v);

export function build(el, {start = '0.3'} = {}) {
  const state = {start, t: 0, row: null, lit: null};
  let run = null;
  const compute = () => {
    const s = STARTS[state.start], x0 = s.x ?? Math.random();
    const xs = floatDoublingRun(x0), span = bitSpan(x0);
    run = {x0, xs, span, bits: xs.map(x => binaryDigits(x, COLS)), exact: s.exact ? exactDoubling(s.exact[0], s.exact[1], xs.length) : null};
  };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const geometry = (w, h) => {
    const narrow = w < 640, l = narrow ? 24 : 54, r = w - (narrow ? 6 : 16), t = 34, b = h - 26, rows = 57;
    return {narrow, l, r, t, b, cw: (r - l) / COLS, rh: (b - t) / rows};
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 640 ? 1.25 : .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const g = geometry(w, h), {xs, bits, span} = run, last = xs.length - 1, now = Math.min(last, Math.floor(state.t));
    // column heads: the position of the bit after the binary point
    for (const c of [1, 10, 20, 30, 40, 50, 60]) label(ctx, String(c), g.l + (c - .5) * g.cw, g.t - 8, {align: 'center', size: 11});
    label(ctx, g.narrow ? 'bit →' : 'bit after the point →', g.r, g.t - 22, {align: 'right', size: 11});
    label(ctx, g.narrow ? 'n' : 'pass', g.l - 6, g.t - 8, {align: 'right', size: 11});
    for (let n = 0; n <= now; n++) {
      const y = g.t + n * g.rh;
      // the bits that the double stored at the start, shifted n places to the left
      if (span.first > 0) {
        const a = Math.max(1, span.first - n), z = Math.min(COLS, span.first + 52 - n);
        if (z >= a) { ctx.fillStyle = state.lit === 'bits' ? 'rgba(161,76,35,.32)' : 'rgba(161,76,35,.15)'; ctx.fillRect(g.l + (a - 1) * g.cw, y, (z - a + 1) * g.cw, g.rh); }
      }
      ctx.fillStyle = n === state.row ? K[1] : K[0];
      for (let c = 0; c < COLS; c++) if (bits[n][c]) ctx.fillRect(g.l + c * g.cw + .5, y + .5, Math.max(1, g.cw - 1), Math.max(1, g.rh - 1));
      if ((n % 10 === 0 && (n === last || Math.abs(n - last) > 2)) || n === last) label(ctx, String(n), g.l - 6, y + g.rh - 1, {align: 'right', size: 10.5, font: MONO, colour: n === last ? INK : MUTED});
    }
    // the bit that leaves at the next pass
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'bits' ? 2 : 1.2; ctx.strokeRect(g.l, g.t, g.cw, (now + 1) * g.rh);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(g.l, g.t, g.r - g.l, g.b - g.t);
    // the row of the current pass, or the row the reader points at
    const r = state.row ?? now; ctx.strokeStyle = INK; ctx.lineWidth = 1.4; ctx.strokeRect(g.l - 1, g.t + r * g.rh, g.r - g.l + 2, g.rh);
    if (now === last) label(ctx, `x = 0 after ${last} passes`, g.l + 4, g.b + 16, {colour: INK, size: 12.5, weight: 500});
  });

  const outs = readout(el, [['n', 'Pass'], ['x', 'Computer <i class="k1">x</i>'], ['e', 'On paper']]);
  const report = () => {
    const n = state.row ?? Math.min(run.xs.length - 1, Math.floor(state.t));
    outs.n.textContent = `${n} of ${run.xs.length - 1}`;
    outs.x.textContent = show(run.xs[n]);
    outs.e.textContent = run.exact ? exactText(run.exact[n], STARTS[state.start].exact[1]) : state.start === 'pi' ? 'never repeats' : '—';
  };
  const anim = animate(el, dt => { state.t += dt * 13; fig.redraw(); report(); return state.t < run.xs.length - 1; });
  const restart = () => { compute(); state.t = 0; state.row = null; fig.redraw(); report(); anim.start(); };
  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, Object.entries(STARTS).map(([k, s]) => [k, k === '0.3' ? `x₀ = ${s.name}` : s.name]), state.start, v => { state.start = v; restart(); }, 'Start');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);

  const canvas = fig.canvas;
  const pickRow = e => {
    const rect = canvas.getBoundingClientRect(), g = geometry(rect.width, rect.height), n = Math.floor((e.clientY - rect.top - g.t) / g.rh);
    const last = Math.min(run.xs.length - 1, Math.floor(state.t));
    state.row = n >= 0 && n <= last ? n : null; fig.redraw(); report();
  };
  canvas.addEventListener('pointermove', pickRow);
  canvas.addEventListener('pointerdown', pickRow);
  canvas.addEventListener('pointerleave', () => { state.row = null; fig.redraw(); report(); });
  report();
  el.addEventListener('onscreen', () => { if (!state.t) anim.start(); });
  return {
    set(o) { if (o.start) { state.start = o.start; picks.select(o.start); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); },
    get run() { return run; }
  };
}

// The exact value of a fraction with denominator 3 or 10, as a short decimal: 0.6, 0.2, 1/3, 2/3.
function exactText(v, q) { if (q === 3) return Math.abs(v - 1 / 3) < 1e-9 ? '1/3' : '2/3'; return String(Math.round(v * 10) / 10); }
