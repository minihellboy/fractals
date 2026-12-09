// Box counting of the zero set. Top: the run of 2^16 steps cut into boxes of b steps; the boxes that hold a
// recorded zero are filled (ochre), the zeros are purple ticks. Bottom: the count N(δ) against the box size
// δ = b/L on log–log axes (blue dots), the least-squares line over the boxes of 8 … 4,096 steps (dashed) and a
// line of slope −1/2 through the same centre (green). A third reading gives the slope of the mean count of 200 walks,
// computed a few walks per frame.
import {canvasIn, animate, slider, readout, label, K, INK, LINE, FAINT} from '../../article.mjs';
import {walk, zeros, boxCurve, boxSlope, boxCount, FIT} from '../engine-zeros.mjs';
import {L, SEED, thousands, drawTicks} from './zeros.mjs';

const LOG2L = Math.log2(L), RUNS = 200;
const sup = e => String(e).split('').map(c => c === '-' ? '⁻' : '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join('');
let mean = null;                         // the mean count over 200 walks, shared by every copy of the figure

// The mean box counts of the walks with the seeds 1 … RUNS, a few walks per call.
function* meanCurve() {
  const acc = new Float64Array(LOG2L + 1);
  for (let seed = 1; seed <= RUNS; seed++) {
    boxCurve(zeros(walk(L, seed)), L).forEach((r, i) => { acc[i] += r.count; });
    yield seed;
  }
  return [...acc].map((c, i) => ({b: 2 ** i, delta: 2 ** i / L, count: c / RUNS}));
}

export function build(el, {seed = SEED, k = 9} = {}) {
  const state = {seed, k, lit: null, z: null, rows: null, slope: NaN};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');
  const compute = () => { state.z = zeros(walk(L, state.seed)); state.rows = boxCurve(state.z, L); state.slope = boxSlope(state.rows); };
  compute();

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 640 ? 1 : .66, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const l = 48, r = w - 12, b = 2 ** state.k, lit = state.lit;
    // the strip of boxes
    const sy0 = 22, sy1 = 58, X = t => l + t / L * (r - l);
    label(ctx, `boxes of ${thousands(b)} steps`, l, 14, {colour: K[1], size: 12});
    ctx.fillStyle = FAINT; ctx.fillRect(l, sy0, r - l, sy1 - sy0);
    ctx.fillStyle = K[1]; ctx.globalAlpha = lit === 'delta' ? .55 : .35;
    let last = -1;
    for (const t of state.z) { const j = Math.floor((t - 1) / b); if (j === last) continue; last = j; const x0 = X(j * b), x1 = X((j + 1) * b); ctx.fillRect(x0, sy0, Math.max(1, x1 - x0), sy1 - sy0); }
    ctx.globalAlpha = 1;
    if ((r - l) * b / L >= 4) { ctx.strokeStyle = K[1]; ctx.lineWidth = .7; ctx.beginPath(); for (let j = 0; j <= L / b; j++) { ctx.moveTo(X(j * b), sy0); ctx.lineTo(X(j * b), sy1); } ctx.stroke(); }
    drawTicks(ctx, state.z, 0, L, l, r, sy1 + 3, sy1 + 13, {lit: lit === 'zero'});
    // log–log axes: δ from 2^−16 to 1, N from 1 to 1,000
    const box = {l, r, t: sy1 + 34, b: h - 34};
    const PX = d => box.l + (Math.log2(d) + LOG2L + .5) / (LOG2L + 1) * (box.r - box.l), PY = n => box.b - (Math.log10(Math.max(1, n)) + .22) / 3.32 * (box.b - box.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const n of [1, 10, 100, 1000]) { label(ctx, thousands(n), box.l - 6, PY(n) + 4, {align: 'right', size: 11}); ctx.beginPath(); ctx.moveTo(box.l, PY(n)); ctx.lineTo(box.l + 4, PY(n)); ctx.stroke(); }
    for (let e = -16; e <= 0; e += 4) label(ctx, e ? `2${sup(e)}` : '1', PX(2 ** e), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'box size δ = b / L  (log scale)', box.r, h - 4, {align: 'right', size: 11});
    label(ctx, 'boxes with a zero, N(δ)', box.r - 8, box.t + 15, {align: 'right', colour: K[0], size: 12});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // the fitted line and the line of slope −1/2 through its centre
    const use = state.rows.filter(q => q.b >= FIT[0] && q.b <= FIT[1] && q.count > 0);
    if (use.length > 1 && Number.isFinite(state.slope)) {
      const cx = use.reduce((s, q) => s + Math.log(q.delta), 0) / use.length, cy = use.reduce((s, q) => s + Math.log(q.count), 0) / use.length;
      const line = (s, d) => Math.exp(cy + s * (Math.log(d) - cx));
      ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'D' ? 3 : 1.8; ctx.beginPath(); ctx.moveTo(PX(2 ** -LOG2L), PY(line(-.5, 2 ** -LOG2L))); ctx.lineTo(PX(1), PY(line(-.5, 1))); ctx.stroke();
      ctx.strokeStyle = INK; ctx.lineWidth = 1.4; ctx.setLineDash([6, 4]); ctx.beginPath();
      const d0 = FIT[0] / L, d1 = FIT[1] / L; ctx.moveTo(PX(d0), PY(line(state.slope, d0))); ctx.lineTo(PX(d1), PY(line(state.slope, d1))); ctx.stroke(); ctx.setLineDash([]);
    }
    for (const q of state.rows) {
      if (q.count <= 0) continue;
      const inFit = q.b >= FIT[0] && q.b <= FIT[1], x = PX(q.delta), y = PY(q.count);
      ctx.beginPath(); ctx.arc(x, y, lit === 'N' ? 4.6 : 3.6, 0, 7);
      if (inFit) { ctx.fillStyle = K[0]; ctx.fill(); } else { ctx.strokeStyle = K[0]; ctx.lineWidth = 1.3; ctx.stroke(); }
      if (q.b === b) { ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(x, y, 8, 0, 7); ctx.stroke(); }
    }
    ctx.restore();
  });

  const outs = readout(el, [['n', '<i class="k1">N</i>(<i class="k2">δ</i>)'], ['s', 'Fitted slope, this walk'], ['m', 'Slope of the mean of 200 walks']]);
  const report = () => {
    outs.n.textContent = String(boxCount(state.z, 2 ** state.k));
    outs.s.textContent = Number.isFinite(state.slope) ? state.slope.toFixed(3).replace('-', '−') : '–';
    outs.m.textContent = mean ? boxSlope(mean).toFixed(3).replace('-', '−') : '…';
    el.dataset.seed = state.seed;
    if (mean) el.dataset.mean = 'done';
  };
  const redraw = () => { report(); fig.redraw(); };

  let it = null;
  const run = animate(el, dt => {
    if (mean) { report(); return false; }
    it ||= meanCurve();
    const until = performance.now() + (dt > 1 ? 1e9 : 6);
    let step;
    do step = it.next(); while (!step.done && performance.now() < until);
    if (step.done) { mean = step.value; report(); return false; }
    outs.m.textContent = `… ${step.value} / ${RUNS}`;
    return true;
  });
  el.addEventListener('onscreen', () => run.start());

  const kSlider = slider(controls, {label: 'Box size <i class="k2">b</i>', min: 0, max: LOG2L, step: 1, value: state.k,
    format: v => `${thousands(2 ** v)} steps · <i class="k2">δ</i> = ${v === LOG2L ? '1' : `2${sup(v - LOG2L)}`}`, oninput: v => { state.k = v; redraw(); }});
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New walk'});
  again.addEventListener('click', () => { state.seed += 1; compute(); redraw(); });
  controls.append(again);
  report();

  return {
    set(o) {
      if (o.k !== undefined) { state.k = o.k; kSlider.setValue(o.k); }
      if (o.seed !== undefined && o.seed !== state.seed) { state.seed = o.seed; compute(); }
      redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
