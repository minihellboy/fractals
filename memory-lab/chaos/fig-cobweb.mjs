// Figure of the exhibit "cobweb": the graph of the logistic map, the diagonal, the cobweb of one orbit,
// and beside it the values of the orbit against the step n.
import {$, $$, fmt, sub, BLUE, OCHRE, PAPER, reducedMotion} from '../book.mjs';
import {plot, pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {MAX_PERIOD, orbit, fixedPoints, longRun} from './engine-cobweb.mjs';

const N_MAX = 100, L = 58, T = 18, SIDE = 564;
const tint = (c, a) => `rgba(${c.join(',')},${a})`;
const four = v => (v === 0 ? '0' : v === 1 ? '1' : v.toFixed(4));

export function build(el) {
  const canvas = $('#cobweb-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const sliders = {r: $('#cobweb-r', el), x0: $('#cobweb-x0', el), n: $('#cobweb-n', el)};
  const state = {r: Number(sliders.r.value), x0: Number(sliders.x0.value), n: Number(sliders.n.value)};
  let xs = null, long = null, shown = state.n, frame = 0, last = 0, reported = -1;
  const px = x => L + x * SIDE, py = y => T + SIDE - y * SIDE;

  function compute() { xs = orbit(state.r, state.x0, N_MAX); long = longRun(state.r, state.x0); }

  // The steps up to `shown`. A fractional part draws the next step in part: first up or down, then across.
  function paint() {
    const full = Math.floor(shown), frac = shown - full;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.strokeRect(px(0), py(1), SIDE, SIDE);
    ctx.font = '19px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.textAlign = 'center';
    for (const v of [0, .5, 1]) {
      ctx.fillText(String(v), px(v), py(0) + 40);
      ctx.beginPath(); ctx.moveTo(px(v), py(0)); ctx.lineTo(px(v), py(0) + 5); ctx.moveTo(px(0), py(v)); ctx.lineTo(px(0) - 5, py(v)); ctx.stroke();
    }
    ctx.textAlign = 'right'; for (const v of [.5, 1]) ctx.fillText(String(v), px(0) - 10, py(v) + 6);
    ctx.textAlign = 'center'; ctx.fillText('xₙ →', px(.75), py(0) + 40); ctx.textAlign = 'left'; ctx.fillText('↑ xₙ₊₁', px(0) + 10, py(1) + 26);
    // the diagonal and the graph of f
    ctx.strokeStyle = tint(INK, .4); ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(px(0), py(0)); ctx.lineTo(px(1), py(1)); ctx.stroke();
    ctx.strokeStyle = BLUE; ctx.lineWidth = 2.6; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let i = 0; i <= 240; i++) { const x = i / 240, y = state.r * x * (1 - x); if (i) ctx.lineTo(px(x), py(y)); else ctx.moveTo(px(x), py(y)); }
    ctx.stroke();
    // the cobweb: step k goes from the diagonal (or the axis) to the graph, then to the diagonal
    const corner = k => (k === 0 ? [xs[0], 0] : [xs[k], xs[k]]);
    const step = (k, a, b) => { const [x, y] = corner(k - 1); ctx.moveTo(px(x), py(y)); ctx.lineTo(px(x), py(y + (xs[k] - y) * a)); if (b > 0) ctx.lineTo(px(x + (xs[k] - x) * b), py(xs[k])); };
    const current = frac > 0 ? full + 1 : full;
    ctx.lineWidth = 1.3;
    for (let k = 1; k < current; k++) { ctx.strokeStyle = tint(INK, Math.max(.22, .8 - .025 * (current - 1 - k))); ctx.beginPath(); step(k, 1, 1); ctx.stroke(); }
    let dot = null;
    if (current >= 1) {
      const a = frac > 0 ? Math.min(1, 2 * frac) : 1, b = frac > 0 ? Math.max(0, 2 * frac - 1) : 1;
      ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.4; ctx.beginPath(); step(current, a, b); ctx.stroke();
      const [x, y] = corner(current - 1); dot = b > 0 ? [x + (xs[current] - x) * b, xs[current]] : [x, y + (xs[current] - y) * a];
    }
    // the fixed points, the current point and the start
    for (const p of fixedPoints(state.r)) { ctx.beginPath(); ctx.arc(px(p), py(p), 6.5, 0, 2 * Math.PI); ctx.fillStyle = PAPER; ctx.fill(); ctx.strokeStyle = MUTED; ctx.lineWidth = 1.6; ctx.stroke(); }
    if (dot) { ctx.beginPath(); ctx.arc(px(dot[0]), py(dot[1]), 6, 0, 2 * Math.PI); ctx.fillStyle = OCHRE; ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke(); }
    const cx = px(state.x0), base = py(0);
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.moveTo(cx, base + 3); ctx.lineTo(cx - 8, base + 16); ctx.lineTo(cx + 8, base + 16); ctx.closePath(); ctx.fill();
  }

  // The outputs, the readings and the plot for the steps drawn so far.
  function report() {
    const k = Math.floor(shown); reported = k;
    $('#cobweb-r-value', el).textContent = `r = ${state.r.toFixed(3)}`;
    $('#cobweb-x0-value', el).textContent = `x₀ = ${state.x0.toFixed(3)}`;
    $('#cobweb-n-value', el).textContent = `n = ${state.n}`;
    const first = Math.max(0, k - 2), idx = Array.from({length: k - first + 1}, (_, i) => first + i);
    $('#cobweb-last-label', el).textContent = idx.map(i => `x${sub(i)}`).join(', ');
    $('#cobweb-last', el).textContent = idx.map(i => four(xs[i])).join(', ');
    $('#cobweb-fixed', el).textContent = fixedPoints(state.r).map(four).join(' and ');
    const values = long.kind === 'none' ? '—' : long.period <= 4 ? long.cycle.map(four).join(', ') : `${long.period} values from ${four(long.cycle[0])} to ${four(Math.max(...long.cycle))}`;
    $('#cobweb-long', el).textContent = long.kind === 'settles' ? `settles at ${four(long.cycle[0])}` : long.kind === 'cycle' ? `cycle of period ${long.period}` : `no period up to ${MAX_PERIOD}`;
    $('#cobweb-values', el).textContent = values;
    $('#cobweb-from', el).textContent = long.kind === 'none' ? '—' : `step ${fmt(long.from)}`;
    const points = Array.from({length: k + 1}, (_, i) => ({x: i, y: xs[i], small: true, colour: 'var(--blue)'}));
    points.push({x: k, y: xs[k], colour: 'var(--ochre)'});
    const curves = [];
    if (long.kind !== 'none' && long.period <= 8) for (const v of long.cycle) curves.push({points: [[0, v], [N_MAX, v]], colour: 'var(--muted)', dash: true, width: .7});
    if (k > 0) curves.push({points: points.slice(0, k + 1).map(p => [p.x, p.y]), colour: 'var(--blue)', width: .8});
    plot($('#cobweb-plot', el), points, {curves, xrange: [0, N_MAX], yrange: [0, 1], xlabel: 'step n', ylabel: 'xₙ',
      xticks: [0, 25, 50, 75, 100].map(at => ({at, label: String(at)})), yticks: [0, .5, 1].map(at => ({at, label: String(at)}))});
    pressed($$('[data-r]', el), b => Math.abs(Number(b.dataset.r) - state.r) < 5e-4);
    el.dataset.shown = String(k);
  }

  const draw = () => { paint(); if (Math.floor(shown) !== reported) report(); };
  const redraw = () => { cancelAnimationFrame(frame); frame = 0; shown = state.n; paint(); report(); };

  // More steps are drawn one after another while the figure is on the screen. Fewer steps, or a figure off
  // the screen, or a reader who asked for reduced motion: the end state at once.
  function advance() {
    if (reducedMotion || !visible.has(el) || state.n <= shown) return redraw();
    if (frame) return;
    last = performance.now();
    const tick = now => {
      const dt = Math.min(.1, (now - last) / 1000); last = now;
      shown = Math.min(state.n, shown + Math.max(5, 4 * (state.n - shown)) * dt);
      draw();
      frame = shown < state.n && visible.has(el) ? requestAnimationFrame(tick) : 0;
      if (!frame && shown < state.n) redraw();
    };
    frame = requestAnimationFrame(tick);
  }

  const setX0 = v => { state.x0 = Math.round(Math.max(0, Math.min(1, v)) * 1000) / 1000; sliders.x0.value = String(state.x0); compute(); redraw(); };
  const setN = v => { state.n = Math.max(0, Math.min(N_MAX, v)); sliders.n.value = String(state.n); advance(); if (state.n === Math.floor(shown)) report(); };

  sliders.r.addEventListener('input', () => { state.r = Number(sliders.r.value); compute(); redraw(); });
  sliders.x0.addEventListener('input', () => setX0(Number(sliders.x0.value)));
  sliders.n.addEventListener('input', () => { const n = Math.round(Number(sliders.n.value)); if (n !== state.n) setN(n); });
  $$('[data-r]', el).forEach(b => b.addEventListener('click', () => { state.r = Number(b.dataset.r); sliders.r.value = b.dataset.r; compute(); redraw(); }));
  for (const [id, d] of [['#cobweb-back', -1], ['#cobweb-next', 1]]) $(id, el).addEventListener('click', () => { sliders.n.dispatchEvent(new Event('playstop')); setN(state.n + d); });

  // Dragging across the picture sets x0 at the position of the pointer.
  const fromPointer = e => { const rect = canvas.getBoundingClientRect(); setX0(((e.clientX - rect.left) / rect.width * W - L) / SIDE); };
  let dragging = false;
  canvas.addEventListener('pointerdown', e => { dragging = true; canvas.setPointerCapture(e.pointerId); fromPointer(e); });
  canvas.addEventListener('pointermove', e => { if (dragging) fromPointer(e); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { dragging = false; });

  compute(); redraw();
}
