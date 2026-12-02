// Fractals with data, exhibit 5: a fractal interpolation function through data points that the reader moves.
import {$, $$, fmt, sub, PAPER, BLUE, OCHRE} from '../book.mjs';
import {plot, fitLine, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {stages, lastStage, polygonAt, formulaDimension, graphBoxCounts, FIT_BOXES, naturalSpline, PRESETS, RECORD_SEEDS,
  roughRecord, knotPoints, evenKnots, fitFactors, rmsError} from './engine-interpolate.mjs';

const GRID = 1024, SAMPLES = 256;
const signed = (v, digits = 2) => (Math.abs(v) < .5 * 10 ** -digits ? 0 : v).toFixed(digits).replace('-', '−');
const tint = (hex, alpha) => `rgba(${[1, 3, 5].map(k => parseInt(hex.slice(k, k + 2), 16)).join(', ')}, ${alpha})`;
const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));

export function build(el) {
  const canvas = $('#interpolate-canvas', el), ctx = canvas.getContext('2d'), label = canvas.getAttribute('aria-label');
  // interval: 0 for all intervals, or the number of the interval that the factor slider sets; pick: the data point that the keys move
  const state = {preset: 'five', points: [], d: [], stage: 0, interval: 0, spline: false, pick: 0, record: null, which: 0, n: 8, fitted: false};
  // all: the stages 0 … last; view: the heights at the bottom and the top of the picture; drag: the data point under the pointer
  let size = {w: 0, h: 0, ratio: 1}, all = [], view = [0, 1], spline = null, counts = [], drag = null;

  // ---------- the numbers behind the picture ----------
  function compute(refit) {
    const K = lastStage(state.d.length);
    state.stage = Math.min(state.stage, K);
    all = stages(state.points, state.d, K); spline = naturalSpline(state.points);
    if (refit) {
      // the picture holds the last stage, and the record and the spline if they are shown
      let lo = Infinity, hi = -Infinity; const take = v => { if (v < lo) lo = v; if (v > hi) hi = v; };
      all[K].y.forEach(take); if (state.record) state.record.y.forEach(take);
      if (state.spline) for (let k = 0; k <= 240; k++) take(spline(k / 240));
      if (hi - lo < 1e-9) { lo -= .5; hi += .5; }
      const pad = (hi - lo) * .07; view = [lo - pad, hi + pad];
    }
    counts = graphBoxCounts(all[state.stage], GRID);
  }
  const frame = () => {
    const left = 38, right = size.w - 12, top = 12, bottom = size.h - 27;
    return {left, right, top, bottom, X: x => left + x * (right - left), Y: y => bottom - (y - view[0]) / (view[1] - view[0]) * (bottom - top),
      height: py => view[0] + (bottom - py) / (bottom - top) * (view[1] - view[0])};
  };

  // ---------- the picture ----------
  // A path through the vertices from … to of a polygon. Where many vertices share one column of the screen, the path
  // visits the first, the lowest, the highest and the last of them. The picture is the same, and it is drawn fast.
  function trace(xs, ys, from, to, X, Y) {
    ctx.beginPath();
    if (to - from < 3 * size.w) for (let j = from; j <= to; j++) { if (j === from) ctx.moveTo(X(xs[j]), Y(ys[j])); else ctx.lineTo(X(xs[j]), Y(ys[j])); }
    else {
      let column = null, first = 0, low = 0, high = 0, last = 0, started = false;
      const flush = () => { if (started) ctx.lineTo(column, first); else ctx.moveTo(column, first); started = true; ctx.lineTo(column, low); ctx.lineTo(column, high); ctx.lineTo(column, last); };
      for (let j = from; j <= to; j++) {
        const c = Math.round(X(xs[j]) * 2) / 2, y = Y(ys[j]);
        if (c !== column) { if (column !== null) flush(); column = c; first = low = high = last = y; }
        else { if (y < low) low = y; if (y > high) high = y; last = y; }
      }
      flush();
    }
    ctx.stroke();
  }
  function paint() {
    const {w, h, ratio} = size; if (!w || !all.length) return;
    const N = state.d.length, stage = all[state.stage], {left, right, top, bottom, X, Y} = frame();
    ctx.setTransform(ratio, 0, 0, ratio, 0, 0);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h); ctx.lineJoin = 'round'; ctx.lineCap = 'butt';
    // the scale of heights
    const span = view[1] - view[0], power = 10 ** Math.floor(Math.log10(span / 4)), step = [1, 2, 5, 10].find(m => m * power >= span / 4) * power, digits = Math.max(0, -Math.floor(Math.log10(step) + 1e-9));
    ctx.font = '11px Geist, sans-serif'; ctx.textAlign = 'right'; ctx.textBaseline = 'middle'; ctx.lineWidth = 1;
    for (let v = Math.ceil(view[0] / step) * step; v <= view[1] + 1e-9; v += step) {
      const y = Math.round(Y(v)) + .5;
      ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(left, y); ctx.lineTo(right, y); ctx.stroke();
      ctx.fillStyle = MUTED; ctx.fillText(signed(v, digits), left - 7, y);
    }
    // the chosen interval, and the borders of all intervals
    if (state.interval) { ctx.fillStyle = tint(OCHRE, .09); ctx.fillRect(X(state.points[state.interval - 1][0]), top, X(state.points[state.interval][0]) - X(state.points[state.interval - 1][0]), bottom - top); }
    ctx.strokeStyle = LINE; ctx.beginPath();
    for (const [x] of state.points) { const at = Math.round(X(x)) + .5; ctx.moveTo(at, N > 8 ? bottom : top); ctx.lineTo(at, bottom + 5); }
    ctx.stroke();
    // the factors under the intervals, where there is room for them
    ctx.textAlign = 'center'; ctx.textBaseline = 'alphabetic';
    state.d.forEach((v, k) => {
      const a = X(state.points[k][0]), b = X(state.points[k + 1][0]), chosen = state.interval === k + 1;
      const label = b - a >= 66 ? `d${sub(k + 1)} = ${signed(v)}` : b - a >= 33 ? signed(v) : '';
      ctx.font = `${chosen ? '500 ' : ''}11px Geist, sans-serif`; ctx.fillStyle = chosen ? OCHRE : MUTED; ctx.fillText(label, (a + b) / 2, h - 8);
    });
    // the curves stay inside the frame while a data point is dragged
    ctx.save(); ctx.beginPath(); ctx.rect(left - 6, top - 8, right - left + 12, bottom - top + 16); ctx.clip();
    if (state.record) { ctx.strokeStyle = `rgba(${INK}, .66)`; ctx.lineWidth = 1.2; trace(state.record.x, state.record.y, 0, SAMPLES, X, Y); }
    if (state.spline) {
      ctx.strokeStyle = MUTED; ctx.lineWidth = 1.5; ctx.beginPath();
      for (let px = left; px <= right; px += 2) { const x = (px - left) / (right - left); if (px === left) ctx.moveTo(px, Y(spline(x))); else ctx.lineTo(px, Y(spline(x))); }
      ctx.lineTo(right, Y(spline(1))); ctx.stroke();
    }
    ctx.strokeStyle = BLUE; ctx.lineWidth = 1.7; trace(stage.x, stage.y, 0, stage.x.length - 1, X, Y);
    if (state.interval) { const n = (stage.x.length - 1) / N; ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.1; trace(stage.x, stage.y, (state.interval - 1) * n, state.interval * n, X, Y); }
    ctx.restore();
    // the data points; the one that the keys move is filled when the canvas has the focus of the keyboard
    const radius = N > 12 ? 2.7 : 4.3, marked = drag !== null ? drag : canvas.matches(':focus-visible') ? state.pick : -1;
    state.points.forEach(([x, y], k) => {
      ctx.beginPath(); ctx.arc(X(x), Y(y), radius + (k === marked ? 1.5 : 0), 0, 2 * Math.PI);
      ctx.fillStyle = k === marked ? BLUE : PAPER; ctx.fill(); ctx.strokeStyle = k === marked ? BLUE : `rgb(${INK})`; ctx.lineWidth = 1.5; ctx.stroke();
    });
  }

  // ---------- the plot: boxes in one column against the number of columns; the slope is the dimension minus 1 ----------
  function chart() {
    const pts = counts.map(({size: s, count}) => { const x = Math.log2(GRID / s); return {x, y: Math.log2(count) - x, used: s >= FIT_BOXES.from && s <= FIT_BOXES.to}; });
    const used = pts.filter(p => p.used), fit = fitLine(used), D = formulaDimension(state.points, state.d);
    const mx = used.reduce((s, p) => s + p.x, 0) / used.length, my = used.reduce((s, p) => s + p.y, 0) / used.length;
    plot($('#interpolate-plot', el), pts, {
      fit, guide: {slope: D - 1, intercept: my - (D - 1) * mx}, xrange: [-.6, 10.8], yrange: [-.6, 9],
      xlabel: 'columns of boxes', ylabel: 'boxes in one column, mean',
      xticks: [[0, '1'], [5, '32'], [10, '1,024']].map(([at, label]) => ({at, label})), yticks: [[0, '1'], [3, '8'], [6, '64'], [9, '512']].map(([at, label]) => ({at, label}))
    });
    return {D, measured: 1 + fit.slope};
  }

  // ---------- the numbers and the controls ----------
  function report({D, measured}) {
    const N = state.d.length, K = lastStage(N), drawn = all[state.stage], set = (id, text) => { $(id, el).textContent = text; };
    set('#interpolate-sum', state.d.reduce((s, v) => s + Math.abs(v), 0).toFixed(2));
    set('#interpolate-formula', D > 1 ? D.toFixed(3) : '1');
    set('#interpolate-measured', measured.toFixed(2));
    set('#interpolate-stored', `${3 * N + 2} / ${fmt(drawn.x.length)}`);
    const stage = $('#interpolate-stage', el), interval = $('#interpolate-interval', el), factor = $('#interpolate-d', el);
    stage.max = K; stage.value = state.stage; set('#interpolate-stage-value', `${state.stage} of ${K}`);
    interval.max = N; interval.value = state.interval; set('#interpolate-interval-value', state.interval ? `interval ${state.interval} of ${N}` : `all ${N} intervals`);
    const lo = Math.min(...state.d), hi = Math.max(...state.d), mean = state.d.reduce((s, v) => s + v, 0) / N;
    factor.value = state.interval ? state.d[state.interval - 1] : hi - lo < 1e-9 ? lo : Math.round(mean * 100) / 100;
    set('#interpolate-d-value', state.interval ? `d${sub(state.interval)} = ${signed(state.d[state.interval - 1])}` : hi - lo < 1e-9 ? signed(lo) : N <= 4 ? state.d.map(v => signed(v)).join(', ') : `${signed(lo)} to ${signed(hi)}`);
    pressed($$('[data-preset]', el), b => b.dataset.preset === state.preset); $('#interpolate-spline', el).setAttribute('aria-pressed', state.spline);
    $('#interpolate-record', el).hidden = !state.record; $('#interpolate-hint', el).hidden = !!state.record;
    canvas.style.cursor = state.record ? 'pointer' : '';
    // the description of the picture names the heights, so that a reader who moves a point with the keys hears the result
    canvas.setAttribute('aria-label', state.record ? `A rough record, and the fractal interpolation function through ${N + 1} of its samples. These data points do not move.`
      : `${label} Heights of the data points: ${state.points.map(p => p[1].toFixed(2)).join(', ')}.`);
    if (!state.record) return;
    $('#interpolate-n', el).value = Math.log2(state.n); set('#interpolate-n-value', `${state.n + 1} of ${SAMPLES + 1} samples`);
    set('#interpolate-how', state.fitted ? 'fitted' : 'set by hand');
    // every sample of the record is a vertex of the last stage, so the first error is then that of the limit function
    set('#interpolate-error', rmsError(state.record, x => polygonAt(drawn, x)).toFixed(4));
    set('#interpolate-error-polygon', rmsError(state.record, x => polygonAt(all[0], x)).toFixed(4));
    set('#interpolate-error-spline', rmsError(state.record, spline).toFixed(4));
  }
  const show = () => { paint(); report(chart()); };
  const update = (refit = true) => { compute(refit); show(); };

  // ---------- the data ----------
  function fit() {
    const knots = evenKnots(SAMPLES, state.n);
    state.points = knotPoints(state.record, knots); state.d = fitFactors(state.record, knots).d; state.fitted = true;
  }
  function choose(name) {
    state.preset = name; state.interval = 0; state.pick = 0;
    if (name === 'record') { state.record = roughRecord(8, .6, RECORD_SEEDS[state.which % RECORD_SEEDS.length]); fit(); }
    else { state.record = null; state.points = PRESETS[name].points.map(p => [...p]); state.d = [...PRESETS[name].d]; }
    state.stage = lastStage(state.d.length); update();
  }

  // ---------- the controls ----------
  $$('[data-preset]', el).forEach(b => b.addEventListener('click', () => choose(b.dataset.preset)));
  $('#interpolate-spline', el).addEventListener('click', () => { state.spline = !state.spline; update(); });
  $('#interpolate-stage', el).addEventListener('input', e => { const k = Number(e.target.value); if (k === state.stage) return; state.stage = k; update(false); });
  $('#interpolate-interval', el).addEventListener('input', e => { state.interval = Number(e.target.value); show(); });
  $('#interpolate-d', el).addEventListener('input', e => {
    const v = Number(e.target.value);
    if (state.interval) state.d[state.interval - 1] = v; else state.d.fill(v);
    state.fitted = false; update();
  });
  $('#interpolate-n', el).addEventListener('input', e => {
    const n = 2 ** Number(e.target.value); if (n === state.n) return;
    state.n = n; state.interval = 0; state.pick = 0; fit(); state.stage = lastStage(n); update();
  });
  $('#interpolate-fit', el).addEventListener('click', () => { fit(); update(); });
  $('#interpolate-new', el).addEventListener('click', () => { state.which++; choose('record'); });

  // ---------- the data points: the pointer drags one, the arrow keys choose and move one ----------
  const locate = e => { const r = canvas.getBoundingClientRect(); return [e.clientX - r.left - canvas.clientLeft, e.clientY - r.top - canvas.clientTop]; };
  const nearest = ([px, py]) => {
    const {X, Y} = frame(); let best = -1, reach = 18;
    state.points.forEach(([x, y], k) => { const dist = Math.hypot(X(x) - px, Y(y) - py); if (dist < reach) { reach = dist; best = k; } });
    return best;
  };
  canvas.addEventListener('pointerdown', e => {
    const at = locate(e), hit = state.record ? -1 : nearest(at), {X} = frame();
    if (hit >= 0) { state.pick = drag = hit; canvas.setPointerCapture(e.pointerId); paint(); return; }
    // not on a data point: choose the interval under the pointer, or all intervals if that one is chosen already
    const k = state.points.findIndex(([x], j) => j > 0 && at[0] <= X(x));
    if (k > 0 && at[0] >= X(state.points[0][0])) { state.interval = state.interval === k ? 0 : k; show(); }
  });
  canvas.addEventListener('pointermove', e => {
    const at = locate(e);
    if (drag === null) { if (!state.record) canvas.style.cursor = nearest(at) >= 0 ? 'ns-resize' : 'pointer'; return; }
    // the frame of the picture stays as it is during the drag, so the point stays under the pointer
    state.points[drag][1] = clamp(frame().height(at[1]), 0, 1); update(false);
  });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { if (drag === null) return; drag = null; update(); });
  // a touch that starts on a data point moves the point and does not scroll the page
  canvas.addEventListener('touchstart', e => { if (!state.record && e.touches.length === 1 && nearest(locate(e.touches[0])) >= 0) e.preventDefault(); }, {passive: false});
  canvas.addEventListener('keydown', e => {
    const move = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, .02], ArrowDown: [0, -.02]}[e.key]; if (!move) return;
    e.preventDefault();
    state.pick = clamp(state.pick + move[0], 0, state.points.length - 1);
    if (!move[1] || state.record) return paint();
    const point = state.points[state.pick]; point[1] = clamp(Math.round((point[1] + move[1]) * 100) / 100, 0, 1); update();
  });
  canvas.addEventListener('focus', paint); canvas.addEventListener('blur', paint);

  // ---------- the size of the canvas follows its width on the page: wide beside the text, taller on a phone ----------
  function resize() {
    const w = Math.round(canvas.clientWidth); if (!w || w === size.w) return;
    const ratio = Math.min(2, window.devicePixelRatio || 1), h = Math.round(Math.min(340, w * (w < 440 ? .62 : .42)));
    size = {w, h, ratio}; canvas.width = Math.round(w * ratio); canvas.height = Math.round(h * ratio); paint();
  }
  resize(); choose('five');
  new ResizeObserver(resize).observe(canvas);
  // the labels on the canvas use the font of the page: draw again when it has arrived
  document.fonts?.ready.then(paint);
}
