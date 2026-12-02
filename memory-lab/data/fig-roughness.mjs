// Fractals with data, exhibit 3: a record with a chosen Hurst exponent, and three estimates of that exponent.
import {$, $$, fmt, PAPER, BLUE, OCHRE, RED} from '../book.mjs';
import {plot, fitLine, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {makeRecord, runningSum, trendAt, windowLengths, estimates, localTrend, anisLloyd, summary} from './engine-roughness.mjs';

export function build(el) {
  const canvas = $('#roughness-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, Hpx = canvas.height;
  // at: the place of the window length in the list of lengths; order: degree of the polynomial fitted in each window
  const state = {n: 4096, H: .7, seed: 1, trend: 'none', shuffle: false, order: 1, at: 10};
  const BATCH = 100, keys = ['dfa1', 'dfa2', 'rs'];
  // pool: the estimates of the records measured so far with the present settings; run: counts the measuring jobs, so that an old one stops
  let record, sum, lengths, result, pool = [], run = 0;

  // ---------- the picture: the record above, its running sum with the fitted pieces below ----------
  function paint() {
    const N = state.n, n = lengths[state.at], left = 10, right = W - 10, x = i => left + i / (N - 1) * (right - left);
    const panels = {record: [44, 250], sum: [322, Hpx - 14]};
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, Hpx);
    ctx.font = '500 24px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.textBaseline = 'alphabetic';
    ctx.fillText(state.shuffle ? 'The record, shuffled' : 'The record', left, 28); ctx.fillText('Its running sum', left, 306);
    ctx.lineJoin = 'round';
    // the record: the scale leaves room for 3.5 standard deviations at least
    let peak = 3.5; for (const v of record) peak = Math.max(peak, Math.abs(v));
    const [r0, r1] = panels.record, ry = v => (r0 + r1) / 2 - v / peak * (r1 - r0) / 2;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(left, ry(0)); ctx.lineTo(right, ry(0)); ctx.stroke();
    ctx.strokeStyle = `rgba(${INK}, .78)`; ctx.lineWidth = N > 1000 ? 1.1 : 1.8; ctx.beginPath();
    for (let i = 0; i < N; i++) { if (i) ctx.lineTo(x(i), ry(record[i])); else ctx.moveTo(x(i), ry(record[i])); }
    ctx.stroke();
    if (state.trend !== 'none' && !state.shuffle) {
      ctx.strokeStyle = RED; ctx.lineWidth = 3.5; ctx.beginPath();
      for (let i = 0; i < N; i += 4) { if (i) ctx.lineTo(x(i), ry(trendAt(state.trend, i, N))); else ctx.moveTo(x(i), ry(trendAt(state.trend, i, N))); }
      ctx.stroke();
    }
    // the running sum, the borders of the windows where there is room for them, and the fitted pieces
    let lo = 0, hi = 0; for (const v of sum) { lo = Math.min(lo, v); hi = Math.max(hi, v); }
    const [s0, s1] = panels.sum, pad = (hi - lo || 1) * .05, sy = v => s1 - (v - lo + pad) / (hi - lo + 2 * pad) * (s1 - s0);
    const windows = Math.floor(N / n), step = x(n) - x(0);
    if (step >= 7) {
      ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath();
      for (let w = 0; w <= windows; w++) { const at = Math.round(x(Math.min(w * n, N - 1))) + .5; ctx.moveTo(at, s0); ctx.lineTo(at, s1); }
      ctx.stroke();
    }
    ctx.strokeStyle = `rgb(${INK})`; ctx.lineWidth = 2.2; ctx.beginPath();
    for (let i = 0; i < N; i++) { if (i) ctx.lineTo(x(i), sy(sum[i])); else ctx.moveTo(x(i), sy(sum[i])); }
    ctx.stroke();
    const fit = localTrend(sum, n, state.order);
    ctx.strokeStyle = BLUE; ctx.lineWidth = 3.2; ctx.beginPath();
    for (let w = 0; w < windows; w++) for (let t = 0; t < n; t++) { const i = w * n + t; if (t) ctx.lineTo(x(i), sy(fit[i])); else ctx.moveTo(x(i), sy(fit[i])); }
    ctx.stroke();
  }

  // ---------- the plot: F(n) for the chosen fit and R/S, each with its fitted line ----------
  function chart() {
    const lx = n => Math.log10(n), curve = state.order === 1 ? result.curve1 : result.curve2, xrange = [.8, 3.1], yrange = [-.75, 2.75];
    const dfa = curve.map(p => ({x: lx(p.n), y: Math.log10(p.F)})), rs = result.curveRS.map(p => ({x: lx(p.n), y: Math.log10(p.RS), colour: OCHRE}));
    const ends = (pts, {slope, intercept}) => [pts[0].x, pts.at(-1).x].map(v => [v, slope * v + intercept]), here = lx(lengths[state.at]);
    plot($('#roughness-plot', el), [...dfa, ...rs], {
      xrange, yrange, xlabel: 'window length n', ylabel: 'F(n) blue, R/S ochre',
      xticks: [10, 100, 1000].map(v => ({at: lx(v), label: fmt(v)})), yticks: [1, 10, 100].map(v => ({at: lx(v), label: fmt(v)})),
      curves: [
        // the mark of the window length of the picture; it stops below the label of the vertical axis
        {points: [[here, yrange[0]], [here, yrange[1] - .42]], colour: MUTED, width: 1},
        {points: lengths.map(n => [lx(n), Math.log10(anisLloyd(n))]), colour: OCHRE, dash: true, width: 1.2},
        {points: ends(rs, fitLine(rs)), colour: OCHRE, width: 1.5},
        {points: ends(dfa, fitLine(dfa)), colour: BLUE, width: 1.5}
      ]
    });
  }

  // ---------- the numbers ----------
  function report() {
    const n = lengths[state.at], curve = state.order === 1 ? result.curve1 : result.curve2;
    $('#roughness-h-value', el).textContent = state.H.toFixed(2); $('#roughness-chosen', el).textContent = state.H.toFixed(2);
    $('#roughness-window-value', el).textContent = `${fmt(n)} values`;
    $('#roughness-windows', el).textContent = fmt(Math.floor(state.n / n));
    $('#roughness-f', el).textContent = curve[state.at].F.toFixed(2);
    $('#roughness-dim', el).textContent = (2 - state.H).toFixed(2);
    for (const key of keys) $(`#roughness-${key}`, el).textContent = result[key].toFixed(2);
    $$('#roughness-table tbody tr', el).forEach(row => row.classList.toggle('active', row.dataset.row === `dfa${state.order}`));
    pressed($$('[data-length]', el), b => Number(b.dataset.length) === state.n); pressed($$('[data-trend]', el), b => b.dataset.trend === state.trend);
    pressed($$('[data-shuffle]', el), b => (b.dataset.shuffle === 'yes') === state.shuffle); pressed($$('[data-order]', el), b => Number(b.dataset.order) === state.order);
  }
  // the columns for many records: the mean and the standard deviation of the estimates in the pool
  function tally() {
    const s = pool.length ? summary(pool) : null, button = $('#roughness-many', el);
    $('#roughness-count', el).textContent = `Mean of ${fmt(pool.length || BATCH)} records`;
    for (const key of keys) { $(`#roughness-${key}-mean`, el).textContent = s ? s[key].mean.toFixed(2) : '—'; $(`#roughness-${key}-sd`, el).textContent = s ? s[key].sd.toFixed(3) : '—'; }
    button.disabled = false; button.textContent = pool.length ? `Measure ${BATCH} more` : `Measure ${BATCH} records`;
    el.dataset.measured = pool.length;
  }
  const show = () => { paint(); chart(); report(); };
  // a change of the record: the estimates of other records with the old settings no longer apply
  function renew() {
    lengths = windowLengths(state.n); state.at = Math.min(state.at, lengths.length - 1);
    const slider = $('#roughness-window', el); slider.max = lengths.length - 1; slider.value = state.at;
    record = makeRecord(state); sum = runningSum(record); result = estimates(record, lengths);
    run++; pool = []; tally(); show();
  }
  // Measures 100 more records with the present settings, a few in each frame, so that the page stays responsive.
  // The seeds do not depend on the record shown: the first 100 records are always the same for the same settings.
  function measure() {
    const job = ++run, button = $('#roughness-many', el), first = pool.length, settings = {n: state.n, H: state.H, trend: state.trend, shuffle: state.shuffle};
    button.disabled = true;
    const work = () => {
      if (job !== run) return;
      const until = performance.now() + 12;
      while (pool.length < first + BATCH && performance.now() < until) pool.push(estimates(makeRecord({...settings, seed: 1000 + pool.length}), lengths));
      if (pool.length < first + BATCH) { button.textContent = `Measuring ${pool.length - first}%`; requestAnimationFrame(work); } else tally();
    };
    requestAnimationFrame(work);
  }

  $('#roughness-h', el).addEventListener('input', e => { state.H = Number(e.target.value); renew(); });
  $('#roughness-window', el).addEventListener('input', e => { state.at = Number(e.target.value); show(); });
  $$('[data-order]', el).forEach(b => b.addEventListener('click', () => { state.order = Number(b.dataset.order); show(); }));
  $$('[data-length]', el).forEach(b => b.addEventListener('click', () => {
    // keep the window at one sixteenth of the record, so that the picture shows 16 windows before and after
    state.n = Number(b.dataset.length); state.at = windowLengths(state.n).indexOf(state.n / 16); renew();
  }));
  $$('[data-trend]', el).forEach(b => b.addEventListener('click', () => { state.trend = b.dataset.trend; renew(); }));
  $$('[data-shuffle]', el).forEach(b => b.addEventListener('click', () => { state.shuffle = b.dataset.shuffle === 'yes'; renew(); }));
  $('#roughness-new', el).addEventListener('click', () => { state.seed++; renew(); });
  $('#roughness-many', el).addEventListener('click', measure);
  renew();
  // the labels on the canvas use the font of the page: draw again when it has arrived
  document.fonts?.ready.then(paint);
}
