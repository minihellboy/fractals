// Figure of the exhibit "attractor": one record, its delay plot, and the correlation sums for m = 1 … 6.
import {$, $$, fmt, OCHRE, PAPER, hues, reducedMotion} from '../book.mjs';
import {plot, pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {M_MAX, FIT, record, pairCounter, fitSlope, eckmannRuelleBound} from './engine-attractor.mjs';

// What each record is, the value that is known for it, and how much of the record the strip at the top shows.
const INFO = {
  henon: {what: 'The record is the <i>x</i>-coordinate of the Hénon map (<i>x</i>, <i>y</i>) → (1 − 1.4<i>x</i>² + <i>y</i>, 0.3<i>x</i>).', known: () => ['Sprott and Rowlands (2001)', '1.220 ± 0.036'], shown: () => 60, at: () => 20, unit: 'step'},
  lorenz: {what: 'The record is the <i>x</i>-coordinate of the <a href="/work/#lorenz">Lorenz system</a>, read every 0.05 units of time.', known: () => ['Sprott and Rowlands (2001)', '2.049 ± 0.096'], shown: () => 160, at: () => 40, unit: 'value'},
  noise: {what: 'The record is white noise: independent random numbers between 0 and 1.', known: m => ['Exact for white noise, as r → 0', String(m)], shown: () => 60, at: () => 20, unit: 'value'},
  walk: {what: 'The record is a random walk: each value is the value before it plus a random step.', known: () => ['Osborne and Provenzale (1989)', '2 (all pairs)'], shown: (tau, length) => length, at: tau => 10 * tau, unit: 'value'}
};
const X0 = 32, SIDE = 546, STRIP_TOP = 40, STRIP_BOTTOM = 138, PLOT_BOTTOM = 724, MARGIN = .03;
const XRANGE = [-3.1, 0], YRANGE = [-6.6, 0];
const tint = (c, a) => `rgba(${c.join(',')},${a})`, minus = n => String(n).replace('-', '−');

export function build(el) {
  const canvas = $('#attractor-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  // k numbers the record: "New record" takes another stretch of the orbit or another random sample
  const state = {kind: 'henon', m: 2, n: 4000, correct: true, k: 0};
  let rec = null, counter = null, sums = null, job = 0, frame = 0;

  function paint() {
    const y = counter.y, n = counter.n, tau = rec.tau, m = state.m, info = INFO[state.kind], shown = Math.min(y.length, info.shown(tau, y.length)), ref = info.at(tau);
    ctx.globalAlpha = 1; ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    // the record itself, with the m values that make the marked point
    ctx.font = '19px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.textAlign = 'left'; ctx.fillText(shown < y.length ? `The first ${fmt(shown)} values of the record` : `All ${fmt(shown)} values of the record`, X0, 24);
    const sx = t => X0 + t / (shown - 1) * SIDE, sy = v => STRIP_BOTTOM - v * (STRIP_BOTTOM - STRIP_TOP);
    ctx.strokeStyle = tint(INK, .62); ctx.lineWidth = 1.5; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let t = 0; t < shown; t++) { if (t) ctx.lineTo(sx(t), sy(y[t])); else ctx.moveTo(sx(t), sy(y[t])); }
    ctx.stroke();
    for (let k = 0; k < m; k++) { const t = ref + k * tau; ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(sx(t), sy(y[t]), 4.5, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke(); }
    // the delay plot: each point is (x(t), x(t + τ))
    const scale = (1 - 2 * MARGIN) * SIDE, px = u => X0 + MARGIN * SIDE + u * scale, py = v => PLOT_BOTTOM - MARGIN * SIDE - v * scale, top = PLOT_BOTTOM - SIDE;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(X0, top); ctx.lineTo(X0, PLOT_BOTTOM); ctx.lineTo(X0 + SIDE, PLOT_BOTTOM); ctx.stroke();
    // the points that are closer than the largest r of the fit to the marked point, in all m coordinates
    const near = new Uint8Array(n), r = FIT.to;
    for (let i = 0; i < n; i++) { let d = 0; for (let k = 0; k < m && d < r; k++) d = Math.max(d, Math.abs(y[i + k * tau] - y[ref + k * tau])); near[i] = d < r ? 1 : 0; }
    const size = n > 5000 ? 2 : 2.6;
    ctx.fillStyle = tint(hues[0], .5); for (let i = 0; i < n; i++) if (!near[i]) ctx.fillRect(px(y[i]) - size / 2, py(y[i + tau]) - size / 2, size, size);
    ctx.save(); ctx.beginPath(); ctx.rect(X0, top, SIDE, SIDE); ctx.clip();
    const cx = px(y[ref]), cy = py(y[ref + tau]);
    ctx.fillStyle = OCHRE; ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5;
    for (const radius of [FIT.to, FIT.from]) {
      const half = radius * scale, x = cx - half, yTop = m === 1 ? top - 2 : cy - half, height = m === 1 ? SIDE + 4 : 2 * half;
      // with one coordinate the close points fill a band, with two or more a square
      if (radius === FIT.to) { ctx.globalAlpha = .09; ctx.fillRect(x, yTop, 2 * half, height); }
      ctx.globalAlpha = .8; ctx.strokeRect(x, yTop, 2 * half, height);
    }
    ctx.restore(); ctx.globalAlpha = 1;
    ctx.fillStyle = OCHRE; for (let i = 0; i < n; i++) if (near[i]) ctx.fillRect(px(y[i]) - 1.7, py(y[i + tau]) - 1.7, 3.4, 3.4);
    ctx.beginPath(); ctx.arc(cx, cy, 4, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke();
    ctx.fillStyle = MUTED; ctx.textAlign = 'right'; ctx.fillText('one value →', X0 + SIDE, PLOT_BOTTOM + 20);
    ctx.textAlign = 'left'; ctx.fillText(tau === 1 ? '↑ the next value' : `↑ the value ${fmt(tau)} places later`, X0, top - 9);
  }

  const progress = done => { $('#attractor-pairs', el).textContent = done ? fmt(counter.pairs) : `counting, ${Math.round(100 * counter.pairs / counter.total)}%`; };

  function report(done) {
    const m = state.m, info = INFO[state.kind], inside = p => p.x >= XRANGE[0] && p.y >= YRANGE[0];
    const fits = sums ? sums.closer.map(c => fitSlope(c, sums.pairs)) : [], fit = fits[m - 1], slope = fit ? fit.slope : NaN;
    if (fit) {
      const curves = [FIT.from, FIT.to].map(r => ({points: [[Math.log10(r), YRANGE[0]], [Math.log10(r), YRANGE[1]]], colour: MUTED, dash: true, width: .7}));
      fits.forEach((f, k) => { if (k !== m - 1) curves.push({points: f.points.filter(inside).map(p => [p.x, p.y]), colour: MUTED, width: .7}); });
      plot($('#attractor-plot', el), fit.points.filter(inside).map(p => ({x: p.x, y: p.y, small: true, colour: OCHRE})), {
        fit: Number.isFinite(slope) ? {slope, intercept: fit.intercept} : null, curves, xrange: XRANGE, yrange: YRANGE, xlabel: 'log₁₀ r', ylabel: 'log₁₀ C(r)',
        xticks: [-3, -2, -1, 0].map(at => ({at, label: minus(at)})), yticks: [-6, -4, -2, 0].map(at => ({at, label: minus(at)}))
      });
    }
    const [knownLabel, known] = info.known(m);
    $('#attractor-m-value', el).textContent = `m = ${m}`;
    $('#attractor-n-value', el).textContent = `${fmt(state.n)} points`;
    $('#attractor-slope-label', el).textContent = `Slope of the fitted line for m = ${m}`;
    $('#attractor-slope', el).textContent = !fit ? '…' : Number.isFinite(slope) ? slope.toFixed(2) : '—';
    $('#attractor-known-label', el).textContent = knownLabel; $('#attractor-known', el).textContent = known;
    progress(done);
    $('#attractor-bound', el).textContent = eckmannRuelleBound(state.n, FIT.to).toFixed(1);
    $$('#attractor-slopes [data-m]', el).forEach(cell => {
      const k = Number(cell.dataset.m), f = fits[k - 1];
      cell.textContent = !f ? '…' : Number.isFinite(f.slope) ? f.slope.toFixed(2) : '—'; cell.classList.toggle('active', k === m);
    });
    $$('#attractor-slopes [data-col]', el).forEach(cell => cell.classList.toggle('active', Number(cell.dataset.col) === m));
    $('#attractor-what', el).innerHTML = `${info.what} The delay τ is ${rec.tau === 1 ? `1 ${info.unit}` : `${fmt(rec.tau)} ${info.unit}s`}.`;
    $('#attractor-close-note', el).textContent = state.correct ? `Pairs of points that are ${fmt(rec.window)} ${info.unit}s or less apart in time are left out.` : 'Every pair of points is counted.';
    pressed($$('[data-record]', el), b => b.dataset.record === state.kind); pressed($$('[data-close]', el), b => (b.dataset.close === 'out') === state.correct);
    el.dataset.state = done ? 'done' : 'counting';
  }

  // Count the pairs again. 4,000 points are 8 million pairs, so the work is cut into slices, one for each animation frame.
  function recount() {
    const id = ++job; cancelAnimationFrame(frame);
    rec = record(state.kind, state.n, state.k); counter = pairCounter(rec.series, {tau: rec.tau, window: state.correct ? rec.window : 0}); sums = null;
    paint(); report(false);
    let shown = performance.now(), previews = 0;
    const slice = () => {
      if (id !== job) return;
      const finished = counter.advance(11) >= 1, now = performance.now();
      // An unfinished count is a fair sample of the pairs. Its curves are shown while the count goes on.
      // Where the reader has asked for reduced motion, they are shown once and then only at the end.
      if (finished || (visible.has(el) && now - shown > 120 && !(reducedMotion && previews))) { sums = counter.sums(); shown = now; previews++; report(finished); } else progress(false);
      if (!finished) frame = requestAnimationFrame(slice);
    };
    frame = requestAnimationFrame(slice);
  }

  $$('[data-record]', el).forEach(b => b.addEventListener('click', () => { if (state.kind === b.dataset.record) return; state.kind = b.dataset.record; recount(); }));
  $$('[data-close]', el).forEach(b => b.addEventListener('click', () => { const correct = b.dataset.close === 'out'; if (state.correct === correct) return; state.correct = correct; recount(); }));
  $('#attractor-new', el).addEventListener('click', () => { state.k++; recount(); });
  $('#attractor-n', el).addEventListener('input', e => { const n = Number(e.target.value); if (n === state.n) return; state.n = n; recount(); });
  // the count holds every m, so the slider for m needs no new count
  $('#attractor-m', el).addEventListener('input', e => { const m = Math.max(1, Math.min(M_MAX, Math.round(Number(e.target.value)))); if (m === state.m) return; state.m = m; paint(); report(el.dataset.state === 'done'); });
  recount();
}
