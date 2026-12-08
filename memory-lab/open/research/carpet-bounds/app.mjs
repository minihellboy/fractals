import {$, $$, trackReading, PAPER, BLUE, OCHRE, hues, rgb} from '../../../book.mjs';
import {exhibit, pressed, playable, MUTED, LINE} from '../../../exhibit.mjs';
import {PAPER_EXAMPLE, pressure, carpetData, spectrumPartition, bounds, countBound, tangentChain,
  chainEnvelope, chainRadius, quartic} from './engine.mjs';

const INK = '#20262a', GREY = '#8c949b';
const colour = j => rgb(hues[j % hues.length]);

function frame(canvas) {
  const c = canvas.getContext('2d');
  c.fillStyle = PAPER; c.fillRect(0, 0, canvas.width, canvas.height);
  c.font = '13px system-ui'; c.lineJoin = 'round';
  return c;
}
function curve(c, n, X, Y, f, style, width) {
  c.strokeStyle = style; c.lineWidth = width; c.beginPath();
  for (let i = 0; i <= n; i++) { const x = X(i), y = Y(f(i)); i ? c.lineTo(x, y) : c.moveTo(x, y); }
  c.stroke();
}

// ---------------------------------------------------------------- 1. the five-map carpet of the paper
const DATA = carpetData(PAPER_EXAMPLE), PARTS = spectrumPartition(PAPER_EXAMPLE);
const COL = [GREY, BLUE, OCHRE];   // columns 1, 2, 3 of the paper
let view = 'pressures';

function drawPaper() {
  const canvas = $('#paper-canvas'), c = frame(canvas), W = canvas.width;
  const L = 62, R = W - 20, top = 20, bottom = 268, band = 286;
  const {tMin, tMax} = DATA;
  let t0, t1, f, ylo, yhi, yticks, fmtY;
  if (view === 'pressures') {
    t0 = 0; t1 = 0.2; ylo = -0.8; yhi = 0.3; yticks = [-0.8, -0.4, 0, 0.3];
    f = (j, t) => pressure(PAPER_EXAMPLE[j], t); fmtY = v => v.toFixed(1).replace('-', '−');
  } else {
    t0 = tMin; t1 = tMax; ylo = -0.0012; yhi = 0.0006; yticks = [-0.001, -0.0005, 0, 0.0005];
    f = (j, t) => j === 0 ? NaN : pressure(PAPER_EXAMPLE[j], t) - pressure(PAPER_EXAMPLE[1], t); fmtY = v => v === 0 ? '0' : v.toFixed(4).replace('-', '−');
  }
  const X = t => L + (t - t0) / (t1 - t0) * (R - L), Y = v => bottom - (v - ylo) / (yhi - ylo) * (bottom - top);
  c.strokeStyle = LINE; c.lineWidth = 1; c.fillStyle = MUTED; c.textAlign = 'right';
  for (const v of yticks) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.fillText(fmtY(v), L - 6, Y(v) + 4); }
  // the interval [t_min, t_max]
  if (view === 'pressures') { c.fillStyle = 'rgba(49,94,180,.07)'; c.fillRect(X(tMin), top, X(tMax) - X(tMin), bottom - top); }
  c.setLineDash([4, 4]); c.strokeStyle = MUTED;
  for (const t of [tMin, tMax]) { c.beginPath(); c.moveTo(X(t), top); c.lineTo(X(t), bottom); c.stroke(); }
  c.setLineDash([]);
  c.save(); c.beginPath(); c.rect(L, top, R - L, bottom - top); c.clip();
  const n = 600, T = i => t0 + (t1 - t0) * i / n;
  for (let j = 0; j < 3; j++) if (!(view === 'difference' && j === 0)) curve(c, n, i => X(T(i)), Y, i => f(j, T(i)), COL[j], 2);
  // the lowest pressure on [t_min, t_max]
  const env = t => Math.min(...[0, 1, 2].map(j => f(j, t)).filter(Number.isFinite));
  curve(c, n, i => X(tMin + (tMax - tMin) * i / n), Y, i => env(tMin + (tMax - tMin) * i / n), INK, 4);
  c.restore();
  // crossings
  c.fillStyle = INK;
  for (const p of PARTS.slice(1)) { c.beginPath(); c.arc(X(p.from), Y(env(p.from)), 4.5, 0, 2 * Math.PI); c.fill(); }
  // labels
  c.font = '13px system-ui'; c.textAlign = 'left';
  if (view === 'pressures') {
    c.fillStyle = MUTED; c.fillText('column 1 (never lowest)', X(0.01), Y(pressure(PAPER_EXAMPLE[0], 0.01)) - 26);
    c.fillStyle = BLUE; c.fillText('column 2', X(0.012), Y(pressure(PAPER_EXAMPLE[1], 0.012)) + 20);
    c.fillStyle = OCHRE; c.fillText('column 3', X(0.012), Y(pressure(PAPER_EXAMPLE[2], 0.012)) - 12);
  } else {
    c.fillStyle = INK; c.fillText('column 2 (the line 0)', L + 8, Y(0) - 8);
    c.fillText('column 3 minus column 2', X(tMin + 0.55 * (tMax - tMin)), Y(f(2, tMin + 0.55 * (tMax - tMin))) + 22);
  }
  c.fillStyle = MUTED; c.textAlign = 'center';
  c.fillText('t_min', X(tMin), bottom + 14 > band ? band - 4 : bottom + 14);
  c.fillText('t_max', X(tMax), bottom + 14);
  // band of parts
  for (const p of PARTS) { c.fillStyle = COL[p.col]; c.fillRect(X(p.from), band + 6, X(p.to) - X(p.from) - 2, 18); }
  c.fillStyle = 'rgba(0,0,0,0)';
  c.textAlign = 'right'; c.fillStyle = MUTED; c.fillText('lowest', L - 6, band + 20);
  c.textAlign = 'center';
  const ticks = view === 'pressures' ? [0, 0.05, 0.1, 0.15, 0.2] : [0.15, 0.155, 0.16, 0.165];
  for (const t of ticks) c.fillText(`${+t.toFixed(3)}`, X(t), canvas.height - 26);
  c.fillText('t', (L + R) / 2, canvas.height - 8);
  const th = PARTS.flatMap(p => [p.thetaMin, p.thetaMax]).map(v => v.toFixed(4)).join(', ');
  $('#paper-reading').innerHTML = `<b>Three parts:</b> column 2 up to <i>t</i> = ${PARTS[0].to.toFixed(4)}, column 3 up to ${PARTS[1].to.toFixed(4)}, column 2 up to <i>t</i><sub>max</sub> = ${DATA.tMax.toFixed(4)}. Six transitions, at θ = ${th}.`;
}
exhibit('#fig-paper', () => {
  const buttons = $$('[data-view]');
  buttons.forEach(b => b.addEventListener('click', () => { view = b.dataset.view; pressed(buttons, x => x === b); drawPaper(); }));
  drawPaper();
});

// ---------------------------------------------------------------- 2. lower and upper bounds
const NMAX = 20, ALL = Array.from({length: NMAX - 2}, (_, i) => ({n: i + 3, ...bounds(i + 3)}));
function drawBounds() {
  const n = +$('#bounds-n').value, b = bounds(n), split = countBound(n).split;
  $('#bounds-n-value').textContent = String(n);
  const canvas = $('#bounds-canvas'), c = frame(canvas), W = canvas.width, H = canvas.height;
  const L = 52, R = W - 110, top = 18, bottom = H - 44, ymax = 320;
  const X = v => L + (v - 3) / (NMAX - 3) * (R - L), Y = v => bottom - v / ymax * (bottom - top);
  c.strokeStyle = LINE; c.lineWidth = 1; c.fillStyle = MUTED; c.textAlign = 'right';
  for (const v of [0, 100, 200, 300]) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.fillText(String(v), L - 8, Y(v) + 4); }
  c.textAlign = 'center';
  for (let v = 3; v <= NMAX; v++) if (v % 2 === 1) c.fillText(String(v), X(v), bottom + 18);
  c.fillText('number of maps N', (L + R) / 2, H - 6);
  // the selected N
  c.strokeStyle = MUTED; c.setLineDash([4, 4]); c.beginPath(); c.moveTo(X(n), top); c.lineTo(X(n), bottom); c.stroke(); c.setLineDash([]);
  for (const [key, col] of [['upper', OCHRE], ['lower', BLUE]]) {
    c.strokeStyle = col; c.lineWidth = 2; c.beginPath();
    ALL.forEach((r, i) => i ? c.lineTo(X(r.n), Y(r[key])) : c.moveTo(X(r.n), Y(r[key]))); c.stroke();
    for (const r of ALL) { c.fillStyle = col; c.beginPath(); c.arc(X(r.n), Y(r[key]), r.n === n ? 6 : 3.5, 0, 2 * Math.PI); c.fill(); }
    const last = ALL.at(-1);
    c.fillStyle = INK; c.textAlign = 'left'; c.fillText(key === 'upper' ? 'upper bound' : 'lower bound', X(last.n) + 10, Y(last[key]) + 4);
  }
  const known = b.lower === b.upper;
  $('#bounds-reading').innerHTML = known
    ? `<b><i>f</i>(${n}) = ${b.upper}.</b> The two bounds agree.`
    : `<b>${b.lower} ≤ <i>f</i>(${n}) ≤ ${b.upper}.</b> The count is largest for active columns of ${split.join(' + ')} maps. The lower bound is ${n % 2 ? '3<i>N</i> − 9' : '3<i>N</i> − 8'}${n <= 9 ? ', also reached by an explicit carpet with an exact certificate' : ''}.`;
  $$('#bounds-table td').forEach(td => td.classList.toggle('current', +td.dataset.n === n));
}
exhibit('#fig-bounds', () => {
  const rows = ALL.filter(r => r.n <= 10);
  $('#bounds-table').insertAdjacentHTML('beforeend',
    `<tr><th scope="row">N</th>${rows.map(r => `<td data-n="${r.n}">${r.n}</td>`).join('')}</tr>` +
    `<tr><th scope="row">lower</th>${rows.map(r => `<td data-n="${r.n}">${r.lower}</td>`).join('')}</tr>` +
    `<tr><th scope="row">upper</th>${rows.map(r => `<td data-n="${r.n}">${r.upper}</td>`).join('')}</tr>`);
  $('#bounds-n').addEventListener('input', drawBounds);
  drawBounds();
});

// ---------------------------------------------------------------- 3. two-map columns: base, 1, base, 2, …
function drawDents() {
  const k = +$('#dents-k').value, {s, base, lines, word} = tangentChain(k);
  $('#dents-k-value').textContent = String(k);
  const canvas = $('#dents-canvas'), c = frame(canvas), W = canvas.width;
  const L = 20, R = W - 20, top = 20, bottom = 236, band = 252;
  const scale = Math.max(...lines.map(l => l.eta), 1e-9) * 2.4;
  const X = t => L + t / s * (R - L), Y = d => 170 - d / scale * 150;
  c.strokeStyle = LINE; c.lineWidth = 1; c.beginPath(); c.moveTo(L, bottom); c.lineTo(R, bottom); c.stroke();
  c.save(); c.beginPath(); c.rect(L, top, R - L, bottom - top); c.clip();
  const n = 1000, T = i => s * i / n;
  curve(c, n, i => X(T(i)), Y, () => 0, GREY, 2);
  lines.forEach((l, j) => curve(c, n, i => X(T(i)), Y, i => l.value(T(i)) - base(T(i)), colour(j), 2));
  curve(c, n, i => X(T(i)), Y, i => Math.min(0, ...lines.map(l => l.value(T(i)) - base(T(i)))), INK, 3.5);
  c.restore();
  c.fillStyle = MUTED; c.textAlign = 'left'; c.fillText('pressure minus base (magnified)', L, top + 10);
  for (let i = 0; i < n; i++) {
    const t = s * (i + .5) / n, v = [base(t), ...lines.map(l => l.value(t))], j = v.indexOf(Math.min(...v));
    c.fillStyle = j ? colour(j - 1) : GREY; c.fillRect(X(T(i)), band, (R - L) / n + .6, 18);
  }
  c.fillStyle = MUTED; c.textAlign = 'left'; c.fillText('t = 0', L, band + 38); c.textAlign = 'right'; c.fillText('zero of the base', R, band + 38);
  c.textAlign = 'left'; c.fillStyle = INK;
  const names = word.map(j => j ? String(j) : 'base');
  c.fillText(k <= 5 ? names.join(', ') : `base, 1, base, 2, …, ${k - 1}, base`, L, band + 62);
  $('#dents-reading').innerHTML = `<b>${k} active column${k > 1 ? 's' : ''}, ${2 * k - 1} part${k > 1 ? 's' : ''}.</b> After the heights are pulled apart: ${4 * k - 2} transitions, with ${2 * k + 1} maps (one map is never active).`;
}
exhibit('#fig-dents', () => { $('#dents-k').addEventListener('input', drawDents); drawDents(); });

// ---------------------------------------------------------------- 4. the chain of Lemma K
const sup = e => String(e).replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const symlog = v => Math.sign(v) * Math.log10(1 + Math.abs(v));
function drawChain() {
  const k = +$('#chain-k').value, r = chainRadius(k), {cols, word, breaks} = chainEnvelope(k, r);
  $('#chain-k-value').textContent = String(k);
  const canvas = $('#chain-canvas'), c = frame(canvas), W = canvas.width;
  const L = 50, R = W - 16, top = 16, bottom = 250, band = 262, parts = word.length, cell = (R - L) / parts;
  // stretched axis: the breaks sit at equal steps; each end part gets one step too
  const span = Math.max(20, (breaks.at(-1) - breaks[0]) / 4);
  const knots = [breaks[0] - span, ...breaks, breaks.at(-1) + span];
  const sAt = x => { const u = Math.min(parts - 1e-9, Math.max(0, (x - L) / cell)), i = Math.floor(u); return knots[i] + (u - i) * (knots[i + 1] - knots[i]); };
  const n = 1400, xs = Array.from({length: n + 1}, (_, i) => L + (R - L) * i / n), ss = xs.map(sAt);
  const vals = ss.map(s => [0, ...cols.map(cl => quartic(cl, s))]);
  const ymax = Math.max(...vals.flat().map(v => Math.abs(symlog(v)))) * 1.02;
  const Y = v => (top + bottom) / 2 - symlog(v) / ymax * (bottom - top) / 2;
  c.strokeStyle = LINE; c.lineWidth = 1;
  for (let i = 1; i < parts; i++) { c.beginPath(); c.moveTo(L + i * cell, top); c.lineTo(L + i * cell, bottom); c.stroke(); }
  c.fillStyle = MUTED; c.textAlign = 'right';
  for (const e of [-12, -8, -4, 0, 4, 8, 12]) {
    const v = Math.sign(e) * (10 ** Math.abs(e) - 1);
    if (Math.abs(symlog(v)) > ymax) continue;
    c.fillText(e === 0 ? '0' : `${e < 0 ? '−' : ''}10${sup(Math.abs(e))}`, L - 6, Y(v) + 4);
  }
  c.save(); c.beginPath(); c.rect(L, top, R - L, bottom - top); c.clip();
  for (let j = 0; j <= k; j++) {
    c.strokeStyle = j ? colour(j - 1) : GREY; c.lineWidth = j ? 1.8 : 2.2; c.beginPath();
    vals.forEach((v, i) => i ? c.lineTo(xs[i], Y(v[j])) : c.moveTo(xs[i], Y(v[j]))); c.stroke();
  }
  c.strokeStyle = INK; c.lineWidth = 3.5; c.beginPath();
  vals.forEach((v, i) => i ? c.lineTo(xs[i], Y(Math.min(...v))) : c.moveTo(xs[i], Y(Math.min(...v)))); c.stroke();
  c.restore();
  // band of parts
  c.font = '12px system-ui'; c.textAlign = 'center';
  word.forEach((j, i) => {
    c.fillStyle = j ? colour(j - 1) : GREY; c.fillRect(L + i * cell + 1, band, cell - 2, 18);
    if (cell > 24) { c.fillStyle = PAPER; c.fillText(j ? `P${j}` : '0', L + (i + .5) * cell, band + 13); }
  });
  c.fillStyle = MUTED; c.font = '11px system-ui';
  breaks.forEach((b, i) => c.fillText(String(Math.round(b)).replace('-', '−'), L + (i + 1) * cell, band + 34 + (i % 2) * 13));
  c.font = '13px system-ui'; c.fillText('s (true values at the changes)', (L + R) / 2, canvas.height - 4);
  const names = word.map(j => j ? `<i>P</i><sub>${j}</sub>` : '0').join(', ');
  $('#chain-reading').innerHTML = `<b>${parts} parts = 3<i>k</i> + 2</b> (with <i>r</i> = ${r}): ${names}. A carpet with ${2 * k + 4} maps and at least ${2 * parts} = 3<i>N</i> − 8 transitions.`;
}
exhibit('#fig-chain', () => { $('#chain-k').addEventListener('input', drawChain); drawChain(); });

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
