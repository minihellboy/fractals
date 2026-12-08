import {$, $$, trackReading, PAPER, BLUE, OCHRE, RED} from '../../../book.mjs';
import {exhibit, pressed, playable, MUTED, LINE} from '../../../exhibit.mjs';
import {CERTIFIED, touching, difference, unfold, crossings, bounds} from '../deeper/engine.mjs';
import {columnPressure, twoColumns, lowestParts, scaledSum, signChanges, signChangeZeros, SIGN_EXAMPLES,
  gapsPoint, SIX_MAP_PIECES, totalArea} from './engine.mjs';

const INK = '#20262a', VIOLET = '#70548b';
const BLUE_SOFT = 'rgba(49,94,180,.16)', OCHRE_SOFT = 'rgba(161,76,35,.18)';
const sub = n => String(n).replace(/[0-9]/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
const fix = (v, k = 2) => v.toFixed(k).replace('-', '−');
function start(canvas) {
  const c = canvas.getContext('2d');
  c.fillStyle = PAPER; c.fillRect(0, 0, canvas.width, canvas.height);
  c.font = '13px system-ui'; c.lineWidth = 1; c.textAlign = 'left'; c.setLineDash([]);
  return c;
}

// ---------------------------------------------------------------- 1. two columns and the lowest pressure
function drawColumns() {
  const b = +$('#col-b').value, cols = twoColumns(b), canvas = $('#col-canvas'), c = start(canvas), W = canvas.width;
  $('#col-b-value').textContent = b.toFixed(2);
  const L = 52, R = W - 74, top = 16, bottom = 290, strip = 312, T = 2.5, lo = -2.4, hi = 3.6;
  const X = t => L + t / T * (R - L), Y = v => bottom - (v - lo) / (hi - lo) * (bottom - top);
  const colour = [BLUE, OCHRE], soft = [BLUE_SOFT, OCHRE_SOFT];
  c.strokeStyle = LINE; c.fillStyle = MUTED; c.textAlign = 'right';
  for (let v = -2; v <= 3; v++) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.fillText(fix(v, 0), L - 8, Y(v) + 4); }
  c.textAlign = 'center';
  for (let t = 0; t <= T + 1e-9; t += 0.5) c.fillText(t.toFixed(1), X(t), strip + 40);
  c.fillText('t', R + 16, strip + 40);
  const r = lowestParts(cols, 0, T, 1500);
  c.save(); c.beginPath(); c.rect(L, top, R - L, bottom - top); c.clip();
  const curve = (col, width, style) => {
    c.strokeStyle = style; c.lineWidth = width; c.beginPath();
    for (let i = 0; i <= 500; i++) { const t = T * i / 500, y = Y(columnPressure(col.A, col.B, t)); i ? c.lineTo(X(t), y) : c.moveTo(X(t), y); }
    c.stroke();
  };
  // the lowest pressure, thick, in the colour of its column
  for (const part of r.parts) {
    const col = cols[part.column];
    c.strokeStyle = soft[part.column].replace('.16', '.45').replace('.18', '.45'); c.lineWidth = 9; c.lineCap = 'round'; c.beginPath();
    for (let i = 0; i <= 200; i++) { const t = part.from + (part.to - part.from) * i / 200, y = Y(columnPressure(col.A, col.B, t)); i ? c.lineTo(X(t), y) : c.moveTo(X(t), y); }
    c.stroke();
  }
  c.lineCap = 'butt';
  cols.forEach((col, j) => curve(col, 2, colour[j]));
  c.restore();
  // crossings
  for (const t of r.changes) {
    const col = cols[0], y = Y(columnPressure(col.A, col.B, t));
    c.strokeStyle = MUTED; c.setLineDash([4, 4]); c.beginPath(); c.moveTo(X(t), Math.max(top, y)); c.lineTo(X(t), strip + 22); c.stroke(); c.setLineDash([]);
    c.fillStyle = INK; c.beginPath(); c.arc(X(t), y, 5, 0, 2 * Math.PI); c.fill();
  }
  // labels at the right end of each curve
  c.textAlign = 'left'; c.font = '13px system-ui';
  const ends = cols.map(col => Y(columnPressure(col.A, col.B, T)));
  if (Math.abs(ends[0] - ends[1]) < 16) { const m = (ends[0] + ends[1]) / 2; ends[0] = m + (ends[0] >= ends[1] ? 9 : -9); ends[1] = m + (ends[1] > ends[0] ? 9 : -9); }
  cols.forEach((col, j) => { c.fillStyle = colour[j]; c.fillText(`column ${j + 1}`, R + 6, Math.min(bottom, Math.max(top + 8, ends[j])) + 4); });
  c.fillStyle = MUTED; c.textAlign = 'right'; c.fillText('ψ', L - 30, top + 10);
  // strip: which column is the lowest
  c.textAlign = 'right'; c.fillText('lowest', L - 8, strip + 15);
  for (const part of r.parts) {
    c.fillStyle = soft[part.column]; c.fillRect(X(part.from), strip, X(part.to) - X(part.from), 22);
    if (X(part.to) - X(part.from) > 30) { c.fillStyle = colour[part.column]; c.textAlign = 'center'; c.fillText(String(part.column + 1), (X(part.from) + X(part.to)) / 2, strip + 15); }
  }
  const k = r.changes.length, parts = r.parts.length;
  $('#col-reading').innerHTML = k
    ? `<b>${k} crossing${k > 1 ? 's' : ''}</b> at <i>t</i> = ${r.changes.map(t => t.toFixed(2)).join(' and ')}. The lowest pressure has ${parts} parts (columns ${r.parts.map(p => p.column + 1).join(', ')}). Inside a carpet’s interval they would give ${2 * parts} transitions.`
    : `<b>No crossing</b> for 0 ≤ <i>t</i> ≤ 2.5: column ${r.parts[0].column + 1} is the lowest everywhere. One part gives two transitions.`;
}
exhibit('#fig-columns', () => { $('#col-b').addEventListener('input', drawColumns); drawColumns(); });

// ---------------------------------------------------------------- 2. Descartes' rule, with a sum the reader can change
let sumExample = 'four';
function sliders() {
  const box = $('#sum-sliders');
  box.innerHTML = [0, 1, 2, 3, 4].map(i => `<div><div class="figure-label"><label for="sum-c${i}"><i>c</i>${sub(i)}</label><output id="sum-c${i}-value" for="sum-c${i}"></output></div><input id="sum-c${i}" type="range" min="-10" max="10" step="0.05" value="0"></div>`).join('');
}
const coefficients = () => [0, 1, 2, 3, 4].map(i => +$(`#sum-c${i}`).value);
function setExample(name) {
  sumExample = name;
  SIGN_EXAMPLES[name].forEach((v, i) => { $(`#sum-c${i}`).value = v; });
  pressed($$('[data-sum]'), b => b.dataset.sum === name);
  drawSum();
}
function drawSum() {
  const cs = coefficients(), terms = cs.map((v, i) => [i, v]), canvas = $('#sum-canvas'), c = start(canvas), W = canvas.width;
  cs.forEach((v, i) => { $(`#sum-c${i}-value`).textContent = fix(v); });
  const L = 46, R = W - 18, top = 18, bottom = 206, lo = -6, hi = 6;
  const X = t => L + (t - lo) / (hi - lo) * (R - L), Y = v => (top + bottom) / 2 - Math.cbrt(v) * (bottom - top) / 2;
  c.strokeStyle = LINE; c.fillStyle = MUTED; c.textAlign = 'right';
  for (const v of [-1, 0, 1]) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.fillText(fix(v, 0), L - 8, Y(v) + 4); }
  c.textAlign = 'center';
  for (let t = lo + 2; t < hi; t += 2) c.fillText(fix(t, 0), X(t), bottom + 18);
  c.fillText('t', R - 4, bottom + 18);
  c.strokeStyle = INK; c.lineWidth = 2.2; c.beginPath();
  for (let i = 0; i <= 600; i++) { const t = lo + (hi - lo) * i / 600, y = Y(scaledSum(terms, t)); i ? c.lineTo(X(t), y) : c.moveTo(X(t), y); }
  c.stroke();
  const zeros = signChangeZeros(terms, -9, 9), shown = zeros.filter(t => t >= lo && t <= hi);
  c.fillStyle = OCHRE;
  for (const t of shown) { c.beginPath(); c.arc(X(t), Y(0), 5, 0, 2 * Math.PI); c.fill(); }
  // the coefficients in the order of the rates
  const rowTop = 282, h = 46, gap = 12, w = (R - L - 4 * gap) / 5, cx = i => L + i * (w + gap) + w / 2;
  c.fillStyle = MUTED; c.textAlign = 'left'; c.fillText('Signs of the coefficients, in the order of the rates', L, rowTop - 30);
  cs.forEach((v, i) => {
    c.fillStyle = v > 0 ? BLUE_SOFT : v < 0 ? 'rgba(180,68,54,.16)' : 'rgba(85,96,106,.08)';
    c.fillRect(L + i * (w + gap), rowTop, w, h);
    c.fillStyle = v > 0 ? BLUE : v < 0 ? RED : MUTED; c.textAlign = 'center'; c.font = '600 20px system-ui';
    c.fillText(v > 0 ? '+' : v < 0 ? '−' : '0', cx(i), rowTop + 22);
    c.font = '12px system-ui'; c.fillText(`c${sub(i)} = ${fix(v)}`, cx(i), rowTop + 39);
    c.fillStyle = MUTED; c.fillText(`rate ${i}`, cx(i), rowTop + h + 16);
  });
  // a mark over each sign change (zero coefficients are skipped)
  const nonzero = cs.map((v, i) => [i, v]).filter(([, v]) => v !== 0);
  c.strokeStyle = OCHRE; c.lineWidth = 2;
  for (let k = 1; k < nonzero.length; k++) {
    const [i, a] = nonzero[k - 1], [j, b] = nonzero[k];
    if (Math.sign(a) !== Math.sign(b)) {
      c.beginPath(); c.moveTo(cx(i), rowTop - 3); c.quadraticCurveTo((cx(i) + cx(j)) / 2, rowTop - 20, cx(j), rowTop - 3); c.stroke();
    }
  }
  const V = signChanges(terms), z = zeros.length, outside = z - shown.length;
  $('#sum-reading').innerHTML = cs.every(v => v === 0) ? 'All coefficients are zero.'
    : `<b>${V} sign change${V === 1 ? '' : 's'}</b> in the coefficients, so at most ${V} real zero${V === 1 ? '' : 's'}. The sum changes sign ${z} time${z === 1 ? '' : 's'}${outside ? ` (${outside} outside the window)` : ''}.${z < V ? ' The rule gives an upper bound, not the exact number.' : ''}`;
}
exhibit('#fig-signs', () => {
  sliders();
  for (const i of [0, 1, 2, 3, 4]) $(`#sum-c${i}`).addEventListener('input', () => { pressed($$('[data-sum]'), () => false); drawSum(); });
  $$('[data-sum]').forEach(b => b.addEventListener('click', () => setExample(b.dataset.sum)));
  setExample(sumExample);
});

// ---------------------------------------------------------------- 3. four crossings: certified, touching, unfolded
let mode = 'certified';
function drawCross() {
  const eps = +$('#cross-eps').value / 100;
  const par = mode === 'certified' ? CERTIFIED : mode === 'touch' ? touching() : unfold(eps);
  $('#cross-eps-value').textContent = mode === 'unfold' ? eps.toFixed(2) : '—';
  pressed($$('[data-mode]'), b => b.dataset.mode === mode);
  const tmax = mode === 'certified' ? 5 : mode === 'touch' ? 3 : 5.6 * eps;
  const zeros = crossings(par, tmax, 4000), canvas = $('#cross-canvas'), c = start(canvas), W = canvas.width;
  const L = 40, R = W - 16, mid = 140, amp = 112, N = 760;
  const vals = Array.from({length: N + 1}, (_, i) => difference(par, tmax * (i + 0.5) / (N + 1)));
  const root4 = v => Math.sign(v) * Math.abs(v) ** 0.25, top = Math.max(...vals.map(v => Math.abs(root4(v))), 1e-9);
  const X = t => L + t / tmax * (R - L), Y = v => mid - root4(v) / top * amp;
  c.strokeStyle = LINE; c.beginPath(); c.moveTo(L, mid); c.lineTo(R, mid); c.stroke();
  c.fillStyle = MUTED; c.fillText('three-map column lower', L + 6, mid - amp - 2); c.fillText('two-map column lower', L + 6, mid + amp + 12);
  c.strokeStyle = INK; c.lineWidth = 2.5; c.beginPath();
  vals.forEach((v, i) => { const t = tmax * (i + 0.5) / (N + 1); i ? c.lineTo(X(t), Y(v)) : c.moveTo(X(t), Y(v)); });
  c.stroke();
  c.fillStyle = INK;
  for (const z of zeros) { c.beginPath(); c.arc(X(z), mid, 5, 0, 2 * Math.PI); c.fill(); }
  vals.forEach((v, i) => { c.fillStyle = v < 0 ? BLUE_SOFT.replace('.16', '.55') : OCHRE_SOFT.replace('.18', '.55'); c.fillRect(L + i * (R - L) / (N + 1), 284, (R - L) / (N + 1) + 0.6, 16); });
  c.fillStyle = MUTED; c.textAlign = 'left'; c.fillText('t = 0', L, 322); c.textAlign = 'right'; c.fillText(`t = ${tmax.toFixed(2)}`, R, 322);
  const parts = zeros.length + 1;
  $('#cross-reading').innerHTML = mode === 'touch'
    ? `<b>The touching point.</b> The pressures touch at <i>t</i> = 0 to order four and do not cross: α = ${par.alpha.toFixed(4)}, <i>p</i> = ${par.p.toFixed(4)}, <i>q</i> = ${par.q.toFixed(4)}, <i>d</i> = ${par.d.toFixed(4)}.`
    : `<b>${zeros.length} crossings</b> at <i>t</i> = ${zeros.map(z => z.toFixed(3)).join(', ')}: ${parts} parts, ${2 * parts} transitions. α = ${par.alpha.toFixed(4)}, <i>p</i> = ${par.p.toFixed(4)}, <i>q</i> = ${par.q.toFixed(4)}, <i>d</i> = ${par.d.toFixed(mode === 'certified' ? 4 : 5)}.`;
}
exhibit('#fig-cross', () => {
  $$('[data-mode]').forEach(b => b.addEventListener('click', () => { mode = b.dataset.mode; drawCross(); }));
  $('#cross-eps').addEventListener('input', () => { mode = 'unfold'; drawCross(); });
  drawCross();
});

// ---------------------------------------------------------------- 4. the triangle of parameters and its pieces
let cover = 'pieces';
function drawCover() {
  const canvas = $('#cover-canvas'), c = start(canvas);
  pressed($$('[data-cover]'), b => b.dataset.cover === cover);
  const top = [380, 40], left = [72, 572], right = [688, 572];
  const P = ([b, p, h]) => { const s = b + p + h; return [(b * top[0] + p * left[0] + h * right[0]) / s, (b * top[1] + p * left[1] + h * right[1]) / s]; };
  const poly = (pts, fill, stroke, width = 1) => {
    c.beginPath(); pts.map(P).forEach(([x, y], i) => (i ? c.lineTo(x, y) : c.moveTo(x, y))); c.closePath();
    if (fill) { c.fillStyle = fill; c.fill(); }
    if (stroke) { c.strokeStyle = stroke; c.lineWidth = width; c.stroke(); }
  };
  const ring = (pt, r, colour, label, dx = 12, dy = 4) => {
    const [x, y] = P(pt); c.strokeStyle = colour; c.lineWidth = 2; c.beginPath(); c.arc(x, y, r, 0, 2 * Math.PI); c.stroke();
    if (label) { c.fillStyle = colour; c.textAlign = dx < 0 ? 'right' : 'left'; c.fillText(label, x + dx, y + dy); }
  };
  for (const [kind, rays] of SIX_MAP_PIECES) {
    if (cover === 'pieces') poly(rays, kind === 'V' ? BLUE_SOFT : OCHRE, kind === 'V' ? 'rgba(49,94,180,.55)' : OCHRE, 0.8);
    else poly(rays, null, 'rgba(85,96,106,.22)', 0.6);
  }
  poly([[1, 0, 0], [0, 1, 0], [0, 0, 1]], null, INK, 1.2);
  const sector = [(1 + 0) / 2, 0.006, 0.494];
  if (cover === 'pieces') {
    ring(sector, 14, OCHRE, 'direct count', 20, 4);
  } else {
    poly([[1, 1, 1], [0, 0, 1], [0, 1, 1]], 'rgba(112,84,139,.20)', VIOLET, 1.5);                 // b ≤ p ≤ q − p
    const [a, b] = [P([1, 0, 0]), P([2, 1, 1])];                                                     // q = 2p, p ≤ b/2
    c.strokeStyle = VIOLET; c.lineWidth = 4; c.beginPath(); c.moveTo(...a); c.lineTo(...b); c.stroke();
    const rect = [[0.796, 1.496], [0.804, 1.496], [0.804, 1.504], [0.796, 1.504]].map(([p, q]) => gapsPoint(1, p, q));
    poly(rect, OCHRE, OCHRE, 1);
    ring(gapsPoint(1, 0.8, 1.5), 10, OCHRE, null);
    c.fillStyle = VIOLET; c.textAlign = 'center';
    const [vx, vy] = P([0.06, 0.2, 0.74]); c.fillText('Proposition 20', vx, vy);
    const [sx, sy] = P([0.8, 0.1, 0.1]); c.textAlign = 'right'; c.fillText('Proposition 20 (q = 2p)', sx - 26, sy);
  }
  // the certified pair and the touching point
  const T = touching(), cert = P(gapsPoint(1, CERTIFIED.p, CERTIFIED.q)), touch = P(gapsPoint(1, T.p, T.q));
  const callout = ([x, y], [lx, ly], text, colour, align) => {
    c.strokeStyle = colour; c.lineWidth = 1; c.beginPath(); c.moveTo(x, y); c.lineTo(lx, ly); c.stroke();
    c.font = '13px system-ui'; const w = c.measureText(text).width, x0 = align === 'right' ? lx - w - 4 : lx + 4;
    c.fillStyle = PAPER; c.fillRect(x0 - 3, ly - 11, w + 6, 16); c.fillStyle = colour; c.textAlign = 'left'; c.fillText(text, x0, ly + 2);
  };
  callout(cert, [cert[0] - 110, cert[1] + 120], 'certified pair', INK, 'right');
  if (cover === 'earlier') { const r = P(gapsPoint(1, 0.8, 1.5)); callout([r[0] + 8, r[1] - 6], [r[0] + 150, r[1] - 100], 'Proposition 19', OCHRE, 'left'); }
  callout(touch, [touch[0] + 90, touch[1] + 130], 'touching point', RED, 'left');
  c.fillStyle = INK; c.beginPath(); c.arc(cert[0], cert[1], 5, 0, 2 * Math.PI); c.fill();
  c.strokeStyle = RED; c.lineWidth = 2; c.beginPath(); c.arc(touch[0], touch[1], 6, 0, 2 * Math.PI); c.stroke();
  // corners
  c.fillStyle = MUTED; c.font = '14px system-ui'; c.textAlign = 'center';
  c.fillText('b = 1', top[0], top[1] - 14);
  c.textAlign = 'left'; c.fillText('p = 1', left[0] - 8, left[1] + 22);
  c.textAlign = 'right'; c.fillText('q − p = 1', right[0] + 8, right[1] + 22);
  c.save(); c.translate(top[0] + 0.28 * (right[0] - top[0]) + 22, top[1] + 0.28 * (right[1] - top[1]) - 12); c.rotate(Math.atan2(right[1] - top[1], right[0] - top[0])); c.textAlign = 'center'; c.fillText('side p = 0', 0, 0); c.restore();
  const [num, den] = totalArea();
  $('#cover-reading').innerHTML = cover === 'pieces'
    ? `<b>122 pieces.</b> On 120 (blue) the variance chain gives at most two sign changes of <i>K</i>′. On 2 (ochre, very thin) the direct count excludes five crossings. Their exact areas add up to ${num === den ? 'exactly 1' : `${num}/${den}`}, checked again here with whole numbers.`
    : '<b>Before Theorem 24.</b> Violet: Proposition 20, at most two crossings, by hand. Ochre: the small rectangle of Proposition 19, at most four, by an interval check. The rest of the triangle was open.';
}
function boundsTable() {
  const from = {6: 'Theorem 2: certify_ten.py, Lean', 7: 'certify_ten.py', 8: 'certify_sixteen.py', 9: 'certify_sixteen.py'};
  $('#bounds-body').innerHTML = [6, 7, 8, 9].map(n => {
    const b = bounds(n);
    return `<tr${b.lower === b.upper ? ' class="settled"' : ''}><td>${n}</td><td>${b.lower}</td><td>${b.upper}</td><td>${from[n]}</td></tr>`;
  }).join('');
}
exhibit('#fig-cover', () => {
  $$('[data-cover]').forEach(b => b.addEventListener('click', () => { cover = b.dataset.cover; drawCover(); }));
  drawCover(); boundsTable();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
