import {$, $$, trackReading, PAPER, BLUE, OCHRE} from '../../../book.mjs';
import {exhibit, pressed, playable, MUTED, LINE} from '../../../exhibit.mjs';
import {FORMS, shadow, shadowSizes, countRatio, entropyRatio, RUZSA, square, witness15, BOUNDS, constantAt, rowSet, ballAndStrip}
  from './engine.mjs';

const INK = '#20262a';
const BLUE_FILL = 'rgba(49,94,180,.13)', OCHRE_FILL = 'rgba(161,76,35,.12)';

// ---------------------------------------------------------------- 1. ball and strip
const ROWS = rowSet(), R = 0.07, SCALE_R = 0.004;
let centre = ROWS[2];

function drawLocal() {
  const canvas = $('#local-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const deg = +$('#local-angle').value, theta = deg * Math.PI / 180, u = [Math.cos(theta), Math.sin(theta)];
  $('#local-angle-value').textContent = `${deg}°`;
  const S = 360, X = x => 380 + (x - 0.47) * S, Y = y => 340 - (y - 0.05) * S, top = 8, bottom = 344;
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  c.save(); c.beginPath(); c.rect(0, top, W, bottom - top); c.clip();
  // the strip {z : |ℓ(z) − ℓ(c)| ≤ R}: a band at a right angle to u
  const v = [-u[1], u[0]], far = 3;
  const corner = (s, t) => [centre[0] + s * R * u[0] + t * v[0], centre[1] + s * R * u[1] + t * v[1]];
  c.fillStyle = OCHRE_FILL; c.beginPath();
  [[-1, -far], [1, -far], [1, far], [-1, far]].forEach(([s, t], i) => { const p = corner(s, t); i ? c.lineTo(X(p[0]), Y(p[1])) : c.moveTo(X(p[0]), Y(p[1])); });
  c.closePath(); c.fill();
  c.strokeStyle = OCHRE; c.lineWidth = 1; c.setLineDash([5, 4]);
  for (const s of [-1, 1]) { const a = corner(s, -far), b = corner(s, far); c.beginPath(); c.moveTo(X(a[0]), Y(a[1])); c.lineTo(X(b[0]), Y(b[1])); c.stroke(); }
  c.setLineDash([]);
  // the ball
  c.fillStyle = BLUE_FILL; c.strokeStyle = BLUE; c.lineWidth = 1.5;
  c.beginPath(); c.arc(X(centre[0]), Y(centre[1]), R * S, 0, 2 * Math.PI); c.fill(); c.stroke();
  // the points
  const l = p => p[0] * u[0] + p[1] * u[1], lc = l(centre);
  for (const p of ROWS) {
    const inBall = Math.hypot(p[0] - centre[0], p[1] - centre[1]) <= R + 1e-12, inStrip = Math.abs(l(p) - lc) <= R + 1e-12;
    c.fillStyle = inBall ? BLUE : inStrip ? OCHRE : INK;
    c.beginPath(); c.arc(X(p[0]), Y(p[1]), p === centre ? 5 : 3.5, 0, 2 * Math.PI); c.fill();
  }
  c.restore();
  // direction of the form
  const ax = 690, ay = 300;
  c.strokeStyle = MUTED; c.fillStyle = MUTED; c.lineWidth = 1.5;
  c.beginPath(); c.moveTo(ax, ay); c.lineTo(ax + 36 * u[0], ay - 36 * u[1]); c.stroke();
  c.beginPath(); c.arc(ax + 36 * u[0], ay - 36 * u[1], 3, 0, 2 * Math.PI); c.fill();
  c.font = '13px system-ui'; c.textAlign = 'center'; c.fillText('direction of ℓ', ax, ay + 30);
  // the two shadows in the window [ℓ(c) − R, ℓ(c) + R], enlarged
  const s = ballAndStrip(ROWS, centre, R, theta, SCALE_R), L = 150, Rt = 740, Z = t => L + (t - (lc - R)) / (2 * R) * (Rt - L);
  c.strokeStyle = LINE; c.lineWidth = 1; c.beginPath(); c.moveTo(0, bottom + 4); c.lineTo(W, bottom + 4); c.stroke();
  c.textAlign = 'left'; c.font = '14px system-ui';
  [[s.ball, BLUE, 388, 'ball', s.nBall], [s.strip, OCHRE, 440, 'strip', s.nStrip]].forEach(([vals, col, y, name, n]) => {
    c.fillStyle = MUTED; c.fillText(`shadow of the ${name}`, 12, y + 5);
    c.strokeStyle = LINE; c.beginPath(); c.moveTo(L, y); c.lineTo(Rt, y); c.stroke();
    c.strokeStyle = col; c.lineWidth = 2;
    for (const t of vals) { c.beginPath(); c.moveTo(Z(t), y - 10); c.lineTo(Z(t), y + 10); c.stroke(); }
    c.lineWidth = 1; c.fillStyle = col; c.textAlign = 'right'; c.fillText(`${n} pieces`, Rt, y - 14); c.textAlign = 'left';
  });
  $('#local-verdict').innerHTML = `In this window the part of the set in the ball casts <b>${s.nBall}</b> pieces of size <i>r</i>; the strip catches <b>${s.nStrip}</b>. ` +
    (s.nStrip > s.nBall ? 'The far rows add to the profile φ, but not to the local profile ψ.' : 'Here the two counts agree.');
}
exhibit('#fig-local', () => {
  $('#local-angle').addEventListener('input', drawLocal);
  $('#local-canvas').addEventListener('click', e => {
    const canvas = $('#local-canvas'), box = canvas.getBoundingClientRect();
    const px = (e.clientX - box.left) * canvas.width / box.width, py = (e.clientY - box.top) * canvas.height / box.height;
    const x = 0.47 + (px - 380) / 360, y = 0.05 + (340 - py) / 360;
    let best = null, d = Infinity;
    for (const p of ROWS) { const q = Math.hypot(p[0] - x, p[1] - y); if (q < d) { d = q; best = p; } }
    if (d < 0.05) { centre = best; drawLocal(); }
  });
  drawLocal();
});

// ---------------------------------------------------------------- 2. a finite set of lattice points
const LO = -3, HI = 4, CELL = 44, GX = 34, GY = 22;
const RANGES = {x: [-3, 4], y: [-3, 4], sum: [-6, 8], diff: [-7, 7], x2y: [-9, 12]};
let points = new Map(); // "x,y" -> weight (null: equal weights)
let weighted = false;
const PRESETS = {
  ruzsa: () => RUZSA.map(p => [p, null]),
  square: () => square(4).map(p => [p, null]),
  witness: () => { const w = witness15(); return w.points.map((p, i) => [p, w.weights[i]]); },
  clear: () => []
};
function setPreset(name) {
  points = new Map(PRESETS[name]().map(([p, w]) => [String(p), w]));
  weighted = name === 'witness';
}
const current = () => [...points.keys()].map(k => k.split(',').map(Number));
const dotRadius = w => w === null ? 7 : 3 + 6 * Math.max(0, 1 + Math.log10(w) / 70);

function drawGrid() {
  const canvas = $('#grid-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  const PX = x => GX + CELL / 2 + (x - LO) * CELL, PY = y => GY + CELL / 2 + (HI - y) * CELL;
  c.font = '12px system-ui'; c.fillStyle = MUTED; c.textAlign = 'center';
  for (let v = LO; v <= HI; v++) { c.fillText(String(v), PX(v), GY + 8 * CELL + 14); c.textAlign = 'right'; c.fillText(String(v), GX - 6, PY(v) + 4); c.textAlign = 'center'; }
  c.strokeStyle = LINE; c.lineWidth = 1;
  c.beginPath(); c.moveTo(PX(0), GY); c.lineTo(PX(0), GY + 8 * CELL); c.moveTo(GX, PY(0)); c.lineTo(GX + 8 * CELL, PY(0)); c.stroke();
  const G = current();
  for (let x = LO; x <= HI; x++) for (let y = LO; y <= HI; y++) {
    const key = `${x},${y}`;
    if (points.has(key)) { c.fillStyle = BLUE; c.beginPath(); c.arc(PX(x), PY(y), dotRadius(points.get(key)), 0, 2 * Math.PI); c.fill(); }
    else { c.fillStyle = LINE; c.beginPath(); c.arc(PX(x), PY(y), 2.5, 0, 2 * Math.PI); c.fill(); }
  }
  // five shadows on number lines
  const left = 430, right = 742, n = shadowSizes(G);
  FORMS.forEach(({key, label, f}, i) => {
    const y = 58 + i * 70, [a, b] = RANGES[key], Z = t => left + (t - a) / (b - a) * (right - left);
    c.textAlign = 'left'; c.font = '14px system-ui'; c.fillStyle = key === 'diff' ? OCHRE : INK;
    c.fillText(`${label}`, left, y - 16); c.fillStyle = MUTED; c.textAlign = 'right'; c.fillText(`${n[key]} value${n[key] === 1 ? '' : 's'}`, right, y - 16);
    c.strokeStyle = LINE; c.beginPath(); c.moveTo(left, y); c.lineTo(right, y); c.stroke();
    for (let t = a; t <= b; t++) { c.beginPath(); c.moveTo(Z(t), y - 3); c.lineTo(Z(t), y + 3); c.stroke(); }
    const mass = new Map();
    for (const p of G) { const v = f(p), w = points.get(String(p)); mass.set(v, weighted ? (mass.get(v) || 0) + w : null); }
    c.fillStyle = key === 'diff' ? OCHRE : BLUE;
    for (const v of shadow(G, f)) { c.beginPath(); c.arc(Z(v), y, weighted ? dotRadius(mass.get(v)) - 1 : 5, 0, 2 * Math.PI); c.fill(); }
  });
  const r3 = countRatio(G), r4 = countRatio(G, ['x', 'y', 'sum', 'x2y']), fmt = r => r === null ? '—' : r.toFixed(4);
  let text = `${G.length} point${G.length === 1 ? '' : 's'}. ` +
    `Three inputs: log ${n.diff} / log ${Math.max(n.x, n.y, n.sum)} = <b>${fmt(r3)}</b> (Katz–Tao: at most 11/6 = 1.8333). ` +
    `With <i>x</i> + 2<i>y</i>: <b>${fmt(r4)}</b> (at most 7/4 = 1.75).`;
  if (r3 === null) text = `${G.length} point${G.length === 1 ? '' : 's'}. Every input shadow has one value, so the ratio is not defined. Add points.`;
  if (weighted) {
    const ws = G.map(p => points.get(String(p)));
    text += ` With these weights the entropy ratio is <b>${entropyRatio(G, ws).toFixed(6)}</b>: only two sums, but fifteen differences.`;
  }
  $('#grid-verdict').innerHTML = text;
}
exhibit('#fig-dictionary', () => {
  const buttons = $$('[data-preset]');
  buttons.forEach(b => b.addEventListener('click', () => { setPreset(b.dataset.preset); pressed(buttons, x => x === b); drawGrid(); }));
  $('#grid-canvas').addEventListener('click', e => {
    const canvas = $('#grid-canvas'), box = canvas.getBoundingClientRect();
    const px = (e.clientX - box.left) * canvas.width / box.width, py = (e.clientY - box.top) * canvas.height / box.height;
    const x = LO + Math.floor((px - GX) / CELL), y = HI - Math.floor((py - GY) / CELL);
    if (x < LO || x > HI || y < LO || y > HI) return;
    if (weighted) { for (const k of points.keys()) points.set(k, null); weighted = false; }
    const key = `${x},${y}`;
    points.has(key) ? points.delete(key) : points.set(key, null);
    pressed(buttons, () => false); drawGrid();
  });
  setPreset('ruzsa'); drawGrid();
});

// ---------------------------------------------------------------- 3. the bounds on λ
const STATUS = {proved: '<span class="status status-proved">Proved</span>', preprint: '<span class="status status-preprint">Preprint</span>',
  ours: '<span class="status status-ours">Ours</span>', certificate: 'certificate'};
exhibit('#fig-bounds', () => {
  const lo = 1.6, hi = 1.85, L = 24, Rt = 616, Z = v => L + (v - lo) / (hi - lo) * (Rt - L);
  const best = Math.max(...BOUNDS.filter(b => b.side === 'lower').map(b => b.value)), least = Math.min(...BOUNDS.filter(b => b.side === 'upper').map(b => b.value));
  const ticks = [1.6, 1.65, 1.7, 1.75, 1.8, 1.85].map(v => `<path d="M${Z(v)} 70v5" stroke="var(--muted)"/><text x="${Z(v)}" y="90" text-anchor="middle" font-size="12" fill="var(--muted)">${v.toFixed(2)}</text>`).join('');
  const marks = BOUNDS.map(b => `<path d="M${Z(b.value).toFixed(2)} ${b.side === 'lower' ? 50 : 52}v18" stroke="${b.side === 'lower' ? 'var(--blue)' : 'var(--ochre)'}" stroke-width="2"/>`).join('');
  const label = (v, text, col, y, anchor = 'middle') => `<text x="${Z(v).toFixed(1)}" y="${y}" text-anchor="${anchor}" font-size="12.5" fill="${col}">${text}</text>`;
  $('#bounds-line').innerHTML = `<g font-family="system-ui, sans-serif">
    <rect x="${Z(best)}" y="46" width="${Z(least) - Z(best)}" height="24" fill="rgba(49,94,180,.12)"/>
    <path d="M${L} 70H${Rt}" stroke="var(--line-strong)"/>${ticks}${marks}
    ${label(BOUNDS[0].value, 'log 6/log 3', 'var(--blue)', 40)}
    ${label(best, '1.77899 (three bounds)', 'var(--blue)', 24, 'end')}
    ${label(least, '1.82635', 'var(--ochre)', 40, 'middle')}
    ${label(11 / 6, '11/6', 'var(--ochre)', 24, 'middle')}
    ${label((best + least) / 2, 'λ', 'var(--ink)', 112)}</g>`;
  $('#bounds-table tbody').innerHTML = BOUNDS.map(b => `<tr><td>${b.side === 'lower' ? 'lower' : 'upper'}: ${b.who}</td><td>${b.shown}</td><td>${b.where}</td><td>${STATUS[b.status]}</td></tr>`).join('');
});

// ---------------------------------------------------------------- 4. λ(a) = min{λ, 2/a}
const LAM_LO = BOUNDS[3].value, LAM_HI = BOUNDS[4].value;
function drawDimension() {
  const canvas = $('#dim-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height, a = +$('#dim-a').value;
  $('#dim-a-value').textContent = a.toFixed(2);
  const L = 56, Rt = W - 20, T = 18, B = H - 42, y0 = 0.9, y1 = 2.2;
  const X = v => L + v / 2 * (Rt - L), Y = v => B - (v - y0) / (y1 - y0) * (B - T);
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  c.font = '13px system-ui'; c.strokeStyle = LINE; c.fillStyle = MUTED; c.lineWidth = 1;
  for (const v of [1, 1.5, 2]) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(Rt, Y(v)); c.stroke(); c.textAlign = 'right'; c.fillText(v.toFixed(1), L - 8, Y(v) + 4); }
  c.textAlign = 'center';
  for (const v of [0, 0.5, 1, 1.5, 2]) c.fillText(v.toFixed(1), X(v), B + 18);
  c.fillText('dimension a', (L + Rt) / 2, H - 6);
  c.save(); c.beginPath(); c.rect(L, T, Rt - L, B - T); c.clip();
  // the band of possible values of λ(a)
  c.fillStyle = 'rgba(49,94,180,.22)'; c.beginPath();
  const N = 400, xs = Array.from({length: N + 1}, (_, i) => 0.02 + i / N * 1.98);
  xs.forEach((v, i) => { const y = constantAt(v, LAM_HI); i ? c.lineTo(X(v), Y(y)) : c.moveTo(X(v), Y(y)); });
  [...xs].reverse().forEach(v => c.lineTo(X(v), Y(constantAt(v, LAM_LO))));
  c.closePath(); c.fill();
  // the curve 2/a
  c.strokeStyle = MUTED; c.setLineDash([5, 4]); c.beginPath();
  xs.forEach((v, i) => i ? c.lineTo(X(v), Y(2 / v)) : c.moveTo(X(v), Y(2 / v))); c.stroke(); c.setLineDash([]);
  c.strokeStyle = BLUE; c.lineWidth = 2;
  for (const lam of [LAM_LO, LAM_HI]) { c.beginPath(); xs.forEach((v, i) => i ? c.lineTo(X(v), Y(constantAt(v, lam))) : c.moveTo(X(v), Y(constantAt(v, lam)))); c.stroke(); }
  c.restore();
  c.fillStyle = MUTED; c.textAlign = 'left'; c.fillText('2/a', X(1.55) + 6, Y(2 / 1.55) - 8);
  c.fillStyle = BLUE; c.fillText('λ', X(0.1), Y(LAM_HI) - 8);
  // the reader's dimension
  const yl = constantAt(a, LAM_LO), yh = constantAt(a, LAM_HI);
  c.strokeStyle = OCHRE; c.lineWidth = 1.5; c.beginPath(); c.moveTo(X(a), T); c.lineTo(X(a), B); c.stroke();
  c.fillStyle = OCHRE; c.beginPath(); c.arc(X(a), Y((yl + yh) / 2), 4.5, 0, 2 * Math.PI); c.fill();
  let text;
  if (a >= 2) text = 'At <i>a</i> = 2 every local shadow has dimension 1, by the two-shadow bound. So λ(2) = 1.';
  else if (2 / a <= LAM_LO) text = `Here 2/<i>a</i> = ${(2 / a).toFixed(4)} is below every possible value of λ. So λ(<i>a</i>) = 2/<i>a</i>: the two-shadow bound decides.`;
  else if (2 / a >= LAM_HI) text = `Here 2/<i>a</i> = ${(2 / a).toFixed(4)} is above every possible value of λ. So λ(<i>a</i>) = λ, the unknown constant, between 1.77899 and 1.82635.`;
  else text = `Here 2/<i>a</i> = ${(2 / a).toFixed(4)} lies inside the range of λ. So λ(<i>a</i>) is the smaller of λ and 2/<i>a</i>; the unknown value of λ decides which.`;
  $('#dim-verdict').innerHTML = text;
}
exhibit('#fig-dimension', () => { $('#dim-a').addEventListener('input', drawDimension); drawDimension(); });

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
