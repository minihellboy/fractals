import {$, $$, trackReading, PAPER, BLUE, OCHRE, RED} from '../../../book.mjs';
import {exhibit, pressed, playable, MUTED, LINE} from '../../../exhibit.mjs';
import {knownBands, pairFloor, realizable, cantorGraph, shadow, digitSet, range, squareExample, approachingHalf}
  from './engine.mjs';

const INK = '#20262a';
const f2 = x => x.toFixed(2);

// A plot of values against directions: axes and the scale. Returns the maps X (degrees) and Y (value).
function profileAxes(c, W, H, {L = 54, R = W - 18, top = 22, bottom = H - 34} = {}) {
  const X = d => L + d / 180 * (R - L), Y = v => bottom - v * (bottom - top);
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  return {X, Y, L, R, top, bottom, grid() {
    c.font = '13px system-ui'; c.fillStyle = MUTED; c.strokeStyle = LINE; c.lineWidth = 1;
    for (const v of [0, .5, 1]) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.textAlign = 'right'; c.fillText(v.toFixed(1), L - 8, Y(v) + 4); }
    c.textAlign = 'center';
    for (const d of [0, 45, 90, 135, 180]) c.fillText(`${d}°`, X(d), H - 10);
  }};
}

// ---------------------------------------------------------------- 1. the known rules as bands
function drawBands() {
  const a = +$('#band-a').value, b = +$('#band-b').value;
  $('#band-a-value').textContent = f2(a); $('#band-b-value').textContent = f2(b);
  const canvas = $('#band-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const {X, Y, L, R, grid} = profileAxes(c, W, H);
  const {floor, half, wu} = knownBands(a), cap = v => Math.min(1, v);
  const band = (lo, hi, colour, label) => {
    if (cap(hi) <= lo + 1e-9) return;
    c.fillStyle = colour; c.fillRect(L, Y(cap(hi)), R - L, Y(lo) - Y(cap(hi)));
    if (Y(lo) - Y(cap(hi)) > 16) { c.fillStyle = MUTED; c.font = '13px system-ui'; c.textAlign = 'right'; c.fillText(label, R - 8, (Y(lo) + Y(cap(hi))) / 2 + 4); }
  };
  band(0, floor, 'rgba(180,68,54,.20)', 'no direction');
  band(floor, Math.max(floor, half), 'rgba(161,76,35,.16)', 'at most one direction');
  band(Math.max(floor, half), wu, 'rgba(49,94,180,.11)', 'only countably many directions');
  grid();
  const p = pairFloor(a, b), theta0 = 60;
  // the floor a − b for every other direction
  if (p.allowed && p.others > 0) {
    c.strokeStyle = INK; c.lineWidth = 1.5; c.setLineDash([6, 4]);
    c.beginPath(); c.moveTo(L, Y(p.others)); c.lineTo(X(theta0) - 10, Y(p.others)); c.moveTo(X(theta0) + 10, Y(p.others)); c.lineTo(R, Y(p.others)); c.stroke();
    c.setLineDash([]); c.fillStyle = INK; c.font = '13px system-ui'; c.textAlign = 'left';
    c.fillText('a − b', X(theta0) + 60, Y(p.others) - 6);
  }
  // the one direction θ0 with its value b
  c.strokeStyle = p.allowed ? INK : RED; c.lineWidth = 1; c.beginPath(); c.moveTo(X(theta0), Y(1)); c.lineTo(X(theta0), Y(b)); c.stroke();
  c.fillStyle = p.allowed ? INK : RED; c.beginPath(); c.arc(X(theta0), Y(b), 5, 0, 2 * Math.PI); c.fill();
  c.textAlign = 'left'; c.font = '13px system-ui'; c.fillText('b at θ₀', X(theta0) + 9, Y(b) + (b > .9 ? 16 : -8));
  const rules = `At <i>a</i> = ${f2(a)}: every value is at least ${f2(floor)}; at most one direction is below ${f2(Math.min(1, half))}; only countably many are below ${f2(wu)}.`;
  let verdict;
  if (!p.allowed) verdict = `<b class="no">Not possible.</b> The value <i>b</i> = ${f2(b)} is below <i>a</i> − 1 = ${f2(a - 1)}. With a second shadow of dimension at most 1, the pair bound fails.`;
  else if (p.others === 0) verdict = `<b class="ok">No floor.</b> The value <i>b</i> = ${f2(b)} already carries <i>a</i>, so the pair bound asks nothing of the other directions.`;
  else verdict = `<b class="ok">Allowed.</b> Every other direction then needs a value of at least <i>a</i> − <i>b</i> = ${f2(p.others)}${b < half ? `, and θ<sub>0</sub> is the one direction below <i>a</i>/2` : ''}.`;
  $('#band-verdict').innerHTML = `${rules} ${verdict}`;
}
exhibit('#fig-bands', () => {
  for (const id of ['#band-a', '#band-b']) $(id).addEventListener('input', drawBands);
  drawBands();
});

// ---------------------------------------------------------------- 2. the Cantor graph of Theorem 7
const LEVEL = 8;
function drawGraph() {
  const a = +$('#graph-a').value, bInput = $('#graph-b');
  if (+bInput.value > a - .05) bInput.value = (a - .05).toFixed(2);
  const b = +bInput.value, deg = +$('#graph-theta').value, theta = deg * Math.PI / 180;
  $('#graph-a-value').textContent = f2(a); $('#graph-b-value').textContent = f2(b); $('#graph-theta-value').textContent = `${deg}°`;
  const canvas = $('#graph-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  const pts = cantorGraph(a, b, LEVEL), x0 = 46, y0 = 18, S = 330;
  const PX = u => x0 + u * S, PY = v => y0 + (1 - v) * S;
  c.strokeStyle = LINE; c.lineWidth = 1; c.strokeRect(x0, y0, S, S);
  // the line at angle θ through the centre
  c.strokeStyle = OCHRE; c.setLineDash([6, 4]); c.beginPath();
  c.moveTo(PX(.5) - Math.cos(theta) * S * .7, PY(.5) + Math.sin(theta) * S * .7);
  c.lineTo(PX(.5) + Math.cos(theta) * S * .7, PY(.5) - Math.sin(theta) * S * .7); c.stroke(); c.setLineDash([]);
  c.fillStyle = INK;
  for (const [u, v] of pts) c.fillRect(PX(u) - 1.5, PY(v) - 1.5, 3, 3);
  // shadows on the two axes, next to the square
  c.fillStyle = BLUE; for (const [u] of pts) c.fillRect(PX(u) - .75, y0 + S + 8, 1.5, 10);
  c.fillStyle = BLUE; for (const [, v] of pts) c.fillRect(x0 - 18, PY(v) - .75, 10, 1.5);
  c.fillStyle = MUTED; c.font = '13px system-ui'; c.textAlign = 'center'; c.fillText('horizontal coordinate g(x), vertical coordinate x', PX(.5), H - 6);
  // three shadows on the right, each scaled to the same width
  const left = 430, right = W - 16, rows = [
    {name: 'Horizontal line, θ = 0°', vals: shadow(pts, 0), dim: `dimension b = ${f2(b)}`},
    {name: 'Vertical line, θ = 90°', vals: shadow(pts, Math.PI / 2), dim: `dimension a = ${f2(a)}`},
    {name: `Line at θ = ${deg}°`, vals: shadow(pts, theta), dim: deg % 180 === 0 ? `dimension b = ${f2(b)}` : `dimension a = ${f2(a)}`, hue: OCHRE}];
  rows.forEach((row, i) => {
    const y = 60 + i * 115, lo = Math.min(...row.vals), hi = Math.max(...row.vals), span = hi - lo || 1;
    c.textAlign = 'left'; c.fillStyle = INK; c.font = '14px system-ui'; c.fillText(row.name, left, y - 16);
    c.fillStyle = MUTED; c.font = '13px system-ui'; c.textAlign = 'right'; c.fillText(row.dim, right, y - 16);
    c.strokeStyle = LINE; c.beginPath(); c.moveTo(left, y + 12); c.lineTo(right, y + 12); c.stroke();
    c.fillStyle = row.hue || BLUE;
    for (const v of row.vals) c.fillRect(left + (v - lo) / span * (right - left) - .75, y, 1.5, 24);
  });
  $('#graph-verdict').innerHTML = deg % 180 === 0
    ? `At θ = ${deg}° the line is horizontal. The shadow is <i>C<sub>b</sub></i>: dimension <i>b</i> = ${f2(b)} &lt; <i>a</i> = ${f2(a)}.`
    : `At θ = ${deg}° each small piece of the graph casts a bi-Lipschitz copy of a piece of <i>C<sub>a</sub></i>, so the shadow has dimension <i>a</i> = ${f2(a)}. Only the horizontal shadow is smaller.`;
}
exhibit('#fig-graph', () => {
  for (const id of ['#graph-a', '#graph-b', '#graph-theta']) $(id).addEventListener('input', drawGraph);
  drawGraph();
});

// ---------------------------------------------------------------- 3. the square example A_L × A_L
function drawSquare() {
  const L = +$('#sq-L').value, e = squareExample(L);
  $('#sq-L-value').textContent = String(L);
  const canvas = $('#sq-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  const A = digitSet(range(L), L * L, 2), Ssum = digitSet(range(2 * L - 1), L * L, 2);
  const full = 1 / (L + 1), piece = full * L ** -4; // A_L lies in [0, 1/(L+1)]; a level-2 piece has this diameter
  const x0 = 46, y0 = 18, S = 330, k = S / full, side = Math.max(1.5, piece * k);
  c.strokeStyle = LINE; c.lineWidth = 1; c.strokeRect(x0, y0, S, S);
  c.fillStyle = INK;
  for (const x of A) for (const y of A) c.fillRect(x0 + x * k, y0 + S - y * k - side, side, side);
  // the diagonal direction of the sum
  c.strokeStyle = OCHRE; c.setLineDash([6, 4]); c.beginPath(); c.moveTo(x0, y0 + S); c.lineTo(x0 + S, y0); c.stroke(); c.setLineDash([]);
  c.fillStyle = MUTED; c.font = '13px system-ui'; c.textAlign = 'center'; c.fillText(`${L ** 4} pieces of level 2`, x0 + S / 2, H - 22);
  // two shadows on the right, on the same scale [0, 2/(L+1)]
  const left = 430, right = W - 16, scale = (right - left) / (2 * full), rows = [
    {name: 'Shadow on an axis', vals: A, w: piece, hue: BLUE, note: `${L} digits`},
    {name: 'Diagonal shadow (sums)', vals: Ssum, w: 2 * piece, hue: OCHRE, note: `${2 * L - 1} digits`}];
  rows.forEach((row, i) => {
    const y = 90 + i * 150;
    c.textAlign = 'left'; c.fillStyle = INK; c.font = '14px system-ui'; c.fillText(row.name, left, y - 18);
    c.fillStyle = MUTED; c.font = '13px system-ui'; c.textAlign = 'right'; c.fillText(row.note + ' in base ' + L * L, right, y - 18);
    c.strokeStyle = LINE; c.beginPath(); c.moveTo(left, y + 14); c.lineTo(right, y + 14); c.stroke();
    c.fillStyle = row.hue;
    for (const v of row.vals) c.fillRect(left + v * scale, y, Math.max(1.5, row.w * scale), 28);
  });
  $('#sq-table').innerHTML = [
    [`Each axis shadow <i>A<sub>L</sub></i>: log ${L} / log ${L * L}`, e.axis.toFixed(3)],
    [`The set <i>A<sub>L</sub></i> × <i>A<sub>L</sub></i>: log ${L * L} / log ${L * L}`, e.set.toFixed(3)],
    [`Diagonal shadow <i>A<sub>L</sub></i> + <i>A<sub>L</sub></i>: log ${2 * L - 1} / log ${L * L}`, e.sum.toFixed(3)],
    ['Gain of the third shadow over 1/2', (e.sum - .5).toFixed(3)]].map(([t, v]) => `<tr><td>${t}</td><td>${v}</td></tr>`).join('');
}
exhibit('#fig-square', () => { $('#sq-L').addEventListener('input', drawSquare); drawSquare(); });

// ---------------------------------------------------------------- 4. the checker
const PRESETS = {
  halves: {a: 1, v: [.5, .5, .5]},
  raised: {a: 1, v: [.5, .5, .6]},
  zeros: {a: 1, v: [0, 0]},
  slack: {a: 1, v: [.6, .7, .6, .8]},
  approach: {a: 1, v: approachingHalf(1, 6).map(x => Math.round(x * 100) / 100)}
};
const check = {a: 1, v: [.5, .5, .5, .8, .8, .8], k: 3, preset: 'halves'};

function buildSliders() {
  const box = $('#check-values');
  box.innerHTML = range(check.k).map(i => `<div><div class="figure-label"><label for="check-v${i}">Value <i>v</i> at direction ${i + 1}</label><output id="check-v${i}-value" for="check-v${i}">${f2(check.v[i])}</output></div><input id="check-v${i}" type="range" min="0" max="1" step="0.01" value="${check.v[i]}"></div>`).join('');
  range(check.k).forEach(i => $(`#check-v${i}`).addEventListener('input', e => { check.v[i] = +e.target.value; check.preset = null; markPresets(); drawCheck(); }));
  pressed($$('[data-k]'), b => +b.dataset.k === check.k);
}
const markPresets = () => pressed($$('[data-preset]'), b => b.dataset.preset === check.preset);

function drawCheck() {
  const a = check.a, vals = check.v.slice(0, check.k);
  $('#check-a-value').textContent = f2(a);
  vals.forEach((v, i) => { const o = $(`#check-v${i}-value`); if (o) o.textContent = f2(v); });
  const canvas = $('#check-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const {X, Y, L, R, grid} = profileAxes(c, W, H);
  grid();
  const r = realizable(a, vals);
  // the order of the values: the two smallest and the third smallest
  const order = range(vals.length).sort((i, j) => vals[i] - vals[j] || i - j);
  const role = i => order.indexOf(i) < 2 ? BLUE : order.indexOf(i) === 2 ? OCHRE : INK;
  const pos = i => 180 * (i + .5) / vals.length;
  // marks for a and a/2
  c.font = '13px system-ui'; c.textAlign = 'left';
  if (a <= 1) { c.strokeStyle = RED; c.setLineDash([6, 4]); c.beginPath(); c.moveTo(L, Y(a)); c.lineTo(R, Y(a)); c.stroke(); c.fillStyle = RED; c.fillText('a', R - 14, Y(a) - 6); }
  c.strokeStyle = MUTED; c.setLineDash([2, 4]); c.beginPath(); c.moveTo(L, Y(Math.min(1, a / 2))); c.lineTo(R, Y(Math.min(1, a / 2))); c.stroke(); c.setLineDash([]);
  c.fillStyle = MUTED; c.fillText('a/2', R - 30, Y(Math.min(1, a / 2)) + 16);
  // the profile: 1 outside the special directions
  c.strokeStyle = INK; c.lineWidth = 2; c.beginPath();
  let from = 0;
  for (let i = 0; i < vals.length; i++) { c.moveTo(X(from), Y(1)); c.lineTo(X(pos(i)) - 3, Y(1)); from = pos(i) + 3 * 180 / (R - L); }
  c.moveTo(X(from), Y(1)); c.lineTo(X(180), Y(1)); c.stroke();
  vals.forEach((v, i) => {
    c.strokeStyle = role(i); c.lineWidth = 1; c.beginPath(); c.moveTo(X(pos(i)), Y(1)); c.lineTo(X(pos(i)), Y(v)); c.stroke();
    c.fillStyle = role(i); c.beginPath(); c.arc(X(pos(i)), Y(v), 5.5, 0, 2 * Math.PI); c.fill();
    c.textAlign = 'left'; c.fillText(f2(v), X(pos(i)) + 9, Y(v) + (v > .9 ? 18 : -8));
  });
  const [v1, v2, v3] = r.v, pad = vals.length < 3 ? ' With fewer than three special directions, the missing values are the value 1 of the other directions.' : '';
  const sum = `<i>v</i><sub>1</sub> + <i>v</i><sub>2</sub> = ${f2(v1)} + ${f2(v2)} = ${f2(v1 + v2)}`;
  let text;
  if (!r.ok && r.rule === 'pair') text = `<b class="no">Not realizable</b> at dimension <i>a</i> = ${f2(a)}. ${sum} is less than <i>a</i>: the pair bound excludes it.`;
  else if (!r.ok) text = `<b class="no">Not realizable</b> at dimension <i>a</i> = ${f2(a)}. ${sum} = <i>a</i> is a tight pair with 0 &lt; <i>v</i><sub>1</sub> and <i>v</i><sub>2</sub> &lt; 1, and the third smallest value <i>v</i><sub>3</sub> = ${f2(v3)} is not larger than <i>v</i><sub>2</sub>. The three-shadow theorem excludes it.`;
  else {
    const why = {
      zero: 'At <i>a</i> = 0 the realization of dimension 0 from the profile page does it.',
      line: `A zero value: Theorem 6 allows exactly the dimensions up to <i>v</i><sub>2</sub> = ${f2(v2)}. A Cantor set on one line, plus the set of dimension 0.`,
      product: `${sum} ≥ <i>a</i> and <i>v</i><sub>2</sub> = 1: a product of two Cantor sets, plus the set of dimension 0 (${r.source}).`,
      tight: `${sum} = <i>a</i> is a tight pair, and <i>v</i><sub>3</sub> = ${f2(v3)} &gt; <i>v</i><sub>2</sub>: digit sets whose sum sets have dimension at most <i>v</i><sub>3</sub> do it (${r.source}).`,
      slack: `${sum} &gt; <i>a</i>: a tight pair below these values does it (${r.source}).`
    }[r.build];
    text = `<b class="ok">Realizable</b> at dimension <i>a</i> = ${f2(a)}. ${why}`;
  }
  if (check.preset === 'approach') text += ' With infinitely many directions and the values <i>d</i> + (1 − <i>d</i>)/(<i>j</i> + 1), <i>d</i> = <i>a</i>/2, every finite part passes, but the gap theorem (Theorem 18) excludes the whole profile.';
  $('#check-verdict').innerHTML = text + pad;
}
function setPreset(name) {
  const p = PRESETS[name];
  check.preset = name; check.a = p.a; check.k = p.v.length;
  p.v.forEach((v, i) => { check.v[i] = v; });
  $('#check-a').value = p.a;
  buildSliders(); markPresets(); drawCheck();
}
exhibit('#fig-check', () => {
  $$('[data-preset]').forEach(b => b.addEventListener('click', () => setPreset(b.dataset.preset)));
  $$('[data-k]').forEach(b => b.addEventListener('click', () => { check.k = +b.dataset.k; check.preset = null; markPresets(); buildSliders(); drawCheck(); }));
  $('#check-a').addEventListener('input', e => { check.a = +e.target.value; check.preset = null; markPresets(); drawCheck(); });
  setPreset('halves');
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
