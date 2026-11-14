import {alphabet, addressBounds, addressAt, firstViolation, automaton, counts, spectralRadius, raster, stateFor, chronologicalMatrix, compileRome, chaosPoints, mysteryStream, createWalk, moranDimension, measureClass} from '../engine.mjs';

import {$, $$, fmt, sub, notify, createReading, reducedMotion, canHover, PAPER, BLUE, RED, OCHRE, hues as stateColors, rgb} from '../book.mjs';
import {playable} from '../exhibit.mjs';

const presets = await fetch('../presets.json').then(r => { if (!r.ok) throw Error('Cannot load presets'); return r.json(); });
const pieceColors = ['#a14c23', '#315eb4', '#874c89', '#287568', '#a03e53', '#88731d', '#246c84', '#6652a4'];

const state = {rules: ['41'], preset: 'one-rule', depth: 8, mode: 'geometry', selected: '', hover: '', grid: false, holes: false, tiles: 0, bias: 1, samples: 12000, seed: 2026, addressStep: 0, addressTarget: '123', trail: false};
let machine, data, numberCounts, lambda, d, base, chaos = [], growTimer;
// The run of chapter 7: its last steps, the maps applied so far (newest first), and the timer of the animation.
const walk = {run: null, key: null, steps: [], history: '', count: 0, timer: 0};
const canvas = $('#fractal'), ctx = canvas.getContext('2d');
const idleHint = canHover ? 'Move the pointer across the square to read addresses. Click a cell to pin it.' : 'Tap the square to read the address of a cell.';

// ---------- Painting ----------
function paintRaster(target, field, colorful = true) {
  target.width = field.side; target.height = field.side;
  const c = target.getContext('2d'), im = c.createImageData(field.side, field.side), side = field.side;
  for (let y = 0; y < side; y++) for (let x = 0; x < side; x++) {
    const i = (y * side + x) * 4, alive = field.pixels[y * side + x];
    const u = x / side, v = 1 - y / side;
    im.data[i] = alive ? (colorful ? 42 + 22 * u + 10 * v : 49) : 255;
    im.data[i + 1] = alive ? (colorful ? 78 + 32 * u + 12 * v : 94) : 254;
    im.data[i + 2] = alive ? (colorful ? 139 + 40 * u + 8 * v : 180) : 250;
    im.data[i + 3] = 255;
  }
  c.putImageData(im, 0, 0);
}
// Live states in machine order; the start state is always slot 0.
function colorSlots(m) {
  const slots = new Map();
  m.states.forEach((_, i) => { if (m.live[i]) slots.set(i, slots.size % stateColors.length); });
  return slots;
}
// Colour every cell by the state the machine is in after its first `scale` digits.
// Cells that share a state have the same allowed continuations, hence the same picture inside.
function paintTiles(target, m, depth, scale) {
  const side = 2 ** depth; target.width = target.height = side;
  const c = target.getContext('2d'), im = c.createImageData(side, side), slots = colorSlots(m);
  for (let i = 0; i < im.data.length; i += 4) { im.data[i] = 255; im.data[i + 1] = 254; im.data[i + 2] = 250; im.data[i + 3] = 255; }
  const walk = (s, level, x, y, tile) => {
    if (level === scale) tile = s;
    if (level === depth) {
      const i = ((side - 1 - y) * side + x) * 4, color = stateColors[slots.get(tile)];
      im.data[i] = color[0]; im.data[i + 1] = color[1]; im.data[i + 2] = color[2];
      return;
    }
    m.transitions[s].forEach((next, k) => { if (next >= 0 && m.live[next]) walk(next, level + 1, x * 2 + k % 2, y * 2 + Math.floor(k / 2), tile); });
  };
  if (m.live[0]) walk(0, 0, 0, 0, 0);
  c.putImageData(im, 0, 0);
}
function draw() {
  const W = canvas.width;
  ctx.globalAlpha = 1; ctx.clearRect(0, 0, W, W); ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.imageSmoothingEnabled = false;
  if (state.mode === 'chance') {
    ctx.globalAlpha = .09; ctx.drawImage(base, 0, 0, W, W); ctx.globalAlpha = 1;
    const density = new Uint16Array(512 * 512);
    chaos.forEach(([x, y]) => { const ix = Math.min(511, Math.floor(x * 512)), iy = Math.min(511, Math.floor((1 - y) * 512)); density[iy * 512 + ix]++; });
    const pc = document.createElement('canvas'); pc.width = pc.height = 512;
    const c = pc.getContext('2d'), im = c.createImageData(512, 512);
    density.forEach((n, k) => { if (!n) return; const strength = Math.min(1, .35 + Math.log1p(n) * .24); im.data[k * 4] = 49; im.data[k * 4 + 1] = 94; im.data[k * 4 + 2] = 180; im.data[k * 4 + 3] = Math.round(255 * strength); });
    c.putImageData(im, 0, 0); ctx.drawImage(pc, 0, 0, W, W);
  } else ctx.drawImage(base, 0, 0, W, W);
  if (state.grid || state.depth <= 2) {
    const n = Math.min(2 ** state.depth, 32); ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(255,254,250,.65)';
    for (let i = 1; i < n; i++) { ctx.beginPath(); ctx.moveTo(i * W / n, 0); ctx.lineTo(i * W / n, W); ctx.moveTo(0, i * W / n); ctx.lineTo(W, i * W / n); ctx.stroke(); }
  }
  // Always retain the four primary quadrants as a quiet spatial reference.
  ctx.strokeStyle = 'rgba(255,254,250,.45)'; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(W / 2, 0); ctx.lineTo(W / 2, W); ctx.moveTo(0, W / 2); ctx.lineTo(W, W / 2); ctx.stroke();
  if (state.tiles && state.mode !== 'chance') {
    const n = 2 ** Math.min(state.tiles, state.depth); ctx.strokeStyle = PAPER; ctx.lineWidth = 3;
    for (let i = 1; i < n; i++) { ctx.beginPath(); ctx.moveTo(i * W / n, 0); ctx.lineTo(i * W / n, W); ctx.moveTo(0, i * W / n); ctx.lineTo(W, i * W / n); ctx.stroke(); }
  }
  if (state.depth <= 2 && state.mode !== 'chance') {
    const n = 2 ** state.depth; ctx.font = `${state.depth === 1 ? 52 : 29}px GeistMono`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
      const word = addressAt((x + .5) / n, (y + .5) / n, state.depth), ok = !firstViolation(word, state.rules);
      ctx.fillStyle = ok ? PAPER : RED; ctx.fillText(word, (x + .5) * W / n, (n - y - .5) * W / n);
    }
  }
  if (state.holes) {
    const trace = (prefix, level) => {
      if (level > Math.min(state.depth, 5)) return;
      for (const digit of alphabet) { const word = prefix + digit; if (firstViolation(word, state.rules)) outline(word, RED, 1.5, true); else trace(word, level + 1); }
    };
    trace('', 1);
  }
  if (state.mode === 'rome') {
    const result = compileRome(state.rules);
    if (!result.error) result.words.forEach((word, i) => outline(word, pieceColors[i % pieceColors.length], 3, true, true));
  }
  // One run of the chaos game, step by step: the last points, and the cell of the newest one.
  if (state.mode === 'chance' && walk.steps.length) {
    const points = walk.steps.map(s => [s.x * W, (1 - s.y) * W]), newest = walk.steps.at(-1), word = addressAt(newest.x, newest.y, 3);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.lineJoin = 'round';
    for (let k = 1; k < points.length; k++) { ctx.globalAlpha = .1 + .55 * k / points.length; ctx.beginPath(); ctx.moveTo(...points[k - 1]); ctx.lineTo(...points[k]); ctx.stroke(); }
    ctx.globalAlpha = 1;
    for (let n = 1; n <= 3; n++) outline(word.slice(0, n), OCHRE, n === 3 ? 3 : 2, n === 3);
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(...points.at(-1), 9, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 3; ctx.stroke();
  }
  if (state.selected) {
    if (state.mode === 'address' || state.trail) for (let n = 1; n < state.selected.length; n++) outline(state.selected.slice(0, n), OCHRE, 2, false);
    outline(state.selected, firstViolation(state.selected, state.rules) ? RED : OCHRE, 4, true, true);
  }
  // The pointer, or an address in the text: show the path of nested squares that leads there.
  if (state.hover && state.hover !== state.selected) {
    for (let n = 1; n < state.hover.length; n++) outline(state.hover.slice(0, n), OCHRE, 2, false);
    outline(state.hover, firstViolation(state.hover, state.rules) ? RED : OCHRE, 3, true, true);
  }
}
function outline(word, color, width, fill = false, label = false) {
  const W = canvas.width, b = addressBounds(word), x = b.x * W, y = (1 - b.y - b.size) * W, size = b.size * W;
  ctx.strokeStyle = color; ctx.lineWidth = width; ctx.strokeRect(x + width / 2, y + width / 2, Math.max(0, size - width), Math.max(0, size - width));
  if (fill) { ctx.globalAlpha = .10; ctx.fillStyle = color; ctx.fillRect(x, y, size, size); ctx.globalAlpha = 1; }
  if (label && size > 55) {
    ctx.font = `${Math.min(27, size * .18)}px GeistMono`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
    const tw = ctx.measureText(word).width;
    ctx.fillStyle = '#fffefaf2'; ctx.fillRect(x + size / 2 - tw / 2 - 10, y + size / 2 - 20, tw + 20, 40);
    ctx.fillStyle = color; ctx.fillText(word, x + size / 2, y + size / 2);
  }
}

// ---------- The system and everything derived from it ----------
// Rules that a button in the text put on the square. Every edit by the reader makes a new list, so this stops matching.
let textRules = null;
function update() {
  machine = automaton(state.rules); numberCounts = counts(machine, 14); lambda = spectralRadius(machine); d = lambda > 0 ? Math.log2(lambda) : null;
  data = raster(machine, state.depth); base = document.createElement('canvas');
  if (state.tiles) paintTiles(base, machine, state.depth, Math.min(state.tiles, state.depth)); else paintRaster(base, data);
  const dimension = d === null ? '∅' : Math.abs(d) < 1e-8 ? '0.0000' : d.toFixed(4);
  $('#depth').value = state.depth; $('#depth-value').textContent = `${state.depth} digit${state.depth === 1 ? '' : 's'}`;
  $('#dimension').textContent = dimension;
  $('#dimension-note').textContent = d === null ? 'no infinite address is allowed' : Math.abs(d - 2) < 1e-8 ? 'the whole square' : Math.abs(d - 1) < 1e-8 ? 'the dimension of a line' : d > 1 ? 'between a line and a plane' : d < 1e-8 ? 'the count does not grow' : 'between points and a line';
  $('#surviving').textContent = fmt(data.count);
  $('#area').textContent = `${(100 * data.count / 4 ** state.depth).toFixed(2)}%`;
  $('#growth').textContent = `× ${lambda.toFixed(4)}`;
  // Mauldin and Williams: is the Hausdorff measure of the limit set, in its own dimension, finite?
  const measure = measureClass(machine); $('#measure-stat').hidden = !measure; $('#measure').textContent = measure?.finite === false ? 'infinite' : 'finite';
  $('#formula-dimension').textContent = d === null ? '∅' : d.toFixed(4);
  $('#stage-title').textContent = state.preset ? presets.find(p => p.id === state.preset)?.name : state.rules === textRules ? 'A row of lines' : 'Your own rules';
  $('#stage-detail').textContent = `depth ${state.depth} · 1 : ${2 ** state.depth}`;
  $$('.preset').forEach(b => { const active = b.dataset.preset === state.preset; b.classList.toggle('active', active); b.setAttribute('aria-pressed', active); });
  $$('.mode-tabs button').forEach(b => { b.setAttribute('aria-selected', b.dataset.mode === state.mode); b.tabIndex = b.dataset.mode === state.mode ? 0 : -1; });
  $('#show-grid').checked = state.grid; $('#show-holes').checked = state.holes;
  renderChips(); renderGraph(); renderMatrix(); renderChart(); renderMachine(); renderModeControls(); renderTileKey(); syncProse(); syncWalk();
  const obs = {'one-rule': 'One missing arrow leaves the same hole at every scale.', 'no-repeat': 'No map may follow itself. Three maps are always allowed next.', 'long-memory': 'A rule about pairs is not enough here. Some holes come from a word of three symbols.', 'two-lines': 'The y digits must alternate, so y is ⅓ or ⅔. The x digits are free.', 'rome': 'Maps 1 and 4 may follow every map. Each of their quadrants holds a copy of the whole set.', 'full': 'All four maps are allowed at every step. Nothing is missing.'};
  const memories = machine.states.filter((_, i) => machine.live[i]).length;
  $('#observation').textContent = obs[state.preset] || (state.rules === textRules ? 'After map 3 or 4, the maps 1 and 2 are forbidden. Each line has length 1, and there are infinitely many lines.' : d === null ? 'These rules leave no infinite address. The set is empty.' : `Your rules need ${memories} memory state${memories === 1 ? '' : 's'}. The square shows the set that they leave.`);
  if (state.mode === 'chance') chaos = chaosPoints(state.rules, state.samples, state.bias, state.seed);
  draw(); inspect(state.selected); updateURL();
}
// The prose answers to the current rules: addresses turn red when they are forbidden.
function syncProse() {
  $$('[data-addr]').forEach(el => {
    const word = el.dataset.addr, forbidden = !!firstViolation(word, state.rules);
    el.classList.toggle('is-forbidden', forbidden); el.classList.toggle('is-pinned', state.selected === word);
    el.title = `${word} · ${forbidden ? 'forbidden' : 'allowed'} under the current rules`;
  });
  $$('[data-act="holes"]').forEach(b => b.setAttribute('aria-pressed', state.holes));
  $$('[data-act="tiles"]').forEach(b => b.setAttribute('aria-pressed', state.tiles > 0));
  $$('[data-tiles]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.tiles) === state.tiles));
}
function renderChips() {
  const el = $('#rule-chips'); el.replaceChildren();
  if (!state.rules.length) { const label = document.createElement('span'); label.className = 'micro'; label.textContent = 'Nothing is forbidden. Every address is allowed.'; el.append(label); }
  for (const rule of state.rules) {
    const b = document.createElement('button'); b.className = 'rule-chip'; b.innerHTML = `${rule}<span>×</span>`; b.setAttribute('aria-label', `Remove forbidden word ${rule}`);
    b.addEventListener('click', () => { state.rules = state.rules.filter(w => w !== rule); state.preset = null; update(); }); el.append(b);
  }
}
// The four-node graph of allowed pairs. `at` marks the node of the map applied last, `from` the node before it.
function graphSVG(id, matrix, {romes = [], at = -1, from = -1} = {}) {
  const positions = [[51, 145], [179, 145], [51, 45], [179, 45]];
  const edge = (i, j) => {
    const [x, y] = positions[i], [tx, ty] = positions[j];
    if (i === j) { const sign = i < 2 ? 1 : -1; return `M${x - 11} ${y + sign * 13} C${x - 46} ${y + sign * 45},${x + 46} ${y + sign * 45},${x + 11} ${y + sign * 13}`; }
    const dx = tx - x, dy = ty - y, len = Math.hypot(dx, dy), ux = dx / len, uy = dy / len, bend = 14;
    return `M${x + ux * 19} ${y + uy * 19} Q${(x + tx) / 2 - uy * bend} ${(y + ty) / 2 + ux * bend} ${tx - ux * 21} ${ty - uy * 21}`;
  };
  const head = (name, colour) => `<marker id="${id}-${name}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M0 1L7 4L0 7" fill="none" stroke="${colour}" stroke-width="1.2"/></marker>`;
  let svg = `<defs>${head('arrow', '#6f85a0')}${head('arrow-red', RED)}${head('arrow-step', OCHRE)}</defs>`;
  matrix.forEach((row, i) => row.forEach((ok, j) => {
    svg += `<path d="${edge(i, j)}" fill="none" stroke="${ok ? '#6f85a0' : RED}" stroke-width="${ok ? 1.1 : 1.4}" opacity="${ok ? .8 : 1}" ${ok ? '' : 'stroke-dasharray="3 4"'} marker-end="url(#${id}-${ok ? 'arrow' : 'arrow-red'})"><title>${i + 1} → ${j + 1}: ${ok ? 'allowed' : 'forbidden'}, spatial ${j + 1}${i + 1}</title></path>`;
  }));
  if (from >= 0 && at >= 0) svg += `<path data-step="${from + 1}${at + 1}" d="${edge(from, at)}" fill="none" stroke="${OCHRE}" stroke-width="2.6" marker-end="url(#${id}-arrow-step)"/>`;
  positions.forEach(([x, y], i) => {
    const rome = romes.includes(i), here = i === at;
    svg += `<circle cx="${x}" cy="${y}" r="16" fill="${here ? OCHRE : rome ? '#f4e8d8' : '#f4f6fa'}" stroke="${here || rome ? OCHRE : '#8da0bb'}"${here ? ' data-at="' + (i + 1) + '"' : ''}/><text x="${x}" y="${y + 4}" text-anchor="middle" font-family="GeistMono, monospace" font-size="12" fill="${here ? PAPER : rome ? OCHRE : BLUE}">${i + 1}</text>`;
  });
  return svg;
}
function renderGraph() {
  const romes = state.mode === 'rome' ? compileRome(state.rules).romes || [] : [];
  $('#graph').innerHTML = graphSVG('graph', chronologicalMatrix(state.rules), {romes});
  const longer = state.rules.some(w => w.length > 2);
  $('#graph-type').textContent = longer ? 'pairs only' : 'in the order of the maps';
  $('.graph-caption').innerHTML = 'An arrow <b>i → j</b> means: apply <b>Tᵢ</b>, then <b>Tⱼ</b>. The spatial address is <b>ji</b>.' + (longer ? ' <b>Rules longer than two symbols do not fit in this graph. They are in the machine of chapter 5.</b>' : '');
}
function renderMatrix() {
  const matrix = chronologicalMatrix(state.rules), el = $('#matrix'); el.replaceChildren();
  for (const label of ['↘', '1', '2', '3', '4']) { const s = document.createElement('span'); s.textContent = label; el.append(s); }
  matrix.forEach((row, i) => {
    const label = document.createElement('span'); label.textContent = i + 1; el.append(label);
    row.forEach((ok, j) => {
      const word = `${j + 1}${i + 1}`, b = document.createElement('button'); b.textContent = ok ? '↗' : '×'; b.className = ok ? '' : 'blocked';
      b.setAttribute('aria-label', `Transition ${i + 1} to ${j + 1}, spatial ${word}: ${ok ? 'allowed' : 'forbidden'}`); b.setAttribute('aria-pressed', ok);
      b.addEventListener('click', () => {
        if (state.rules.some(w => w.length === 1 && word.includes(w))) { notify('First remove the rule with one symbol. It forbids this pair too.'); return; }
        state.rules = ok ? [...state.rules, word] : state.rules.filter(w => w !== word); state.preset = null; update();
        // The table was rebuilt; keep keyboard focus on the same edge.
        $(`#matrix button[aria-label^="Transition ${i + 1} to ${j + 1},"]`)?.focus({preventScroll: true});
      });
      el.append(b);
    });
  });
}
function renderChart() {
  const w = 580, h = 290, left = 36, right = 24, top = 18, bottom = 35, n = 10;
  const x = i => left + i * (w - left - right) / n, y = v => h - bottom - v * (h - top - bottom) / 20;
  let svg = '';
  for (let v = 0; v <= 20; v += 5) svg += `<line x1="${left}" y1="${y(v)}" x2="${w - right}" y2="${y(v)}" stroke="#d9d8d0" stroke-dasharray="3 5"/><text x="${left - 10}" y="${y(v) + 4}" text-anchor="end" fill="#55606a" font-family="GeistMono, monospace" font-size="11">${v}</text>`;
  for (let i = 0; i <= n; i += 2) svg += `<text x="${x(i)}" y="${h - 12}" text-anchor="middle" fill="#55606a" font-family="GeistMono, monospace" font-size="11">${i}</text>`;
  svg += `<path d="M${x(0)} ${y(0)} L${x(n)} ${y(20)}" fill="none" stroke="#8d969f" stroke-width="1.4" stroke-dasharray="5 5"/>`;
  if (numberCounts[0]) {
    const points = numberCounts.slice(0, n + 1).map((v, i) => [x(i), y(Math.log2(v))]);
    svg += `<defs><linearGradient id="chart-fill" x1="0" x2="0" y1="0" y2="1"><stop stop-color="${BLUE}" stop-opacity=".15"/><stop offset="1" stop-color="${BLUE}" stop-opacity="0"/></linearGradient></defs><path d="M${points.map(p => p.join(' ')).join(' L')} L${x(n)} ${y(0)} Z" fill="url(#chart-fill)"/><path d="M${points.map(p => p.join(' ')).join(' L')}" fill="none" stroke="${BLUE}" stroke-width="2.5"/>`;
    points.forEach(([px, py], i) => { if (i > 0) svg += `<circle cx="${px}" cy="${py}" r="3" fill="${BLUE}"><title>n = ${i}: ${fmt(numberCounts[i])} cells</title></circle>`; });
  }
  $('#growth-chart').innerHTML = svg;
  $('#count-strip').innerHTML = numberCounts.slice(1, 6).map((v, i) => `<div class="count-item"><small>n = ${i + 1}</small>${fmt(v)}</div>`).join('');
  $('#area-insight').innerHTML = !state.rules.length ? '<b>Dimension 2 and the full area.</b> Every cell remains: Nₙ = 4ⁿ.' : d === null ? '<b>Nothing remains.</b> These rules forbid every infinite address.' : `<b>${(data.count / 4 ** state.depth * 100).toFixed(2)}% of the square remains at depth ${state.depth}.</b> ${lambda < 4 - 1e-8 ? 'This share falls toward zero as the depth grows, although the picture looks almost full.' : 'The count grows as fast as for the full square.'}`;
}
function renderMachine() {
  const slots = colorSlots(machine);
  const swatch = i => slots.has(i) ? `<i class="state-swatch" style="background:${rgb(stateColors[slots.get(i)])}"></i>` : '';
  $('#state-count').textContent = `${machine.states.length} states`;
  $('#automaton-table').innerHTML = `<table><thead><tr><th scope="col">state</th>${alphabet.map(s => `<th scope="col">+ ${s}</th>`).join('')}</tr></thead><tbody>${machine.states.map((s, i) => `<tr><th scope="row">${swatch(i)}${s || '∅'}</th>${machine.transitions[i].map(j => `<td>${j < 0 || !machine.live[j] ? '×' : machine.states[j] || '∅'}</td>`).join('')}</tr>`).join('')}</tbody></table>`;
}
function renderTileKey() {
  const el = $('#tile-key'); el.hidden = !state.tiles || state.mode === 'chance' || !machine.live[0];
  if (el.hidden) return;
  const slots = colorSlots(machine);
  el.innerHTML = `<span>Coloured by what a cell remembers after ${state.tiles} digit${state.tiles === 1 ? '' : 's'}:</span>` + [...slots].map(([i, slot]) => `<span><i style="background:${rgb(stateColors[slot])}"></i>${machine.states[i] ? `<b>${machine.states[i]}</b>` : 'nothing (a copy of the whole set)'}</span>`).join('');
}
function inspect(word) {
  if (!word) {
    $('#address-label').textContent = state.mode === 'chance' ? `${fmt(chaos.length)} points · density is not shape` : 'Every blue cell is an allowed address.';
    $('#address-reason').textContent = state.mode === 'chance' ? 'The pale shape is the allowed set. An empty place may only be rare.' : idleHint;
    $('#address-dot').style.background = 'var(--blue)'; return;
  }
  const violation = firstViolation(word, state.rules), s = stateFor(machine, word), alive = s >= 0 && machine.live[s];
  $('#address-label').textContent = `${word} · ${violation ? 'forbidden' : alive ? 'allowed' : 'cannot continue for ever'}`;
  $('#address-dot').style.background = alive ? 'var(--blue)' : 'var(--red)';
  const b = addressBounds(word);
  $('#address-reason').textContent = violation ? `Digits ${violation.start + 1} to ${violation.end} are the forbidden word ${violation.rule}. The inside of this cell is removed.` : !alive ? 'This address contains no forbidden word yet. But every way to continue it reaches one.' : `Lower-left corner (${b.x.toFixed(5)}, ${b.y.toFixed(5)}), side 1/${2 ** word.length}. This address can continue for ever.`;
}

// ---------- Views of the plate ----------
function selectPreset(id) {
  const p = presets.find(p => p.id === id); if (!p) return;
  stopGrowth(); stopWalk(); state.preset = id; state.rules = [...p.forbidden]; state.selected = ''; state.addressStep = 0;
  if (state.mode === 'rome' && id !== 'rome') state.mode = 'geometry';
  update();
}
function setMode(mode) {
  stopGrowth(); stopWalk(); state.mode = mode; state.selected = '';
  if (mode === 'address') { state.addressStep = 0; state.addressTarget = $('#address-input').value.match(/^[1-4]{1,9}$/)?.[0] || '123'; }
  if (mode === 'rome') { state.preset = 'rome'; state.rules = [...presets.find(p => p.id === 'rome').forbidden]; }
  update();
}
function renderModeControls() {
  // A slider that is still running by its play button stops before the controls are rebuilt.
  $('#bias')?.dispatchEvent(new Event('pointerdown'));
  const el = $('#mode-controls'); el.replaceChildren();
  if (state.mode === 'address') {
    el.innerHTML = `<div class="control-heading"><span>The maps are applied from right to left</span><span id="address-step-count"></span></div><div class="address-run"><div id="address-tape" class="address-tape">∅</div><p id="address-step-explanation">Start with any point. Each map puts its symbol at the front.</p><button id="address-step" class="primary-button">Apply T${sub([...state.addressTarget].reverse()[0])} →</button></div>`;
    $('#address-step').addEventListener('click', stepAddress); syncAddressStep();
  } else if (state.mode === 'chance') {
    el.innerHTML = `<div class="control-heading"><label for="bias">Favour map 4</label><output id="bias-value">${state.bias}× weight</output></div><input id="bias" type="range" min="1" max="30" value="${state.bias}" data-play="6"><div class="control-line"><p><span id="sample-number">${fmt(state.samples)}</span> points · seed ${state.seed}</p><button id="more-points" class="subtle-button">+ 20,000 points</button><button id="new-sample" class="subtle-button">New sample ↻</button></div>`;
    $('#bias').addEventListener('input', e => { const bias = Math.round(Number(e.target.value)); if (bias === state.bias) return; state.bias = bias; $('#bias-value').textContent = `${state.bias}× weight`; chaos = chaosPoints(state.rules, state.samples, state.bias, state.seed); draw(); inspect(''); });
    playable(el);
    $('#more-points').addEventListener('click', () => { if (state.samples >= 200000) { notify('The limit of 200,000 points is reached. Press “New sample” for other points.'); return; } state.samples = Math.min(200000, state.samples + 20000); update(); });
    $('#new-sample').addEventListener('click', () => { state.seed++; update(); });
  } else if (state.mode === 'rome') {
    const result = compileRome(state.rules);
    // why the construction of chapter 6 does not apply to the rules on the square
    const reason = !result.error ? '' : /pairs/.test(result.error) ? 'This construction needs forbidden words of exactly two symbols.' : !result.romes.length ? 'No node is a Rome here: no map may follow every map. The construction cannot start.' : /reached/.test(result.error) ? 'Some node cannot be reached from a Rome, so the construction would miss a part of the set.' : 'A loop runs through nodes that are not Romes. The list of composite maps would never end.';
    el.innerHTML = result.error ? `<p>${reason}</p>` : `<div class="control-heading"><span>Romes: ${result.romes.map(r => r + 1).join(' & ')}</span><span>${result.words.length} composite maps</span></div><p>Each outlined piece is a smaller copy of the whole set. Its address names its composite map.</p>`;
  }
}
function syncAddressStep() {
  const n = state.addressStep, target = state.addressTarget;
  $('#address-step-count').textContent = `${n} / ${target.length}`;
  $('#address-tape').textContent = n ? target.slice(target.length - n) : '∅';
  $('#address-step').textContent = n === target.length ? '↺ Start again' : `Apply T${sub(target[target.length - n - 1])} →`;
  $('#address-step-explanation').textContent = n ? `T${sub(target[target.length - n])} is applied. Its symbol goes at the front.` : 'Start with any point. Each map puts its symbol at the front.';
}
function stepAddress() {
  state.addressStep = state.addressStep === state.addressTarget.length ? 0 : state.addressStep + 1;
  state.selected = state.addressStep ? state.addressTarget.slice(-state.addressStep) : ''; syncAddressStep(); draw(); inspect(state.selected); syncProse();
}
function locateAddress() {
  const word = $('#address-input').value.trim();
  if (!/^[1-4]{1,9}$/.test(word)) { $('#address-feedback').textContent = 'Use 1 to 9 digits, each from 1 to 4.'; $('#address-input').setAttribute('aria-invalid', 'true'); return; }
  $('#address-input').removeAttribute('aria-invalid'); $('#address-feedback').textContent = 'Both readings lead to the same cell.';
  const b = addressBounds(word);
  $('#spatial-reading').textContent = [...word].join(' → '); $('#temporal-reading').textContent = [...word].reverse().map(c => `T${sub(c)}`).join(' → '); $('#coordinate-reading').textContent = `(${b.x.toFixed(5)}, ${b.y.toFixed(5)})`;
  stopGrowth(); state.mode = 'address'; state.addressTarget = word; state.addressStep = word.length; state.selected = word; update();
}
function stopGrowth() { clearInterval(growTimer); growTimer = null; $('#grow').textContent = '▷ Grow the fractal'; }
function grow() {
  if (growTimer) { stopGrowth(); return; }
  state.depth = 1; update(); $('#grow').textContent = 'Ⅱ Pause';
  growTimer = setInterval(() => { if (state.depth >= 9) { stopGrowth(); return; } state.depth++; update(); $('#grow').textContent = 'Ⅱ Pause'; }, reducedMotion ? 1500 : 850);
}
function setTiles(scale) { state.tiles = scale; update(); }

// ---------- The text drives the plate ----------
// Each .step carries a scene. Reading into a step shows its scene; inside a step the reader is free.
// "keep" scenes (the lab, the film) leave the square alone and give back whatever world was built there.
function applyScene(scene) {
  stopGrowth(); stopWalk();
  // The example of chapter 4 stays while chapter 4 is the passage being read. On a phone the page can shift under
  // the reader when the figures change, and the scene of the same chapter then arrives a second time.
  const example = state.rules === textRules && $('#counting .step').classList.contains('is-active') ? textRules : null;
  const p = presets.find(p => p.id === scene.preset);
  Object.assign(state, {preset: p.id, rules: [...p.forbidden], depth: scene.depth, mode: scene.mode || 'geometry', grid: !!scene.grid, holes: false, tiles: 0, selected: '', hover: '', trail: false, addressStep: 0, addressTarget: '123'});
  if (example) Object.assign(state, {preset: null, rules: example});
  update();
}
const reading = () => createReading({
  apply: applyScene,
  capture: () => ({rules: [...state.rules], preset: state.preset, depth: state.depth, mode: state.mode, tiles: state.tiles, grid: state.grid, holes: state.holes}),
  restore: world => { stopGrowth(); Object.assign(state, world, {selected: '', hover: ''}); update(); },
  // Rules that match no preset are the reader's own, and scrolling never throws them away.
  isOwn: () => state.preset === null && state.rules !== textRules,
  keep: scene => { if (scene.mode && state.mode !== scene.mode) setMode(scene.mode); },
  quiet: restored
});

// Addresses in the text are places on the square.
function showHover(word) { if (state.hover === word) return; state.hover = word; draw(); inspect(word || state.selected); }
$$('[data-addr]').forEach(el => {
  const word = el.dataset.addr;
  el.addEventListener('pointerenter', () => showHover(word)); el.addEventListener('focus', () => showHover(word));
  el.addEventListener('pointerleave', () => showHover('')); el.addEventListener('blur', () => showHover(''));
  el.addEventListener('click', () => { state.selected = state.selected === word ? '' : word; state.hover = ''; state.trail = false; draw(); inspect(state.selected); syncProse(); });
});
const acts = {
  grow,
  // Two parts of the graph with the same growth, and a path from one to the other: infinite measure.
  // The text put these rules on the square, so they do not count as the reader's own.
  chain: () => { stopGrowth(); stopWalk(); state.rules = textRules = ['31', '32', '41', '42']; state.preset = null; state.selected = ''; update(); },
  unchain: () => selectPreset('one-rule'),
  holes: () => { state.holes = !state.holes; update(); },
  tiles: () => setTiles(state.tiles ? 0 : 1),
  'tiles-deeper': () => setTiles(state.tiles >= 3 ? 1 : state.tiles + 1)
};
$$('[data-act]').forEach(b => b.addEventListener('click', () => acts[b.dataset.act]()));
$$('[data-tiles]').forEach(b => b.addEventListener('click', () => setTiles(Number(b.dataset.tiles))));

// ---------- Presets and the Rome pieces ----------
function makePresets() {
  for (const p of presets) {
    const button = document.createElement('button'); button.className = 'preset'; button.dataset.preset = p.id;
    const thumb = document.createElement('canvas'); thumb.className = 'preset-thumb'; thumb.setAttribute('aria-hidden', 'true');
    paintRaster(thumb, raster(automaton(p.forbidden), p.id === 'two-lines' ? 5 : 6));
    const label = document.createElement('span'); label.innerHTML = `<span class="preset-name">${p.name}</span><small>${p.subtitle}</small>`;
    button.append(thumb, label); button.addEventListener('click', () => selectPreset(p.id)); $('#presets').append(button);
  }
}
function makeRomeCopies() {
  const p = presets.find(p => p.id === 'rome'), field = raster(automaton(p.forbidden), 6), result = compileRome(p.forbidden);
  for (const word of result.words) {
    const b = document.createElement('button'); b.className = 'rome-copy'; b.setAttribute('aria-label', `Inspect composite map ${word}, scale 1/${2 ** word.length}`);
    const c = document.createElement('canvas'); paintRaster(c, field);
    const label = document.createElement('span'); label.innerHTML = `${word}<small>1/${2 ** word.length}</small>`;
    b.append(c, label);
    b.addEventListener('click', () => { setMode('rome'); state.selected = word; draw(); inspect(word); });
    b.addEventListener('pointerenter', () => showHover(word)); b.addEventListener('pointerleave', () => showHover(''));
    $('#rome-copies').append(b);
  }
  // The eight pieces do not overlap, so Moran's equation for their ratios gives the dimension again.
  $('#rome-moran').textContent = moranDimension(result.words).toFixed(4);
}

// ---------- Controls and accessible alternatives to direct canvas interaction ----------
function updateURL() {
  const params = new URLSearchParams({rules: state.rules.join(','), depth: state.depth, mode: state.mode});
  history.replaceState(null, '', `${location.pathname}${location.search}#${params}`);
}
$('#rule-form').addEventListener('submit', e => {
  e.preventDefault(); const input = $('#rule-input'), rule = input.value.trim();
  if (!/^[1-4]{1,6}$/.test(rule)) { $('#rule-error').textContent = 'Use 1 to 6 digits, each from 1 to 4.'; return; }
  if (state.rules.length >= 32) { $('#rule-error').textContent = 'This page takes at most 32 forbidden words.'; return; }
  $('#rule-error').textContent = '';
  if (!state.rules.includes(rule)) { state.rules.push(rule); state.preset = null; state.selected = ''; update(); }
  input.value = ''; input.focus();
});
$('#depth').addEventListener('input', e => { stopGrowth(); state.depth = Number(e.target.value); state.selected = ''; update(); });
$('#show-grid').addEventListener('change', e => { state.grid = e.target.checked; draw(); });
$('#show-holes').addEventListener('change', e => { state.holes = e.target.checked; update(); });
$('#reset').addEventListener('click', () => { Object.assign(state, {bias: 1, samples: 12000, seed: 2026, depth: 8, mode: 'geometry', grid: false, holes: false, tiles: 0}); selectPreset(state.preset || 'one-rule'); });
$$('.mode-tabs button').forEach(b => {
  b.addEventListener('click', () => setMode(b.dataset.mode));
  b.addEventListener('keydown', e => {
    if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(e.key)) return; e.preventDefault();
    const tabs = $$('.mode-tabs button'), i = tabs.indexOf(b), next = e.key === 'Home' ? 0 : e.key === 'End' ? tabs.length - 1 : (i + (e.key === 'ArrowRight' ? 1 : -1) + tabs.length) % tabs.length;
    tabs[next].click(); tabs[next].focus();
  });
});
const wordAt = e => { const r = canvas.getBoundingClientRect(); return addressAt((e.clientX - r.left) / r.width, 1 - (e.clientY - r.top) / r.height, state.depth); };
canvas.addEventListener('click', e => { state.selected = wordAt(e); state.hover = ''; state.trail = false; draw(); inspect(state.selected); syncProse(); });
canvas.addEventListener('pointermove', e => { if (e.pointerType !== 'touch') showHover(wordAt(e)); });
canvas.addEventListener('pointerleave', () => showHover(''));
// The arrow keys move the marked cell, one cell at a time, or eight with Shift.
const moves = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]};
canvas.addEventListener('keydown', e => {
  if (moves[e.key]) {
    e.preventDefault();
    const n = 2 ** state.depth, jump = e.shiftKey ? 8 : 1, here = state.selected.length === state.depth ? addressBounds(state.selected) : null;
    // with no marked cell of this depth, start beside the centre
    const cx = Math.max(0, Math.min(n - 1, here ? Math.round(here.x * n) + moves[e.key][0] * jump : n / 2)), cy = Math.max(0, Math.min(n - 1, here ? Math.round(here.y * n) + moves[e.key][1] * jump : n / 2));
    state.selected = addressAt((cx + .5) / n, (cy + .5) / n, state.depth); state.hover = ''; state.trail = true; draw(); inspect(state.selected); syncProse();
  }
  if (e.key === 'Escape') { state.selected = ''; state.trail = false; draw(); inspect(''); syncProse(); }
  if (e.key === 'Enter') { $('#address-input').focus(); $('#address-input').scrollIntoView({block: 'center'}); }
});
$('#grow').addEventListener('click', grow);
$('#inspect-address').addEventListener('click', locateAddress);
$('#address-input').addEventListener('keydown', e => { if (e.key === 'Enter') locateAddress(); });
$('#export').addEventListener('click', () => {
  const out = document.createElement('canvas'); out.width = 1280; out.height = 1420;
  const c = out.getContext('2d'); c.fillStyle = '#faf9f6'; c.fillRect(0, 0, 1280, 1420); c.drawImage(canvas, 80, 100, 1120, 1120);
  c.fillStyle = BLUE; c.font = '22px GeistMono'; c.fillText('IFS WITH MEMORY / SELF-SIMILARITY', 80, 60);
  c.font = '19px GeistMono'; c.fillText(`Forbidden: ${state.rules.join(', ') || 'none'}   |   depth ${state.depth}   |   D ${d === null ? 'empty' : d.toFixed(6)}`, 80, 1280);
  c.fillStyle = '#56616a'; c.font = '17px Geist'; c.fillText(state.mode === 'chance' ? `Random run: ${fmt(state.samples)} points, weight ${state.bias} for map 4, seed ${state.seed}` : 'The cells that remain at this depth', 80, 1320);
  const a = document.createElement('a'); a.download = `memory-${state.rules.join('-') || 'full'}-n${state.depth}.png`; a.href = out.toDataURL('image/png'); a.click();
  notify('Image saved with its rules and dimension.');
});

// ---------- One run of the chaos game, step by step ----------
// The figure in chapter 7 and the square show the same run: a token on the graph and a point on the square.
// (The object itself is declared near the top, because drawing reads it.)
const WALK_BATCH = 40;
function stopWalk() { clearInterval(walk.timer); walk.timer = 0; $('#walk-run').textContent = `▷ Walk ${WALK_BATCH} steps`; $('#walk-run').setAttribute('aria-pressed', 'false'); $('#walk-text').setAttribute('aria-live', 'polite'); }
function resetWalk() { stopWalk(); Object.assign(walk, {run: createWalk(state.rules, 5), key: state.rules.join(), steps: [], history: '', count: 0}); }
function walkOnce() {
  const step = walk.run.step(state.bias); if (!step) return false;
  walk.steps.push(step); if (walk.steps.length > 8) walk.steps.shift();
  walk.history = (step.map + walk.history).slice(0, 240); walk.count++;
  return true;
}
function renderWalk() {
  const last = walk.steps.at(-1), before = walk.steps.at(-2), list = maps => maps.length > 1 ? `${maps.slice(0, -1).join(', ')} or ${maps.at(-1)}` : String(maps[0]);
  $('#walk-graph').innerHTML = graphSVG('walk', chronologicalMatrix(state.rules), {at: last ? last.map - 1 : -1, from: before ? before.map - 1 : -1});
  $('#walk-count').textContent = walk.count ? `step ${fmt(walk.count)}` : 'no step yet';
  $('#walk-tape').innerHTML = walk.count ? `<b>${walk.history[0]}</b>${walk.history.slice(1, 9)}${walk.history.length > 9 ? '…' : ''}` : '∅';
  $('#walk').dataset.history = walk.history;
  const missing = last ? alphabet.filter(m => !last.next.includes(Number(m))) : [];
  $('#walk-text').textContent = !walk.run.next.length && !last ? 'These rules allow no run: the set is empty.'
    : !last ? 'Press Step. The run chooses one allowed map, and the point jumps into the quadrant of that map.'
    : `Map ${last.map} is applied${before ? ` after map ${before.map}` : ''}. The point is now in quadrant ${last.map}. Next the run may apply map ${list(last.next)}.${missing.length === 1 ? ` Map ${missing[0]} is forbidden here.` : missing.length ? ` Maps ${missing.slice(0, -1).join(', ')} and ${missing.at(-1)} are forbidden here.` : ''}`;
}
// New rules start a new run.
function syncWalk() { if (walk.key !== state.rules.join() || !walk.run) resetWalk(); renderWalk(); }
const showWalk = () => { if (state.mode !== 'chance') setMode('chance'); };
$('#walk-step').addEventListener('click', () => { stopWalk(); showWalk(); walkOnce(); renderWalk(); draw(); });
$('#walk-run').addEventListener('click', () => {
  if (walk.timer) return stopWalk();
  showWalk();
  if (reducedMotion) { for (let k = 0; k < WALK_BATCH && walkOnce(); k++); renderWalk(); draw(); return; }
  // While the run moves by itself, a screen reader hears only where it stops.
  let left = WALK_BATCH; $('#walk-run').textContent = 'Ⅱ Pause'; $('#walk-run').setAttribute('aria-pressed', 'true'); $('#walk-text').setAttribute('aria-live', 'off');
  walk.timer = setInterval(() => { if (!walkOnce() || --left <= 0) stopWalk(); renderWalk(); draw(); }, 170);
});
$('#walk-reset').addEventListener('click', () => { resetWalk(); renderWalk(); draw(); });

// Restore reproducible local links, validating all user-controlled values.
function restoreURL() {
  try {
    const p = new URLSearchParams(location.hash.slice(1));
    if (!p.has('rules')) return false;
    const r = p.get('rules').split(',').filter(Boolean);
    if (r.length <= 32 && r.every(w => /^[1-4]{1,6}$/.test(w))) { state.rules = [...new Set(r)]; state.preset = presets.find(p => [...p.forbidden].sort().join(',') === [...state.rules].sort().join(','))?.id || null; }
    if (p.has('depth') && Number.isInteger(Number(p.get('depth')))) state.depth = Math.min(9, Math.max(1, Number(p.get('depth'))));
    if (['geometry', 'address', 'chance', 'rome'].includes(p.get('mode'))) state.mode = p.get('mode');
    if (state.mode === 'rome' && state.preset !== 'rome') state.mode = 'geometry';
    return true;
  } catch { return false; }
}
const restored = restoreURL();
window.addEventListener('hashchange', () => { if (new URLSearchParams(location.hash.slice(1)).has('rules')) { stopGrowth(); state.selected = ''; restoreURL(); update(); } });
makePresets(); makeRomeCopies(); update();
// A link that carries rules opens on exactly that world; otherwise the passage in view sets the scene.
reading();
document.documentElement.dataset.ready = 'true';

// ---------- The hole detective ----------
const mystery = {stream: 0, count: 400, reveal: false, result: null};
const streamKinds = ['rare', 'forbidden', 'independent'];
function renderMystery() {
  mystery.result = mysteryStream(streamKinds[mystery.stream], mystery.count);
  const c = $('#detective-canvas').getContext('2d'), W = 384;
  c.fillStyle = PAPER; c.fillRect(0, 0, W, W);
  c.fillStyle = BLUE; c.globalAlpha = .85;
  for (const [x, y] of mystery.result.points) c.fillRect(x * W, (1 - y) * W, 1.4, 1.4);
  c.globalAlpha = 1;
  const b = addressBounds('41'); c.strokeStyle = RED; c.lineWidth = 1.5; c.strokeRect(b.x * W, (1 - b.y - b.size) * W, b.size * W, b.size * W);
  c.fillStyle = PAPER; c.fillRect(b.x * W + 5, (1 - b.y - b.size) * W + 5, 30, 22); c.fillStyle = RED; c.font = '14px GeistMono'; c.fillText('41', b.x * W + 10, (1 - b.y - b.size) * W + 21);
  $('#evidence-samples').textContent = fmt(mystery.count);
  $('#evidence-pair').textContent = fmt(mystery.result.pairs[12]);
  $('#evidence-caption').textContent = mystery.result.pairs[12] ? 'One point in the cell is enough: 41 is possible.' : 'An empty cell is not yet a forbidden word.';
  $('#more-evidence').disabled = mystery.count >= 200000;
  $('#more-evidence').textContent = mystery.count >= 200000 ? '200,000 points' : mystery.count === 40000 ? '+ 160,000 points →' : '10× more points →';
  $$('.detective-streams button').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.stream) === mystery.stream));
  $('#generator-reveal').hidden = !mystery.reveal;
  const explanations = {rare: 'Rare, but allowed. After map 1, map 4 has weight 0.003 and each other map has weight 1. Every step stays possible, so the points can reach the whole square: D = 2. A small chance can look like a hole.', forbidden: 'Forbidden. Map 4 never comes directly after map 1, so the spatial word 41 never occurs. The limit set has D = log₂(2 + √3) ≈ 1.9000. You know this from the rule of the process. The empty cell alone could not tell you.', independent: 'Independent and equal. Every map has chance ¼ at each step, whatever came before. The points can reach the whole square: D = 2. The spatial word 41 has chance 1/16.'};
  $('#generator-reveal').textContent = explanations[streamKinds[mystery.stream]];
}
$$('.detective-streams button').forEach(b => b.addEventListener('click', () => { mystery.stream = Number(b.dataset.stream); mystery.count = 400; mystery.reveal = false; $('#detective-feedback').textContent = 'A new stream. What do its points show?'; renderMystery(); }));
$('#more-evidence').addEventListener('click', () => { mystery.count = Math.min(200000, mystery.count * 10); $('#detective-feedback').textContent = 'There are more points now. Does your answer change?'; renderMystery(); });
$('#reveal-generator').addEventListener('click', () => { mystery.reveal = !mystery.reveal; renderMystery(); });
$$('.detective-answers button').forEach(b => b.addEventListener('click', () => {
  const seen = mystery.result.pairs[12] > 0, answer = b.dataset.answer;
  $('#detective-feedback').textContent = answer === 'impossible' ? (seen ? 'No. A point has landed in cell 41, so 41 is possible.' : 'An empty cell cannot prove that 41 is impossible. A very rare step gives the same picture.') : answer === 'possible' ? (seen ? 'Exactly. One point in cell 41 proves that 41 is not forbidden.' : 'It may be possible, but these points do not show it. The answer that they support is “Not enough evidence”.') : seen ? 'There is enough evidence now: 41 has occurred, so it is possible. Its exact chance is still unknown.' : 'Exactly. A forbidden step and a rare step both fit an empty cell.';
}));
renderMystery();
