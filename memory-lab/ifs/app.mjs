import {$, $$, fmt, sub, notify, createReading, canHover, reducedMotion, PAPER, OCHRE, hues, rgb} from '../book.mjs';
import {playable} from '../exhibit.mjs';
import {apply, det, ratio, isSimilarity, fixedPoint, contractionRatio, isContractive, similarityDimension, chaosGame, frame as frameOf, pieces, compositeOf, maxDepth, addressAt, perturbationBound} from './engine.mjs';
import {presets, cornerDust} from './presets.mjs';

const INK = '#20262a', MUTED = '#55606a';
const clone = maps => maps.map(m => [...m]);
const pointSteps = [1, 2, 3, 5, 8, 12, 24, 50, 100, 300, 1000, 3000, 10000, 30000, 60000, 100000, 200000];
// Seed sets B₀ in frame coordinates, counter-clockwise. The point seed has no outline.
const seeds = {
  square: [[0, 0], [1, 0], [1, 1], [0, 1]],
  disc: Array.from({length: 28}, (_, k) => [.5 + .5 * Math.cos(k * Math.PI / 14), .5 + .5 * Math.sin(k * Math.PI / 14)]),
  letter: [[.2, .05], [.42, .05], [.42, .42], [.72, .42], [.72, .6], [.42, .6], [.42, .77], [.82, .77], [.82, .95], [.2, .95]],
  point: null
};
const seedNames = {square: 'Square', disc: 'Disc', letter: 'Letter', point: 'Point'};
const firstStart = [.3, .86];

const state = {maps: clone(presets.find(p => p.id === 'gasket').maps), preset: 'gasket', title: '', mode: 'chaos', depth: 6, points: 60000, seed: 'square', colour: false, blueprint: false, fixed: false, start: [...firstStart], rng: 2026, selected: '', hover: '', build: null};
let box, view, deepest, dimension, r, contractive;
const canvas = $('#fractal'), ctx = canvas.getContext('2d'), W = canvas.width;

// ---------- The fern in the wind ----------
// Map 2 of Barnsley's fern is a turn by about −2.7° with a scaling by about 0.851. The slider of chapter 7
// changes the turn and keeps the scaling. The frame of the classic fern is kept, so that the fern moves
// and the picture does not.
const fern = presets.find(p => p.id === 'fern'), fernFrame = frameOf(fern.maps);
const fernScale = Math.hypot(fern.maps[1][0], fern.maps[1][2]), fernTurn = Math.atan2(fern.maps[1][2], fern.maps[1][0]) * 180 / Math.PI;
const fernTitle = 'Barnsley fern, map 2 turned';
const turnedFern = degrees => {
  const maps = clone(fern.maps), t = degrees * Math.PI / 180, c = fernScale * Math.cos(t), k = fernScale * Math.sin(t);
  maps[1] = [c, -k, k, c, fern.maps[1][4], fern.maps[1][5]]; return maps;
};
const isTurnedFern = () => state.preset === null && state.title.startsWith(fernTitle);

// ---------- Animations ----------
// One animation runs at a time. Every change that the reader makes goes through update(), which stops it.
let playing = 0;
const stopPlay = () => { clearTimeout(playing); playing = 0; };

// ---------- Numbers as text ----------
const trim = (v, digits = 4) => String(+v.toFixed(digits));
const small = v => v < 1e-6 ? '< 10⁻⁶' : v < .001 ? v.toExponential(1).replace('e-', ' × 10⁻').replace(/⁻(\d+)$/, (_, e) => '⁻' + [...e].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join('')) : trim(v, 4);
const nice = v => { // 2 → "2", 1.4142 → "√2", ⅓ stays a decimal
  if (Math.abs(v - Math.round(v)) < 1e-6) return String(Math.round(v));
  if (Math.abs(v * v - Math.round(v * v)) < 1e-6) return `√${Math.round(v * v)}`;
  return trim(v, 3);
};
const fraction = v => { // ratios as the reader writes them
  for (const [text, value] of [['1/2', .5], ['1/3', 1 / 3], ['1/4', .25], ['2/3', 2 / 3], ['1/√2', Math.SQRT1_2]]) if (Math.abs(v - value) < 1e-6) return text;
  return trim(v, 3);
};
const name = i => `T${sub(i + 1)}`;
// A similarity scales all distances alike. A map with determinant 0 flattens the plane onto a line or a point.
const kindOf = m => isSimilarity(m) ? 'a similarity' : Math.abs(det(m)) < 1e-12 ? 'affine: it flattens the plane' : 'affine';
const point = p => `(${trim(p[0], 3)}, ${trim(p[1], 3)})`;

// ---------- Coordinates ----------
const toPx = ([x, y]) => [(x - view.x) / view.size * W, (1 - (y - view.y) / view.size) * W];
const fromPx = (px, py) => [view.x + px / W * view.size, view.y + (1 - py / W) * view.size];
const inFrame = ([u, v]) => [box.x + u * box.size, box.y + v * box.size];
const corners = () => seeds.square.map(inFrame);

// ---------- Painting ----------
function drawIterate() {
  const list = pieces(state.maps, state.depth), shape = seeds[state.seed]?.map(inFrame), centre = inFrame([.5, .5]);
  const scale = box.size * W / view.size, dot = Math.max(2, 11 / 1.55 ** state.depth);
  const slots = state.colour && state.depth > 0 ? state.maps.length : 1;
  for (let slot = 0; slot < slots; slot++) {
    // Polygons and tiny pieces go in separate paths: their windings differ and must not cancel.
    const outlines = new Path2D(), specks = new Path2D();
    for (const piece of list) {
      if (slots > 1 && Number(piece.word[0]) - 1 !== slot) continue;
      const m = piece.map, size = ratio(m) * scale;
      if (!shape || size < 2) { const [x, y] = toPx(apply(m, centre)), s = shape ? Math.max(1.3, size) : dot; specks.rect(x - s / 2, y - s / 2, s, s); continue; }
      const pts = shape.map(p => toPx(apply(m, p))); if (det(m) < 0) pts.reverse();
      outlines.moveTo(pts[0][0], pts[0][1]); for (let k = 1; k < pts.length; k++) outlines.lineTo(pts[k][0], pts[k][1]); outlines.closePath();
    }
    ctx.fillStyle = rgb(hues[slot % hues.length]); ctx.fill(outlines); ctx.fill(specks);
  }
  // Small systems carry their addresses on the picture.
  if (state.depth >= 1 && state.depth <= 3 && list.length <= 64 && (state.seed === 'square' || state.seed === 'disc')) {
    ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillStyle = PAPER;
    for (const piece of list) {
      const size = ratio(piece.map) * scale; if (size < 60) continue;
      ctx.font = `${Math.min(40, size * .22)}px GeistMono`; const [x, y] = toPx(apply(piece.map, centre)); ctx.fillText(piece.word, x, y);
    }
  }
}
function drawChaos() {
  const n = state.points, start = inFrame(state.start), game = chaosGame(state.maps, n, {start, seed: state.rng});
  const colourOf = k => rgb(hues[state.colour ? game.last[k] % hues.length : 0]);
  if (n > 10000) {
    // Dense orbits are accumulated per pixel; a pixel keeps the colour of the last map that reached it.
    const count = new Uint16Array(W * W), who = new Uint8Array(W * W);
    for (let k = 0; k < n; k++) {
      const [px, py] = toPx([game.points[2 * k], game.points[2 * k + 1]]), x = Math.floor(px), y = Math.floor(py);
      if (x < 0 || x >= W - 1 || y < 0 || y >= W - 1) continue;
      // The canvas is shown at about half its resolution, so each point marks a 2 × 2 block.
      for (const i of [y * W + x, y * W + x + 1, (y + 1) * W + x, (y + 1) * W + x + 1]) { count[i]++; who[i] = game.last[k]; }
    }
    const layer = document.createElement('canvas'); layer.width = layer.height = W;
    const c = layer.getContext('2d'), im = c.createImageData(W, W);
    for (let i = 0; i < count.length; i++) {
      if (!count[i]) continue;
      const hue = hues[state.colour ? who[i] % hues.length : 0];
      im.data[4 * i] = hue[0]; im.data[4 * i + 1] = hue[1]; im.data[4 * i + 2] = hue[2]; im.data[4 * i + 3] = Math.round(255 * Math.min(1, .5 + Math.log1p(count[i]) * .25));
    }
    c.putImageData(im, 0, 0); ctx.drawImage(layer, 0, 0);
  } else {
    const trail = n <= 60, s = trail ? 0 : n <= 1000 ? 3.4 : 2.2;
    if (trail) {
      // A short orbit is drawn as a path, so each application of a map is one visible hop.
      ctx.strokeStyle = 'rgba(85,96,106,.5)'; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(...toPx(start));
      for (let k = 0; k < n; k++) ctx.lineTo(...toPx([game.points[2 * k], game.points[2 * k + 1]]));
      ctx.stroke();
    }
    for (let k = 0; k < n; k++) {
      const [x, y] = toPx([game.points[2 * k], game.points[2 * k + 1]]); ctx.fillStyle = colourOf(k);
      if (trail) { ctx.beginPath(); ctx.arc(x, y, 9, 0, 2 * Math.PI); ctx.fill(); } else ctx.fillRect(x - s / 2, y - s / 2, s, s);
    }
  }
  const [x, y] = toPx(start);
  ctx.strokeStyle = OCHRE; ctx.lineWidth = 3; ctx.beginPath(); ctx.arc(x, y, 13, 0, 2 * Math.PI); ctx.stroke();
  label('x₀', x + 40, y - 24, OCHRE, 30);
}
function label(text, x, y, colour, size = 30) {
  ctx.font = `${size}px GeistMono`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  const w = ctx.measureText(text).width;
  ctx.fillStyle = '#fffefaf0'; ctx.fillRect(x - w / 2 - 8, y - size * .72, w + 16, size * 1.44);
  ctx.fillStyle = colour; ctx.fillText(text, x, y);
}
function trace(points) { ctx.beginPath(); points.forEach(([x, y], k) => k ? ctx.lineTo(x, y) : ctx.moveTo(x, y)); ctx.closePath(); }
// The image of the frame under the composite named by `word`.
function outline(word, colour, width, fill = false, tag = false) {
  const m = compositeOf(state.maps, word), pts = corners().map(p => toPx(apply(m, p)));
  trace(pts); ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.stroke();
  if (fill) { ctx.globalAlpha = .1; ctx.fillStyle = colour; ctx.fill(); ctx.globalAlpha = 1; }
  if (tag && ratio(m) * box.size * W / view.size > 70) { const [x, y] = toPx(apply(m, inFrame([.5, .5]))); label(word, x, y, colour); }
}
function draw() {
  ctx.globalAlpha = 1; ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W);
  if (state.mode === 'iterate') drawIterate(); else drawChaos();
  if (state.blueprint) {
    // The collage: where each map sends the frame.
    ctx.setLineDash([7, 7]); trace(corners().map(toPx)); ctx.strokeStyle = MUTED; ctx.lineWidth = 1.5; ctx.stroke(); ctx.setLineDash([]);
    state.maps.forEach((m, i) => {
      const colour = rgb(hues[i % hues.length]), pts = corners().map(p => toPx(apply(m, p)));
      trace(pts); ctx.globalAlpha = .07; ctx.fillStyle = colour; ctx.fill(); ctx.globalAlpha = 1; ctx.strokeStyle = colour; ctx.lineWidth = 3; ctx.stroke();
      const [x, y] = toPx(apply(m, inFrame([.5, .5]))); label(name(i), x, y, colour, 30);
    });
  }
  if (state.fixed) state.maps.forEach((m, i) => {
    const p = fixedPoint(m); if (!p) return;
    const [x, y] = toPx(p), a = 14; ctx.strokeStyle = INK; ctx.lineWidth = 3; ctx.beginPath(); ctx.moveTo(x - a, y - a); ctx.lineTo(x + a, y + a); ctx.moveTo(x - a, y + a); ctx.lineTo(x + a, y - a); ctx.stroke();
    label(state.maps.length === 1 ? 'x*' : `x*${sub(i + 1)}`, x + 44, y + 30, INK, 30);
  });
  if (state.build) {
    // An address in the making: the frame, then its image after each map applied so far.
    const {word, step} = state.build;
    ctx.setLineDash([7, 7]); trace(corners().map(toPx)); ctx.strokeStyle = MUTED; ctx.lineWidth = step ? 1.5 : 4; ctx.stroke(); ctx.setLineDash([]);
    for (let k = 1; k <= step; k++) outline(word.slice(-k), OCHRE, k === step ? 4 : 2, k === step, true);
  }
  const shown = state.build ? '' : state.hover || state.selected;
  if (shown && valid(shown)) {
    for (let n = 1; n < shown.length; n++) outline(shown.slice(0, n), OCHRE, 2);
    outline(shown, OCHRE, 4, true, true);
  }
}

// ---------- The system and everything derived from it ----------
const valid = word => [...word].every(d => Number(d) >= 1 && Number(d) <= state.maps.length);
function update(animated = false) {
  if (!animated) { stopPlay(); state.build = null; }
  const N = state.maps.length;
  contractive = isContractive(state.maps); box = isTurnedFern() ? fernFrame : frameOf(state.maps);
  view = {x: box.x - .07 * box.size, y: box.y - .07 * box.size, size: 1.14 * box.size};
  deepest = maxDepth(N); state.depth = Math.min(state.depth, deepest);
  r = contractionRatio(state.maps); dimension = contractive ? similarityDimension(state.maps) : null;
  if (!valid(state.selected)) state.selected = '';
  const preset = presets.find(p => p.id === state.preset), iterate = state.mode === 'iterate';

  $$('.mode-tabs button').forEach(b => { b.setAttribute('aria-selected', b.dataset.mode === state.mode); b.tabIndex = b.dataset.mode === state.mode ? 0 : -1; });
  $('#stage-title').textContent = preset ? preset.name : state.title || 'Your own system';
  $('#observation').textContent = !contractive ? 'One of the maps does not contract. The theorem does not apply.' : preset ? preset.note : isTurnedFern() ? 'One number of the collage has changed, and the whole fern leans.' : dimension !== null && dimension > 2 + 1e-9 ? 'The copies overlap. No set in the plane has a dimension above 2.' : `${N} map${N === 1 ? '' : 's'}, one attractor made of ${N === 1 ? 'a single point' : 'its own copies'}.`;
  $('#stage-detail').textContent = iterate ? `n = ${state.depth} · seed: ${seedNames[state.seed].toLowerCase()}` : `${fmt(state.points)} point${state.points === 1 ? '' : 's'}`;
  const corner2 = (x, y) => `(${trim(x, 2)}, ${trim(y, 2)})`;
  $('#corner-bl').textContent = corner2(box.x, box.y); $('#corner-tr').textContent = corner2(box.x + box.size, box.y + box.size);

  // Legend.
  const similar = state.maps.every(m => isSimilarity(m));
  $('#maps-kind').textContent = !contractive ? 'not contractive' : similar ? 'similarities' : 'affine';
  $('#maps-chips').replaceChildren(...state.maps.map((m, i) => {
    const b = document.createElement('button'); b.className = 'map-chip'; b.classList.toggle('bad', ratio(m) >= 1 - 1e-9);
    b.innerHTML = `<i style="background:${rgb(hues[i % hues.length])}"></i>${name(i)}<span>${trim(ratio(m), 2)}</span>`;
    b.title = `${name(i)}: contraction ratio ${trim(ratio(m), 4)}, ${kindOf(m)}`;
    b.setAttribute('aria-label', b.title);
    b.addEventListener('pointerenter', () => showHover(String(i + 1))); b.addEventListener('pointerleave', () => showHover(''));
    b.addEventListener('focus', () => showHover(String(i + 1))); b.addEventListener('blur', () => showHover(''));
    return b;
  }));
  $('#maps-note').textContent = contractive ? 'Each number is a contraction ratio. Edit the maps in chapter 7.' : 'Every ratio must be below 1. Edit the maps in chapter 7.';
  $('#amount-label').textContent = iterate ? 'Depth' : 'Points';
  const slider = $('#amount'); slider.max = iterate ? deepest : pointSteps.length - 1; slider.value = iterate ? state.depth : nearestStep(state.points);
  const run = $('#amount-label + .play-button');
  if (run) { run.title = iterate ? 'Play: apply the maps one step at a time' : 'Play: add the points a few at a time'; run.setAttribute('aria-label', run.title); }
  $('#amount-value').textContent = iterate ? `n = ${state.depth} · ${fmt(N ** state.depth)} piece${N ** state.depth === 1 ? '' : 's'}` : fmt(state.points);
  $('#show-colour').checked = state.colour; $('#show-blueprint').checked = state.blueprint; $('#show-fixed').checked = state.fixed;
  $('#dimension').textContent = dimension === null ? '—' : dimension.toFixed(4);
  const ratios = state.maps.map(ratio), equal = ratios.every(x => Math.abs(x - ratios[0]) < 1e-6);
  $('#dimension-note').textContent = !contractive ? 'one map does not contract' : dimension === null ? 'the maps are not similarities' : N === 1 ? 'a single point' : dimension > 2 + 1e-9 ? 'above 2: the copies must overlap' : equal ? `log ${N} / log ${nice(1 / ratios[0])}` : 'solves Σ rᵢˢ = 1';
  const n = iterate ? state.depth : state.points;
  $('#stat-maps').textContent = `${N} map${N === 1 ? '' : 's'}`; $('#stat-ratio').textContent = trim(r, 3); $('#stat-bound').innerHTML = !contractive ? '' : r ** n < 1e-6 ? '<i>r</i><sup><i>n</i></sup> <strong>&lt; 10⁻⁶</strong>' : `<i>r</i><sup><i>n</i></sup> = <strong>${small(r ** n)}</strong>`;

  // Figures in the text that report on the current system.
  const m = state.maps[0], x = fixedPoint(m);
  $('#map-kind').textContent = kindOf(m);
  $('#map-matrix').textContent = `[ ${trim(m[0], 3)}  ${trim(m[1], 3)} ; ${trim(m[2], 3)}  ${trim(m[3], 3)} ]`;
  $('#map-shift').textContent = point([m[4], m[5]]); $('#map-ratio').textContent = trim(ratio(m), 4); $('#map-fixed').textContent = x ? point(x) : 'none';
  $('#bound-line').textContent = contractive ? `r = ${trim(r, 3)} and n = ${state.depth} give rⁿ = ${small(r ** state.depth)}` : 'one map does not contract, so there is no bound';
  $('#collage-factor').textContent = contractive ? `r = ${trim(r, 3)}, so a covering error ε can grow to at most ${trim(1 / (1 - r), 1)} ε` : 'one map does not contract, so the theorem does not apply';
  const corner = state.maps.length === 4 && (state.preset === 'dust' || state.preset === 'square' || state.title.startsWith('Four corner'));
  if (corner) $('#dust-ratio').value = state.maps[0][0];
  // The slider snaps to its step; the readout reports the ratio actually in use.
  const dr = corner ? state.maps[0][0] : Number($('#dust-ratio').value), ds = Math.log(4) / Math.log(1 / dr);
  $('#dust-r').textContent = `r = ${dr.toFixed(3)}`; $('#dust-s').textContent = ds.toFixed(4);
  $('#dust-verdict').textContent = Math.abs(dr - .5) < .0026 ? 'the copies tile the square' : dr < .5 ? 'separate copies: a dust' : 'above 2: the copies overlap';
  $('#dust-verdict').classList.toggle('bad', dr > .5026);
  // The fern slider reports the fern on the square, and returns to the classic angle with any other system.
  const turned = isTurnedFern(), angle = turned ? Math.atan2(state.maps[1][2], state.maps[1][0]) * 180 / Math.PI : fernTurn;
  if (turned || state.preset === 'fern') $('#fern-turn').value = angle.toFixed(1);
  $('#fern-angle').textContent = `${angle.toFixed(1).replace('-', '−')}°`;
  const moved = turned ? perturbationBound(fern.maps, state.maps) : 0;
  $('#fern-bound').textContent = moved === null ? '—' : moved < .005 ? '0' : `${moved.toFixed(moved < 1 ? 2 : 1)} units`;
  $('#fern-verdict').textContent = state.preset === 'fern' ? "this is Barnsley's fern" : !turned ? 'the square shows another system: move the slider to bring the fern back'
    : moved > fernFrame.size ? 'more than the height of the fern: here the bound is of no use' : `the fern is ${trim(fernFrame.size, 1)} units high`;

  syncTable(); renderModeControls(); syncProse(); draw(); inspect(state.selected); updateURL();
}
const nearestStep = n => pointSteps.reduce((best, v, i) => Math.abs(Math.log(v / n)) < Math.abs(Math.log(pointSteps[best] / n)) ? i : best, 0);
function syncProse() {
  $$('[data-addr]').forEach(el => {
    const word = el.dataset.addr, ok = valid(word);
    el.classList.toggle('is-void', !ok); el.classList.toggle('is-pinned', state.selected === word);
    el.title = ok ? `${word}: apply ${[...word].reverse().map(d => `T${sub(d)}`).join(', then ')}` : `The current system has only ${state.maps.length} map${state.maps.length === 1 ? '' : 's'}`;
  });
  $$('[data-act="blueprint"]').forEach(b => b.setAttribute('aria-pressed', state.blueprint));
  $$('[data-seed]').forEach(b => b.setAttribute('aria-pressed', state.mode === 'iterate' && b.dataset.seed === state.seed));
  $$('[data-points]').forEach(b => b.setAttribute('aria-pressed', state.mode === 'chaos' && Number(b.dataset.points) === state.points));
  $$('[data-load]').forEach(b => b.closest('tr')?.classList.toggle('active', b.dataset.load === state.preset));
  $$('.preset').forEach(b => { const active = b.dataset.preset === state.preset; b.classList.toggle('active', active); b.setAttribute('aria-pressed', active); });
}
function renderModeControls() {
  const el = $('#mode-controls');
  if (state.mode === 'iterate') {
    el.innerHTML = `<div class="control-line"><span class="tile-switch" role="group" aria-label="Seed set"><span>Seed</span>${Object.keys(seeds).map(k => `<button data-seed-pick="${k}" aria-pressed="${k === state.seed}">${seedNames[k]}</button>`).join('')}</span><p>The limit is the same for every seed.</p></div>`;
    $$('[data-seed-pick]').forEach(b => b.addEventListener('click', () => { state.seed = b.dataset.seedPick; update(); }));
  } else {
    el.innerHTML = `<div class="control-line"><p>x₀ = ${point(inFrame(state.start))}. ${canHover ? 'Click' : 'Tap'} the square to move it.</p><button id="new-sample" class="subtle-button">New random sequence ↻</button></div>`;
    $('#new-sample').addEventListener('click', () => { state.rng++; update(); });
  }
}
function inspect(word) {
  if (!word || !valid(word)) {
    const N = state.maps.length;
    $('#address-label').textContent = `${N} map${N === 1 ? '' : 's'}, one attractor.`;
    $('#address-reason').textContent = canHover ? 'Move the pointer over the square to read addresses.' : 'Tap an address in the text to find its piece.';
    $('#address-dot').style.background = 'var(--blue)'; return;
  }
  const m = compositeOf(state.maps, word);
  $('#address-label').textContent = `${word} · ${[...word].map(d => `T${sub(d)}`).join(' ∘ ')}`;
  $('#address-reason').textContent = `${word.length === 1 ? 'One map' : `Apply ${[...word].reverse().map(d => `T${sub(d)}`).join(', then ')}`}. ${isSimilarity(m) ? 'A copy of the whole at scale' : 'Contraction ratio'} ${small(ratio(m))}.`;
  $('#address-dot').style.background = 'var(--ochre)';
}
function showHover(word) {
  // An address that is being built keeps the square until it is complete. After that, the next address the pointer finds replaces it.
  if (state.build) { if (playing || !word) return; state.build = null; state.hover = null; }
  if (state.hover === word) return; state.hover = word; draw(); inspect(word || state.selected);
}

// ---------- The table of maps ----------
function syncTable() {
  const body = $('#map-table tbody'), N = state.maps.length;
  if (body.children.length !== N) {
    body.replaceChildren(...state.maps.map((_, i) => {
      const row = document.createElement('tr');
      row.innerHTML = `<th scope="row"><i class="state-swatch" style="background:${rgb(hues[i % hues.length])}"></i>${name(i)}</th>${'abcdef'.split('').map((c, k) => `<td><input type="number" step="0.01" data-map="${i}" data-entry="${k}" aria-label="${name(i)} coefficient ${c}"></td>`).join('')}<td class="ratio-cell"></td><td><button class="remove-map" data-remove="${i}" aria-label="Remove ${name(i)}">×</button></td>`;
      return row;
    }));
    $$('#map-table input').forEach(input => input.addEventListener('change', () => {
      const value = Number(input.value);
      if (input.value.trim() === '' || !Number.isFinite(value) || Math.abs(value) > 100) { $('#map-error').textContent = 'Each entry must be a number between −100 and 100.'; return; }
      // Typing a classic's numbers back in is that classic again.
      state.maps[Number(input.dataset.map)][Number(input.dataset.entry)] = value; state.preset = presets.find(q => encode(q.maps) === encode(state.maps))?.id || null; state.title = ''; update();
    }));
    $$('[data-remove]').forEach(b => b.addEventListener('click', () => { state.maps.splice(Number(b.dataset.remove), 1); state.preset = null; state.title = ''; state.selected = ''; update(); }));
  }
  // Values are refreshed in place so that tabbing from one cell to the next keeps its focus.
  $$('#map-table input').forEach(input => { if (input !== document.activeElement) input.value = trim(state.maps[Number(input.dataset.map)][Number(input.dataset.entry)], 4); });
  $$('#map-table .ratio-cell').forEach((cell, i) => { const v = ratio(state.maps[i]); cell.textContent = trim(v, 3); cell.classList.toggle('bad', v >= 1 - 1e-9); });
  $$('[data-remove]').forEach(b => { b.disabled = N === 1; });
  $('#add-map').disabled = N >= 8; $('#map-count').textContent = `${N} map${N === 1 ? '' : 's'} · ${6 * N} numbers`;
  const bad = state.maps.findIndex(m => ratio(m) >= 1 - 1e-9);
  $('#map-error').textContent = bad < 0 ? '' : `${name(bad)} has ratio ${trim(ratio(state.maps[bad]), 3)}: it is not a contraction.`;
}
$('#add-map').addEventListener('click', () => {
  if (state.maps.length >= 8) return;
  state.maps.push([.5, 0, 0, .5, box.x + .25 * box.size, box.y + .25 * box.size]); state.preset = null; state.title = ''; update();
});

// ---------- The text drives the plate ----------
// "keep" scenes (the lab and the coda) leave the square alone and give back whatever system was built there.
function load(id, patch = {}) {
  const p = presets.find(p => p.id === id); if (!p) return;
  Object.assign(state, {preset: p.id, title: '', maps: clone(p.maps), selected: '', hover: ''}, patch); update();
}
function applyScene(scene) {
  load(scene.preset, {mode: scene.mode || 'iterate', depth: scene.depth ?? 5, points: scene.points ?? 60000, seed: scene.seed || 'square', colour: !!scene.colour, blueprint: !!scene.blueprint, fixed: !!scene.fixed, start: [...firstStart], rng: 2026});
}
const reading = () => createReading({
  apply: applyScene,
  capture: () => ({...state, maps: clone(state.maps), start: [...state.start], selected: '', hover: '', build: null}),
  restore: world => { Object.assign(state, world); update(); },
  // Maps typed in by the reader are their own system. (The ratio slider of chapter 6 is part of the text.)
  isOwn: () => state.preset === null && !state.title,
  quiet: restored
});

// Addresses in the text are pieces of the attractor.
$$('[data-addr]').forEach(el => {
  const word = el.dataset.addr;
  el.addEventListener('pointerenter', () => showHover(word)); el.addEventListener('focus', () => showHover(word));
  el.addEventListener('pointerleave', () => showHover('')); el.addEventListener('blur', () => showHover(''));
  el.addEventListener('click', () => { if (!valid(word)) return; state.selected = state.selected === word ? '' : word; state.hover = ''; draw(); inspect(state.selected); syncProse(); });
});
// The chaos game a few points at a time, up to `most` points.
function playPoints(most) {
  stopPlay(); state.mode = 'chaos'; state.build = null;
  const steps = pointSteps.filter(n => n <= most);
  if (reducedMotion) { state.points = steps.at(-1); update(); return; }
  let k = 0;
  const next = () => { state.points = steps[k]; update(true); playing = ++k < steps.length ? setTimeout(next, steps[k] <= 24 ? 520 : 400) : 0; };
  next();
}
// An address map by map: the frame, then the frame after the last digit's map, and so on to the first digit.
function showBuild() {
  const {word, step} = state.build, done = word.slice(-step), names = [...done].map(d => `T${sub(d)}`);
  draw();
  $('#address-dot').style.background = 'var(--ochre)';
  $('#address-label').textContent = step ? `${done} · ${names.join(' ∘ ')}` : `Build ${word}: start with the frame`;
  $('#address-reason').textContent = !step ? `The digits are read from the right: ${[...word].reverse().map(d => `T${sub(d)}`).join(', then ')}.`
    : `Step ${step} of ${word.length}: apply ${names[0]}. ${step < word.length ? `The frame is now the piece ${done}.` : `This is the piece ${word}.`}`;
}
function playBuild(word) {
  stopPlay(); if (!valid(word)) return notify(`The system on the square has only ${state.maps.length} map${state.maps.length === 1 ? '' : 's'}, so it has no piece ${word}.`);
  Object.assign(state, {selected: '', hover: '', build: {word, step: reducedMotion ? word.length : 0}});
  showBuild(); syncProse();
  if (reducedMotion) return;
  const next = () => { state.build.step++; showBuild(); playing = state.build.step < word.length ? setTimeout(next, 1300) : 0; };
  playing = setTimeout(next, 1300);
}
const acts = {
  orbit: () => playPoints(24),
  game: () => playPoints(100000),
  build: b => playBuild(b.dataset.word),
  deeper: () => { state.mode = 'iterate'; if (state.depth >= deepest) notify(`Depth ${deepest} is the deepest level that the square draws for this system.`); state.depth = Math.min(deepest, state.depth + 1); update(); },
  restart: () => { state.mode = 'iterate'; state.depth = 0; update(); },
  blueprint: () => { state.blueprint = !state.blueprint; update(); }
};
$$('[data-act]').forEach(b => b.addEventListener('click', () => acts[b.dataset.act](b)));
$$('[data-seed]').forEach(b => b.addEventListener('click', () => { state.mode = 'iterate'; state.seed = b.dataset.seed; update(); }));
$$('[data-depth]').forEach(b => b.addEventListener('click', () => { state.mode = 'iterate'; state.depth = Math.min(deepest, Number(b.dataset.depth)); update(); }));
$$('[data-points]').forEach(b => b.addEventListener('click', () => { state.mode = 'chaos'; state.points = Number(b.dataset.points); update(); }));

// ---------- Figures built from the presets ----------
function makeDimensionTable() {
  $('#dimension-table tbody').innerHTML = ['dust', 'gasket', 'koch', 'carpet', 'dragon', 'square'].map(id => {
    const p = presets.find(p => p.id === id), q = ratio(p.maps[0]);
    return `<tr><th scope="row"><button data-load="${id}">${p.name}</button></th><td>${p.maps.length}</td><td>${fraction(q)}</td><td>${similarityDimension(p.maps).toFixed(4)}<small>log ${p.maps.length} / log ${nice(1 / q)}</small></td></tr>`;
  }).join('');
  $$('[data-load]').forEach(b => b.addEventListener('click', () => load(b.dataset.load)));
}
function makePresets() {
  for (const p of presets) {
    const button = document.createElement('button'); button.className = 'preset'; button.dataset.preset = p.id;
    const thumb = document.createElement('canvas'); thumb.className = 'preset-thumb'; thumb.width = thumb.height = 92; thumb.setAttribute('aria-hidden', 'true');
    const c = thumb.getContext('2d'), f = frameOf(p.maps), game = chaosGame(p.maps, 9000, {start: [f.x + f.size / 2, f.y + f.size / 2], burn: 30});
    c.fillStyle = PAPER; c.fillRect(0, 0, 92, 92); c.fillStyle = rgb(hues[0]);
    for (let k = 0; k < 9000; k++) c.fillRect((game.points[2 * k] - f.x) / f.size * 86 + 3, (1 - (game.points[2 * k + 1] - f.y) / f.size) * 86 + 3, 1, 1);
    const text = document.createElement('span'); text.innerHTML = `<span class="preset-name">${p.name}</span><small>${p.subtitle}</small>`;
    button.append(thumb, text); button.addEventListener('click', () => load(p.id)); $('#presets').append(button);
  }
}

// ---------- Controls ----------
$$('.mode-tabs button').forEach(b => {
  b.addEventListener('click', () => { state.mode = b.dataset.mode; update(); });
  b.addEventListener('keydown', e => {
    if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(e.key)) return; e.preventDefault();
    const tabs = $$('.mode-tabs button'), i = tabs.indexOf(b), next = e.key === 'Home' ? 0 : e.key === 'End' ? tabs.length - 1 : (i + (e.key === 'ArrowRight' ? 1 : -1) + tabs.length) % tabs.length;
    tabs[next].click(); tabs[next].focus();
  });
});
$('#amount').addEventListener('input', e => {
  const value = Number(e.target.value), iterate = state.mode === 'iterate';
  if (iterate ? value === state.depth : pointSteps[value] === state.points) return;
  if (iterate) state.depth = value; else state.points = pointSteps[value];
  update();
});
$('#show-colour').addEventListener('change', e => { state.colour = e.target.checked; update(); });
$('#show-blueprint').addEventListener('change', e => { state.blueprint = e.target.checked; update(); });
$('#show-fixed').addEventListener('change', e => { state.fixed = e.target.checked; update(); });
$('#dust-ratio').addEventListener('input', e => {
  const q = Number(e.target.value);
  Object.assign(state, {maps: cornerDust(q), preset: null, title: `Four corner maps, r = ${q.toFixed(3)}`, selected: '', hover: ''}); update();
});
$('#fern-turn').addEventListener('input', e => {
  const degrees = Number(e.target.value), classic = Math.abs(degrees - fernTurn) < .051;
  // The classic angle is the classic fern again, with its own numbers.
  Object.assign(state, {maps: classic ? clone(fern.maps) : turnedFern(degrees), preset: classic ? 'fern' : null, title: classic ? '' : `${fernTitle} by ${degrees.toFixed(1).replace('-', '−')}°`, selected: '', hover: ''}); update();
});
$('#reset').addEventListener('click', () => load(state.preset || 'gasket', {mode: 'chaos', points: 60000, depth: 5, seed: 'square', colour: false, blueprint: false, fixed: false, start: [...firstStart], rng: 2026}));
const world = e => { const b = canvas.getBoundingClientRect(); return fromPx((e.clientX - b.left) / b.width * W, (e.clientY - b.top) / b.height * W); };
const wordAt = e => addressAt(state.maps, box, world(e), state.mode === 'iterate' ? Math.min(Math.max(state.depth, 1), 8) : 4);
canvas.addEventListener('click', e => {
  stopPlay(); state.build = null;
  if (state.mode === 'chaos') { const [x, y] = world(e); state.start = [(x - box.x) / box.size, (y - box.y) / box.size]; state.hover = ''; update(); return; }
  state.selected = wordAt(e); state.hover = ''; draw(); inspect(state.selected); syncProse();
});
canvas.addEventListener('pointermove', e => { if (e.pointerType !== 'touch') showHover(wordAt(e)); });
canvas.addEventListener('pointerleave', () => showHover(''));
canvas.addEventListener('keydown', e => { if (e.key === 'Escape') { state.selected = ''; draw(); inspect(''); syncProse(); } });
$('#export').addEventListener('click', () => {
  const out = document.createElement('canvas'); out.width = 1280; out.height = 1440;
  const c = out.getContext('2d'); c.fillStyle = '#faf9f6'; c.fillRect(0, 0, 1280, 1440); c.drawImage(canvas, 80, 100, 1120, 1120);
  c.fillStyle = rgb(hues[0]); c.font = '22px GeistMono'; c.fillText('ITERATED FUNCTION SYSTEMS / SELF-SIMILARITY', 80, 60);
  c.font = '19px GeistMono'; c.fillText(`${$('#stage-title').textContent}   |   ${state.maps.length} maps   |   similarity dimension ${dimension === null ? 'not defined' : dimension.toFixed(6)}`, 80, 1280);
  c.fillStyle = '#56616a'; c.font = '15px GeistMono';
  state.maps.slice(0, 4).forEach((m, i) => c.fillText(`${name(i)}  ${m.map(v => trim(v, 4)).join('  ')}`, 80 + (i % 2) * 560, 1320 + Math.floor(i / 2) * 26));
  c.font = '17px Geist'; c.fillText(state.mode === 'chaos' ? `Chaos game: ${fmt(state.points)} points, random sequence ${state.rng}` : `The maps applied ${state.depth} time${state.depth === 1 ? '' : 's'} to the ${seedNames[state.seed].toLowerCase()} seed`, 80, 1400);
  const a = document.createElement('a'); a.download = `ifs-${state.preset || 'custom'}-${state.mode}.png`; a.href = out.toDataURL('image/png'); a.click();
  notify('Image saved with its maps and dimension.');
});

// ---------- Reproducible local links ----------
const encode = maps => maps.map(m => m.map(v => trim(v, 5)).join(',')).join(';');
function updateURL() {
  const params = new URLSearchParams({maps: encode(state.maps), mode: state.mode, depth: state.depth, points: state.points, seed: state.seed});
  history.replaceState(null, '', `${location.pathname}${location.search}#${params}`);
}
// Every user-controlled value is validated before it reaches the state.
function restoreURL() {
  try {
    const p = new URLSearchParams(location.hash.slice(1)); if (!p.has('maps')) return false;
    const maps = p.get('maps').split(';').map(row => row.split(',').map(Number));
    if (maps.length < 1 || maps.length > 8 || !maps.every(m => m.length === 6 && m.every(v => Number.isFinite(v) && Math.abs(v) <= 100))) return false;
    state.maps = maps; state.title = ''; state.preset = presets.find(q => encode(q.maps) === encode(maps))?.id || null;
    if (['iterate', 'chaos'].includes(p.get('mode'))) state.mode = p.get('mode');
    const depth = Number(p.get('depth')), points = Number(p.get('points'));
    if (Number.isInteger(depth) && depth >= 0) state.depth = Math.min(depth, maxDepth(maps.length));
    if (Number.isInteger(points) && points >= 1) state.points = Math.min(points, 200000);
    if (p.get('seed') in seeds) state.seed = p.get('seed');
    return true;
  } catch { return false; }
}
const restored = restoreURL();
window.addEventListener('hashchange', () => { if (restoreURL()) { state.selected = ''; update(); } });
makeDimensionTable(); makePresets(); update();
playable();
reading();
document.documentElement.dataset.ready = 'true';
