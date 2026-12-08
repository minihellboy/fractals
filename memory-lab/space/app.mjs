import {$, $$, fmt, sub, notify, createReading, reducedMotion, canHover, hues} from '/book.mjs';
import {ratio3, isSimilarity3, contractionRatio3, isContractive3, similarityDimension3, volumeFactor, chaosGame3, bounds3, mengerVolume, mengerArea, bulbDE, quatJuliaDE, QUAT_DEFAULT_C, cameraBasis} from './engine.mjs';
import {presets, cornerDust3} from './presets.mjs';
import {pointsVertex, pointsFragment, linesVertex, linesFragment, solidVertex, solidFragment} from './shaders.mjs';
import {playable} from '../exhibit.mjs';

// ---------- The plate's ink ----------
const unit = c => c.map(v => v / 255);
const PAPER = unit([255, 254, 250]), INK = unit(hues[0]), DEEP = unit([20, 38, 82]), MARK = unit([161, 76, 35]), FRAME = unit([176, 178, 172]);
const palette = new Float32Array(hues.flatMap(unit));
const pointSteps = [20000, 50000, 100000, 200000, 300000, 400000, 600000, 1000000];
const views = {home: {yaw: -62, pitch: 22}, top: {yaw: -90, pitch: 90}, face: {yaw: -90, pitch: 0}, diagonal: {yaw: 45, pitch: Math.asin(1 / Math.sqrt(3)) * 180 / Math.PI}};
const defaults = {mode: 'points', points: 300000, colour: false, frame: true, spin: false, yaw: views.home.yaw, pitch: views.home.pitch, zoom: 1.15, ortho: false, cut: false, cutAt: 0, power: 8, slice: 0, quatC: [...QUAT_DEFAULT_C], ratio: null};
const defaultLevels = {menger: 5, tetra: 8, bulb: 10, quat: 14};

const state = {preset: 'menger', levels: 5, ...defaults, pick: '', pinned: ''};
let sys = null, flying = 0, spinFrame = 0, spinClock = 0, pending = 0, pendingQuality = 1, refineTimer = 0, cloudKey = '', cloudCount = 0, sliding = false, urlTimer = 0;
const canvas = $('#fractal');

// ---------- Numbers as text ----------
const trim = (v, digits = 4) => String(+v.toFixed(digits));
const nice = v => { // 2 → "2", 1.4142 → "√2"
  if (Math.abs(v - Math.round(v)) < 1e-6) return String(Math.round(v));
  if (Math.abs(v * v - Math.round(v * v)) < 1e-6) return `√${Math.round(v * v)}`;
  return trim(v, 3);
};
const fraction = v => {
  for (const [text, value] of [['1/2', .5], ['1/3', 1 / 3], ['1/4', .25], ['2/3', 2 / 3], ['1/(2√2)', Math.SQRT1_2 / 2]]) if (Math.abs(v - value) < 1e-6) return text;
  return trim(v, 3);
};
const name = i => `T${sub(i + 1)}`;
const degrees = v => `${Math.round(v)}°`;

// ---------- The system on the plate ----------
function describe() {
  const preset = presets.find(p => p.id === state.preset) || null;
  const maps = state.ratio !== null ? cornerDust3(state.ratio) : preset.maps;
  const N = maps.length, contractive = isContractive3(maps), similar = N > 0 && maps.every(m => isSimilarity3(m));
  return {
    preset, maps, N, contractive, similar,
    solid: state.ratio === null ? preset.solid || null : null,
    maxLevels: preset?.levels || 0,
    r: N ? contractionRatio3(maps) : null,
    dimension: N && contractive ? similarityDimension3(maps) : null,
    volume: N ? volumeFactor(maps) : null,
    bounds: N ? bounds3(maps, !!preset.fit) : {centre: [.5, .5, .5], radius: Math.sqrt(3) / 2},
    title: state.ratio !== null ? `Eight corner maps, r = ${state.ratio.toFixed(3)}` : preset.name
  };
}
const cornerVerdict = r => Math.abs(r - .5) < 1e-3 ? 'the copies fill the cube' : Math.abs(r - Math.SQRT1_2 / 2) < 1.1e-3 ? 'a dust with the dimension of a surface' : r < Math.SQRT1_2 / 2 ? 'a dust thinner than a surface' : 'a dust thicker than a surface';

// ---------- WebGL ----------
const gl = canvas.getContext('webgl', {antialias: true, alpha: false, preserveDrawingBuffer: true});
const stage = {};
function program(vertex, fragment) {
  const build = (type, source) => {
    const shader = gl.createShader(type); gl.shaderSource(shader, source); gl.compileShader(shader);
    if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) throw Error(gl.getShaderInfoLog(shader));
    return shader;
  };
  const p = gl.createProgram(); gl.attachShader(p, build(gl.VERTEX_SHADER, vertex)); gl.attachShader(p, build(gl.FRAGMENT_SHADER, fragment)); gl.linkProgram(p);
  if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw Error(gl.getProgramInfoLog(p));
  const uniforms = {}, count = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS);
  for (let i = 0; i < count; i++) { const info = gl.getActiveUniform(p, i), key = info.name.replace(/\[0\]$/, ''); uniforms[key] = gl.getUniformLocation(p, info.name); }
  return {p, u: uniforms, a: n => gl.getAttribLocation(p, n)};
}
function setup() {
  stage.points = program(pointsVertex, pointsFragment);
  stage.lines = program(linesVertex, linesFragment);
  stage.solid = program(solidVertex, solidFragment);
  stage.positions = gl.createBuffer(); stage.codes = gl.createBuffer();
  const c = [[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [1, 1, 1], [0, 1, 1]];
  const edges = [0, 1, 1, 2, 2, 3, 3, 0, 4, 5, 5, 6, 6, 7, 7, 4, 0, 4, 1, 5, 2, 6, 3, 7];
  stage.cube = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, stage.cube); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(edges.flatMap(i => c[i])), gl.STATIC_DRAW);
  stage.corner = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, stage.corner); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  cloudKey = '';
}
// The orbit of the chaos game, uploaded once per system and point count.
function cloud() {
  const key = `${state.preset}|${state.ratio}|${state.points}`;
  if (key === cloudKey) return;
  cloudKey = key; cloudCount = sys.N ? state.points : 0;
  if (!cloudCount) return;
  const game = chaosGame3(sys.maps, state.points, {start: sys.bounds.centre});
  gl.bindBuffer(gl.ARRAY_BUFFER, stage.positions); gl.bufferData(gl.ARRAY_BUFFER, game.points, gl.STATIC_DRAW);
  gl.bindBuffer(gl.ARRAY_BUFFER, stage.codes); gl.bufferData(gl.ARRAY_BUFFER, Float32Array.from(game.code), gl.STATIC_DRAW);
}
// The eye sits at centre + dir · dist. `half` is half the height of the picture at the centre,
// for both projections, so switching between them keeps the figure the same size.
function camera() {
  const basis = cameraBasis(state.yaw, state.pitch), {centre, radius} = sys.bounds;
  return {...basis, centre, radius, dist: radius * 4.2, half: radius * 1.06 / state.zoom};
}
function matrix(cam) {
  const {right, up, dir, centre, dist, half, radius} = cam, eye = centre.map((v, k) => v + dir[k] * dist);
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const X = [...right, -dot(right, eye)], Y = [...up, -dot(up, eye)], Z = [...dir, -dot(dir, eye)];   // camera coordinates; z < 0 in front
  const near = dist - 1.9 * radius, far = dist + 1.9 * radius;
  let rows;
  if (state.ortho) rows = [X.map(v => v / half), Y.map(v => v / half), Z.map((v, k) => -2 * v / (far - near) - (k === 3 ? (far + near) / (far - near) : 0)), [0, 0, 0, 1]];
  else rows = [X.map(v => v * dist / half), Y.map(v => v * dist / half), Z.map((v, k) => v * (far + near) / (near - far) + (k === 3 ? 2 * far * near / (near - far) : 0)), Z.map(v => -v)];
  return new Float32Array([0, 1, 2, 3].flatMap(col => rows.map(row => row[col])));
}
const pickDigits = () => { const word = state.pick || state.pinned; return word ? [Number(word[0]) - 1, word.length > 1 ? Number(word[1]) - 1 : -1] : [-1, -1]; };
function drawPoints(cam) {
  const mvp = matrix(cam), dpr = canvas.width / Math.max(1, canvas.clientWidth);
  gl.enable(gl.DEPTH_TEST);
  if (state.frame && !sys.preset.fit) {
    const {p, u, a} = stage.lines; gl.useProgram(p);
    gl.uniformMatrix4fv(u.uMVP, false, mvp); gl.uniform3fv(u.uColour, FRAME);
    gl.bindBuffer(gl.ARRAY_BUFFER, stage.cube); gl.enableVertexAttribArray(a('aPos')); gl.vertexAttribPointer(a('aPos'), 3, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.LINES, 0, 24);
  }
  cloud(); if (!cloudCount) return;
  const {p, u, a} = stage.points; gl.useProgram(p);
  gl.uniformMatrix4fv(u.uMVP, false, mvp);
  gl.uniform3fv(u.uCentre, cam.centre); gl.uniform3fv(u.uDir, cam.dir); gl.uniform1f(u.uRadius, cam.radius);
  // Fewer points are drawn larger, so a thin cloud still reads as a body.
  const size = Math.min(3, Math.max(1.25, 2.7 - .28 * Math.log2(state.points / 20000))) * Math.sqrt(state.zoom);
  gl.uniform1f(u.uSize, size * dpr); gl.uniform1f(u.uColour, state.colour ? 1 : 0); gl.uniform1f(u.uBox, sys.preset.box ? 1 : 0);
  gl.uniform4f(u.uCut, .57735027, .57735027, .57735027, state.cutAt); gl.uniform1f(u.uCutOn, state.cut ? 1 : 0);
  gl.uniform2fv(u.uPick, pickDigits()); gl.uniform3fv(u.uPalette, palette);
  gl.uniform3fv(u.uInk, INK); gl.uniform3fv(u.uPaper, PAPER); gl.uniform3fv(u.uMark, MARK); gl.uniform3fv(u.uDeep, DEEP);
  const light = [0, 1, 2].map(k => cam.up[k] * .75 - cam.right[k] * .5 + cam.dir[k] * .45), norm = Math.hypot(...light);
  gl.uniform3fv(u.uLight, light.map(v => v / norm));
  gl.bindBuffer(gl.ARRAY_BUFFER, stage.positions); gl.enableVertexAttribArray(a('aPos')); gl.vertexAttribPointer(a('aPos'), 3, gl.FLOAT, false, 0, 0);
  gl.bindBuffer(gl.ARRAY_BUFFER, stage.codes); gl.enableVertexAttribArray(a('aCode')); gl.vertexAttribPointer(a('aCode'), 1, gl.FLOAT, false, 0, 0);
  gl.drawArrays(gl.POINTS, 0, cloudCount);
}
function drawSolid(cam) {
  const {p, u, a} = stage.solid; gl.useProgram(p); gl.disable(gl.DEPTH_TEST);
  gl.uniform3fv(u.uCentre, cam.centre); gl.uniform3fv(u.uDir, cam.dir); gl.uniform3fv(u.uRight, cam.right); gl.uniform3fv(u.uUp, cam.up);
  gl.uniform1f(u.uDist, cam.dist); gl.uniform1f(u.uHalf, cam.half); gl.uniform1f(u.uOrtho, state.ortho ? 1 : 0); gl.uniform1f(u.uRadius, cam.radius);
  gl.uniform1f(u.uPixel, 1.5 * cam.half / canvas.height);
  gl.uniform1i(u.uShape, ['menger', 'tetra', 'bulb', 'quat'].indexOf(sys.solid)); gl.uniform1i(u.uLevels, state.levels);
  gl.uniform1f(u.uPower, state.power); gl.uniform1f(u.uCutOn, state.cut ? 1 : 0); gl.uniform1f(u.uCutAt, state.cutAt);
  gl.uniform1f(u.uSlice, state.slice); gl.uniform4fv(u.uQuatC, state.quatC);
  gl.uniform3fv(u.uPaper, PAPER); gl.uniform3fv(u.uInk, INK); gl.uniform3fv(u.uDeep, DEEP);
  gl.bindBuffer(gl.ARRAY_BUFFER, stage.corner); gl.enableVertexAttribArray(a('aCorner')); gl.vertexAttribPointer(a('aCorner'), 2, gl.FLOAT, false, 0, 0);
  gl.drawArrays(gl.TRIANGLES, 0, 3);
}
// quality < 1 draws the solid on a coarser grid while the figure is being turned.
function render(quality = 1) {
  if (!gl || !sys || gl.isContextLost()) return;
  const css = canvas.clientWidth || 600, solid = state.mode === 'solid';
  const density = Math.min(window.devicePixelRatio || 1, 2), side = Math.round(solid ? Math.min(css * density, 900) * quality : css * density);
  if (canvas.width !== side) canvas.width = canvas.height = side;
  gl.viewport(0, 0, side, side); gl.clearColor(...PAPER, 1); gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
  const cam = camera();
  if (solid) drawSolid(cam); else drawPoints(cam);
}
// Everything is drawn on demand. Only a drag, a camera move or the slow turn ask for frames in a row.
function requestRender(coarse = false) {
  pendingQuality = coarse && state.mode === 'solid' ? .5 : 1;
  if (!pending) pending = requestAnimationFrame(() => { pending = 0; render(pendingQuality); });
  clearTimeout(refineTimer);
  if (pendingQuality < 1) refineTimer = setTimeout(() => requestRender(false), 160);
}
const turning = () => state.spin && !reducedMotion && state.mode === 'points' && !document.hidden && !flying;
function turn(time) {
  if (!turning()) { spinFrame = 0; return; }
  if (spinClock) state.yaw += 9 * Math.min(.05, (time - spinClock) / 1000);
  spinClock = time; render(); spinFrame = requestAnimationFrame(turn);
}
function syncTurning() { if (turning() && !spinFrame) { spinClock = 0; spinFrame = requestAnimationFrame(turn); } }
// Move the camera along the shorter way round.
function flyTo(target, instant = false) {
  cancelAnimationFrame(flying); flying = 0;
  const from = {yaw: state.yaw, pitch: state.pitch, zoom: state.zoom}, to = {...from, ...target};
  to.yaw = from.yaw + ((((to.yaw - from.yaw) % 360) + 540) % 360 - 180);
  const settle = () => { state.yaw = ((to.yaw + 180) % 360 + 360) % 360 - 180; state.pitch = to.pitch; state.zoom = to.zoom; flying = 0; sync(); requestRender(); syncTurning(); updateURL(); };
  if (instant || reducedMotion || (from.yaw === to.yaw && from.pitch === to.pitch && from.zoom === to.zoom)) return settle();
  const start = performance.now(), duration = 520;
  const step = now => {
    const t = Math.min(1, (now - start) / duration), e = t * t * (3 - 2 * t);
    state.yaw = from.yaw + (to.yaw - from.yaw) * e; state.pitch = from.pitch + (to.pitch - from.pitch) * e; state.zoom = from.zoom + (to.zoom - from.zoom) * e;
    if (t >= 1) return settle();
    render(state.mode === 'solid' ? .5 : 1); flying = requestAnimationFrame(step);
  };
  flying = requestAnimationFrame(step);
}

// ---------- State changes ----------
// A patch names what a sentence or a scene wants changed: a system, a way of drawing, a view.
function perform(patch, {instant = false} = {}) {
  if ('preset' in patch && (patch.preset !== state.preset || state.ratio !== null)) {
    state.preset = patch.preset; state.ratio = null; state.pinned = ''; state.pick = '';
    state.levels = defaultLevels[presets.find(p => p.id === patch.preset)?.solid] || state.levels;
    instant = true;
  }
  if ('ratio' in patch) {
    const r = Math.min(.5, Math.max(.2, patch.ratio));
    if (Math.abs(r - 1 / 3) < 1.1e-3) { state.preset = 'dust'; state.ratio = null; }
    else if (Math.abs(r - .5) < 1e-3) { state.preset = 'cube'; state.ratio = null; }
    else { state.preset = 'dust'; state.ratio = r; }
    state.mode = 'points'; state.pinned = '';
  }
  for (const key of ['mode', 'points', 'colour', 'frame', 'spin', 'ortho', 'cut', 'cutAt', 'power', 'slice', 'levels']) if (key in patch) state[key] = patch[key];
  if (Array.isArray(patch.quatC) && patch.quatC.length === 4) state.quatC = [...patch.quatC];
  const target = {};
  if (patch.view) Object.assign(target, views[patch.view]);
  for (const key of ['yaw', 'pitch', 'zoom']) if (key in patch) target[key] = patch[key];
  update();
  if (Object.keys(target).length) flyTo(target, instant);
}
// Does the plate already show what this patch asks for?
function matches(patch) {
  const target = {...(patch.view ? views[patch.view] : {}), ...patch};
  return Object.entries(target).every(([key, value]) => {
    if (key === 'view') return true;
    if (key === 'preset') return state.preset === value && state.ratio === null;
    if (key === 'ratio') return Math.abs((state.ratio ?? (state.preset === 'cube' ? .5 : state.preset === 'dust' ? 1 / 3 : -1)) - value) < 1.1e-3;
    if (key === 'yaw') return Math.abs((((state.yaw - value) % 360) + 540) % 360 - 180) < .6;
    if (key === 'quatC') return Array.isArray(value) && value.every((v, i) => Math.abs(state.quatC[i] - v) < .011);
    if (typeof value === 'number') return Math.abs(state[key] - value) < .011;
    return state[key] === value;
  });
}
function update() {
  sys = describe();
  // A system without a distance estimate is drawn as points; the Mandelbulb has no points to draw.
  if (!sys.N) state.mode = 'solid'; else if (!sys.solid) state.mode = 'points';
  if (sys.solid) state.levels = Math.min(sys.maxLevels, Math.max(sys.solid === 'bulb' || sys.solid === 'quat' ? 3 : 1, state.levels));
  if (state.mode === 'solid') state.spin = false;
  if (state.pinned && ![...state.pinned].every(d => Number(d) <= sys.N)) state.pinned = '';
  sync(); requestRender(); syncTurning(); updateURL();
}
// Everything on the page that reports on the state, without touching the state.
function sync() {
  const {N, solid} = sys, points = state.mode === 'points';
  $$('.mode-tabs button').forEach(b => {
    const available = b.dataset.mode === 'points' ? N > 0 : !!solid;
    b.setAttribute('aria-selected', b.dataset.mode === state.mode); b.tabIndex = b.dataset.mode === state.mode ? 0 : -1; b.disabled = !available;
    b.title = available ? '' : b.dataset.mode === 'points' ? 'This escape-time solid is not an iterated function system, so there is no chaos game to play.' : 'This system has no built-in distance estimate.';
  });
  $('#stage-title').textContent = sys.title;
  $('#observation').textContent = state.ratio !== null ? `${cornerVerdict(state.ratio)[0].toUpperCase()}${cornerVerdict(state.ratio).slice(1)}.` : sys.preset.note;
  $('#stage-detail').textContent = points ? `${fmt(state.points)} points` : solid === 'bulb' ? `power ${trim(state.power, 1)}` : solid === 'quat' ? `w = ${state.slice >= 0 ? '+' : '−'}${Math.abs(state.slice).toFixed(2)}` : `n = ${state.levels}`;

  // Legend.
  $('#maps-kind').textContent = !N ? 'not an IFS' : !sys.contractive ? 'not contractive' : sys.similar ? 'similarities' : 'affine';
  const ratios = sys.maps.map(ratio3), equal = N > 0 && ratios.every(x => Math.abs(x - ratios[0]) < 1e-6);
  $('#maps-line').textContent = !N ? (solid === 'quat' ? 'The rule q ↦ q² + c in Hamilton’s quaternions ℍ.' : 'The rule x ↦ xⁿ + c in spherical coordinates.') : equal ? `${N} maps of ratio ${fraction(ratios[0])}` : `${N} maps, ratios ${trim(Math.min(...ratios), 2)} to ${trim(Math.max(...ratios), 2)}`;
  $('#maps-chips').replaceChildren(...(state.colour && points ? sys.maps.slice(0, 8).map((_, i) => {
    const chip = document.createElement('span'); chip.className = 'map-chip'; chip.innerHTML = `<i style="background:rgb(${hues[i].join(',')})"></i>${name(i)}`; return chip;
  }) : []));
  $('#maps-note').textContent = !N ? 'Drawn only as a solid, with a distance estimate.' : state.colour && points && N > 8 ? 'The colours repeat after eight maps.' : solid ? 'Points: the chaos game. Solid: sphere tracing.' : 'Drawn by the chaos game.';
  const slider = $('#amount');
  if (points) { $('#amount-label').textContent = 'Points'; slider.min = 0; slider.max = pointSteps.length - 1; slider.value = nearestStep(state.points); $('#amount-value').textContent = fmt(state.points); }
  else { $('#amount-label').textContent = solid === 'bulb' || solid === 'quat' ? 'Iterations' : 'Levels'; slider.min = solid === 'bulb' || solid === 'quat' ? 3 : 1; slider.max = sys.maxLevels; slider.value = state.levels; $('#amount-value').textContent = `n = ${state.levels}`; }
  $('#show-colour').checked = state.colour && points; $('#show-colour').disabled = !points;
  $('#show-frame').checked = state.frame && points && !sys.preset.fit; $('#show-frame').disabled = !points || !!sys.preset.fit;
  $('#show-cut').checked = state.cut;
  $('#show-spin').checked = state.spin; $('#show-spin').disabled = !points || reducedMotion;
  $('#show-ortho').checked = state.ortho;
  $('#cut-row').hidden = !state.cut; $('#cut-at').value = state.cutAt; $('#cut-value').textContent = `${state.cutAt >= 0 ? '+' : '−'}${Math.abs(state.cutAt).toFixed(2)} from the centre`;
  $('#power-row').hidden = solid !== 'bulb'; $('#power').value = state.power; $('#power-value').textContent = `n = ${trim(state.power, 1)}`;
  $('#slice-row').hidden = solid !== 'quat'; $('#slice').value = state.slice; $('#slice-value').textContent = `w = ${state.slice >= 0 ? '+' : '−'}${Math.abs(state.slice).toFixed(2)}`;
  $$('[data-view]').forEach(b => b.setAttribute('aria-pressed', matches(views[b.dataset.view])));
  const s = sys.dimension;
  $('#dimension').textContent = s === null ? '—' : s.toFixed(4);
  $('#dimension-note').textContent = !N ? 'not an iterated function system' : !sys.contractive ? 'a map does not contract' : s === null ? 'the maps are not similarities' : equal ? `log ${N} / log ${nice(1 / ratios[0])}` : 'solves Σ rᵢˢ = 1';
  $('.legend-dimension .stats').hidden = !N; $('#stat-maps').textContent = `${N} maps`; $('#stat-ratio').textContent = N ? trim(sys.r, 3) : '—'; $('#stat-volume').textContent = N ? trim(sys.volume, 3) : '—';

  // Figures in the text that report on the current system.
  $('#r-kind').textContent = $('#maps-kind').textContent; $('#r-maps').textContent = N || '—'; $('#r-ratio').textContent = N ? trim(sys.r, 4) : '—';
  $('#r-volume').textContent = N ? trim(sys.volume, 4) : '—'; $('#r-dimension').textContent = s === null ? 'not defined' : s.toFixed(4);
  const corner = state.ratio ?? (state.preset === 'cube' ? .5 : state.preset === 'dust' ? 1 / 3 : null);
  if (corner !== null) $('#corner-ratio').value = corner;
  // The slider snaps to its step; the readout reports the ratio actually in use.
  const cr = corner ?? Number($('#corner-ratio').value);
  $('#corner-r').textContent = `r = ${cr.toFixed(3)}`; $('#corner-s').textContent = (Math.log(8) / Math.log(1 / cr)).toFixed(4); $('#corner-verdict').textContent = cornerVerdict(cr);

  // The tilt slider of chapter 2 runs from the axis of the square shadow to a view 20° away from it.
  const tilt = 90 - state.pitch, onPath = state.ortho && state.preset === 'tetra' && state.ratio === null && tilt > -.01 && tilt < 20.01 && Math.abs((((state.yaw - tiltView(tilt).yaw) % 360) + 540) % 360 - 180) < .6;
  if (onPath) $('#tilt').value = tilt;
  $('#tilt-value').textContent = onPath ? `${tilt.toFixed(1)}°` : 'another view';

  // The prose answers to the plate.
  $$('[data-addr]').forEach(el => {
    const word = el.dataset.addr, ok = N > 0 && [...word].every(d => Number(d) >= 1 && Number(d) <= N);
    el.classList.toggle('is-void', !ok); el.classList.toggle('is-pinned', state.pinned === word);
    el.title = !ok ? (N ? `The system in the figure has only ${N} maps` : 'The Mandelbulb has no addresses') : `${word}: apply ${[...word].reverse().map(d => `T${sub(d)}`).join(', then ')}`;
  });
  $$('[data-do]').forEach(b => b.setAttribute('aria-pressed', matches(JSON.parse(b.dataset.do))));
  $$('[data-load]').forEach(b => b.closest('tr')?.classList.toggle('active', b.dataset.load === state.preset && state.ratio === null));
  $$('.preset').forEach(b => { const active = b.dataset.preset === state.preset && state.ratio === null; b.classList.toggle('active', active); b.setAttribute('aria-pressed', active); });
  inspect();
}
const nearestStep = n => pointSteps.reduce((best, v, i) => Math.abs(Math.log(v / n)) < Math.abs(Math.log(pointSteps[best] / n)) ? i : best, 0);
function inspect() {
  const word = state.pick || state.pinned, valid = word && sys.N && [...word].every(d => Number(d) >= 1 && Number(d) <= sys.N);
  if (valid) {
    $('#address-label').textContent = `${word} · ${[...word].map(d => `T${sub(d)}`).join(' ∘ ')}`;
    $('#address-reason').textContent = state.mode === 'points' ? `${word.length === 1 ? 'One map' : `Apply ${[...word].reverse().map(d => `T${sub(d)}`).join(', then ')}`}. The piece is printed in ochre.` : 'A piece can be marked only in the cloud of points. Switch to Points to see this piece.';
    $('#address-dot').style.background = 'var(--ochre)'; return;
  }
  $('#address-label').textContent = `${state.ortho ? 'Parallel rays' : 'Perspective'} · ${turning() ? 'turning slowly' : `turned ${degrees(state.yaw)}`}, raised ${degrees(state.pitch)}`;
  $('#address-reason').textContent = !gl ? 'WebGL is not available, so the figure cannot be drawn.' : canHover ? 'Drag the figure to turn it.' : 'Drag the figure with one finger to turn it.';
  $('#address-dot').style.background = 'var(--blue)';
}
function pick(word) { if (state.pick === word) return; state.pick = word; inspect(); requestRender(); }

// Chapter 2: the view t degrees away from the axis along which the shadow is a square.
function tiltView(t) { return {yaw: -90 + .4 * t, pitch: 90 - t}; }

// ---------- The text drives the plate ----------
function applyScene(scene) {
  stopPlays();
  const samePreset = scene.preset === state.preset && state.ratio === null;
  Object.assign(state, defaults, {yaw: state.yaw, pitch: state.pitch, zoom: state.zoom, pick: '', pinned: ''});
  // Within one system the camera travels to its new place; a new system simply appears.
  const solid = presets.find(p => p.id === scene.preset)?.solid;
  perform({view: 'home', zoom: defaults.zoom, levels: defaultLevels[solid] ?? state.levels, ...scene}, {instant: !samePreset});
}
const reading = () => createReading({
  apply: applyScene,
  capture: () => ({...state, pick: '', pinned: ''}),
  restore: world => { cancelAnimationFrame(flying); flying = 0; Object.assign(state, world); update(); },
  // The systems here are loaded, not typed in: nothing on the plate is the reader's alone.
  isOwn: () => false,
  quiet: restored
});

// ---------- Figures built from the presets ----------
function makeTables() {
  $('#sponge-table tbody').innerHTML = [0, 1, 2, 3, 4, 5, 6].map(n => `<tr><th scope="row">${n}</th><td>${fmt(20 ** n)}</td><td>${mengerVolume(n).toFixed(4)}</td><td>${mengerArea(n).toFixed(2)}</td></tr>`).join('');
  $('#dimension-table tbody').innerHTML = ['dust', 'cross', 'tetra', 'pyramid', 'octa', 'menger', 'cube'].map(id => {
    const p = presets.find(p => p.id === id), q = ratio3(p.maps[0]);
    return `<tr><th scope="row"><button data-load="${id}">${p.name}</button></th><td>${p.maps.length}</td><td>${fraction(q)}</td><td>${trim(volumeFactor(p.maps), 3)}</td><td>${similarityDimension3(p.maps).toFixed(4)}<small>log ${p.maps.length} / log ${nice(1 / q)}</small></td></tr>`;
  }).join('');
  $$('[data-load]').forEach(b => b.addEventListener('click', () => perform({preset: b.dataset.load, mode: 'points', cut: false})));
}
// Thumbnails are small parallel projections drawn on the CPU: a depth-sorted orbit, or a short ray march.
function thumbnail(p) {
  const side = 92, thumb = document.createElement('canvas'); thumb.className = 'preset-thumb'; thumb.width = thumb.height = side; thumb.setAttribute('aria-hidden', 'true');
  const c = thumb.getContext('2d'), basis = cameraBasis(views.home.yaw, views.home.pitch), mix = t => `rgb(${hues[0].map((v, k) => Math.round(v + ([255, 254, 250][k] - v) * t)).join(',')})`;
  c.fillStyle = mix(1); c.fillRect(0, 0, side, side);
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  if (p.maps.length) {
    const {centre, radius} = bounds3(p.maps, !!p.fit), n = 9000, {points} = chaosGame3(p.maps, n, {start: centre}), order = [];
    for (let k = 0; k < n; k++) { const d = [points[3 * k] - centre[0], points[3 * k + 1] - centre[1], points[3 * k + 2] - centre[2]]; order.push([dot(d, basis.dir), dot(d, basis.right), dot(d, basis.up)]); }
    order.sort((a, b) => a[0] - b[0]);
    for (const [depth, x, y] of order) { c.fillStyle = mix(.7 * (.5 - .5 * depth / radius)); c.fillRect(side / 2 + x / radius * side * .47 - .6, side / 2 - y / radius * side * .47 - .6, 1.3, 1.3); }
  } else {
    const grid = 46, cell = side / grid, centre = [.5, .5, .5], reach = .62;
    for (let j = 0; j < grid; j++) for (let i = 0; i < grid; i++) {
      const u = ((i + .5) / grid * 2 - 1) * reach, v = (1 - (j + .5) / grid * 2) * reach;
      const origin = centre.map((w, k) => w + basis.right[k] * u + basis.up[k] * v + basis.dir[k] * 1.2);
      let t = 0, hit = -1;
      for (let step = 0; step < 36 && t < 2.4; step++) {
        const pt = origin.map((w, k) => w - basis.dir[k] * t);
        const d = p.solid === 'quat' ? quatJuliaDE(pt, QUAT_DEFAULT_C, 0, 10) : bulbDE(pt, 8, 8);
        if (d < .006) { hit = step; break; }
        t += d * .75;
      }
      if (hit >= 0) { c.fillStyle = mix(Math.min(.85, .12 + hit / 30 + .25 * (t - .6))); c.fillRect(i * cell, j * cell, cell + .5, cell + .5); }
    }
  }
  return thumb;
}
function makePresets() {
  for (const p of presets) {
    const button = document.createElement('button'); button.className = 'preset'; button.dataset.preset = p.id;
    const text = document.createElement('span'); text.innerHTML = `<span class="preset-name">${p.name}</span><small>${p.subtitle}</small>`;
    button.append(thumbnail(p), text); button.addEventListener('click', () => perform({preset: p.id, cut: false})); $('#presets').append(button);
  }
}

// ---------- Controls ----------
$$('.mode-tabs button').forEach(b => {
  b.addEventListener('click', () => perform({mode: b.dataset.mode}));
  b.addEventListener('keydown', e => {
    if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(e.key)) return; e.preventDefault();
    const tabs = $$('.mode-tabs button').filter(t => !t.disabled), i = tabs.indexOf(b), next = e.key === 'Home' ? 0 : e.key === 'End' ? tabs.length - 1 : (i + (e.key === 'ArrowRight' ? 1 : -1) + tabs.length) % tabs.length;
    tabs[next].click(); tabs[next].focus();
  });
});
$('#amount').addEventListener('input', e => { if (state.mode === 'points') state.points = pointSteps[Number(e.target.value)]; else state.levels = Number(e.target.value); update(); });
$('#show-colour').addEventListener('change', e => perform({colour: e.target.checked}));
$('#show-frame').addEventListener('change', e => perform({frame: e.target.checked}));
$('#show-cut').addEventListener('change', e => perform({cut: e.target.checked}));
$('#show-spin').addEventListener('change', e => perform({spin: e.target.checked}));
$('#show-ortho').addEventListener('change', e => perform({ortho: e.target.checked}));
// A slider that is dragged or played fires many times a second. The address bar is rewritten only when it rests.
const slide = handler => e => { sliding = true; try { handler(e); } finally { sliding = false; } clearTimeout(urlTimer); urlTimer = setTimeout(updateURL, 220); };
$('#cut-at').addEventListener('input', slide(e => { state.cutAt = Number(e.target.value); sync(); requestRender(true); }));
$('#power').addEventListener('input', slide(e => { state.power = Number(e.target.value); sync(); requestRender(true); }));
$('#slice').addEventListener('input', slide(e => { state.slice = Number(e.target.value); sync(); requestRender(true); }));
$('#corner-ratio').addEventListener('input', slide(e => perform({ratio: Number(e.target.value)})));
$('#tilt').addEventListener('input', slide(e => { state.spin = false; perform({preset: 'tetra', mode: 'points', ortho: true, zoom: 1.5, cut: false, ...tiltView(Number(e.target.value))}, {instant: true}); }));
$$('[data-view]').forEach(b => b.addEventListener('click', () => { state.spin = false; perform({view: b.dataset.view}); }));
$('#zoom-in').addEventListener('click', () => flyTo({zoom: Math.min(6, state.zoom * 1.3)}));
$('#zoom-out').addEventListener('click', () => flyTo({zoom: Math.max(.6, state.zoom / 1.3)}));
$$('[data-do]').forEach(b => b.addEventListener('click', () => { state.spin = false; perform(JSON.parse(b.dataset.do)); }));
$('#reset').addEventListener('click', () => { Object.assign(state, defaults, {ratio: state.ratio}); state.levels = defaultLevels[sys.solid] || state.levels; update(); });
$$('[data-addr]').forEach(el => {
  const word = el.dataset.addr;
  el.addEventListener('pointerenter', () => pick(word)); el.addEventListener('focus', () => pick(word));
  el.addEventListener('pointerleave', () => pick('')); el.addEventListener('blur', () => pick(''));
  el.addEventListener('click', () => { if (el.classList.contains('is-void')) return; state.pinned = state.pinned === word ? '' : word; state.pick = ''; sync(); requestRender(); });
});

// A run started with ▷ ends when the reader takes over: with a drag or a key on the figure, with another control,
// or by reading on to a passage that changes the figure. Another ▷ ends it too.
const playButton = input => document.querySelector(`label[for="${input.id}"]`)?.nextElementSibling;
const stopPlays = (except = null) => $$('input[data-play]').forEach(input => { if (playButton(input) !== except) input.dispatchEvent(new Event('pointerdown')); });
document.addEventListener('click', e => {
  const play = e.target.closest('.play-button');
  if (play || e.target.closest('[data-do], [data-view], [data-load], [data-addr], .preset, .mode-tabs button, #reset')) stopPlays(play);
}, true);
for (const type of ['pointerdown', 'keydown']) canvas.addEventListener(type, () => stopPlays());

// Turning the figure: one pointer drags, two pinch. The page never scrolls from a touch that starts here.
const pointers = new Map();
let pinch = 0;
const settleView = () => { sync(); updateURL(); };
canvas.addEventListener('pointerdown', e => {
  canvas.setPointerCapture(e.pointerId); pointers.set(e.pointerId, [e.clientX, e.clientY]); canvas.classList.add('is-dragging');
  cancelAnimationFrame(flying); flying = 0; if (state.spin) { state.spin = false; sync(); }
  if (pointers.size === 2) { const [a, b] = [...pointers.values()]; pinch = Math.hypot(a[0] - b[0], a[1] - b[1]); }
});
canvas.addEventListener('pointermove', e => {
  const before = pointers.get(e.pointerId); if (!before) return;
  pointers.set(e.pointerId, [e.clientX, e.clientY]);
  if (pointers.size === 2) {
    const [a, b] = [...pointers.values()], gap = Math.hypot(a[0] - b[0], a[1] - b[1]);
    if (pinch > 0) state.zoom = Math.min(6, Math.max(.6, state.zoom * gap / pinch)); pinch = gap;
  } else {
    const turnPerPixel = 180 / Math.max(200, canvas.clientWidth);
    state.yaw -= (e.clientX - before[0]) * turnPerPixel; state.pitch = Math.max(-90, Math.min(90, state.pitch + (e.clientY - before[1]) * turnPerPixel));
  }
  requestRender(true);
});
const release = e => { if (!pointers.delete(e.pointerId)) return; pinch = 0; if (!pointers.size) { canvas.classList.remove('is-dragging'); state.yaw = ((state.yaw + 180) % 360 + 360) % 360 - 180; settleView(); requestRender(); } };
canvas.addEventListener('pointerup', release); canvas.addEventListener('pointercancel', release);
// The wheel belongs to the page. Only with Ctrl or ⌘ held does it zoom the figure.
canvas.addEventListener('wheel', e => { if (!e.ctrlKey && !e.metaKey) return; e.preventDefault(); state.zoom = Math.min(6, Math.max(.6, state.zoom * Math.exp(-e.deltaY * .0015))); requestRender(true); settleView(); }, {passive: false});
canvas.addEventListener('keydown', e => {
  const turns = {ArrowLeft: [6, 0], ArrowRight: [-6, 0], ArrowUp: [0, 6], ArrowDown: [0, -6]};
  if (turns[e.key]) { e.preventDefault(); state.spin = false; flyTo({yaw: state.yaw + turns[e.key][0], pitch: Math.max(-90, Math.min(90, state.pitch + turns[e.key][1]))}, true); settleView(); }
  else if (e.key === '+' || e.key === '=') { flyTo({zoom: Math.min(6, state.zoom * 1.2)}, true); settleView(); }
  else if (e.key === '-') { flyTo({zoom: Math.max(.6, state.zoom / 1.2)}, true); settleView(); }
  else if (e.key === 'Home') { e.preventDefault(); perform({view: 'home', zoom: defaults.zoom}); }
  else if (e.key === 'Escape') { state.pinned = ''; sync(); requestRender(); }
});
new ResizeObserver(() => requestRender()).observe(canvas);
document.addEventListener('visibilitychange', syncTurning);
canvas.addEventListener('webglcontextlost', e => e.preventDefault());
canvas.addEventListener('webglcontextrestored', () => { setup(); requestRender(); });

$('#export').addEventListener('click', () => {
  render();
  const out = document.createElement('canvas'); out.width = 1280; out.height = 1420;
  const c = out.getContext('2d'); c.fillStyle = '#faf9f6'; c.fillRect(0, 0, 1280, 1420); c.imageSmoothingQuality = 'high'; c.drawImage(canvas, 80, 100, 1120, 1120);
  c.fillStyle = `rgb(${hues[0].join(',')})`; c.font = '22px GeistMono'; c.fillText('FRACTALS IN SPACE / SELF-SIMILARITY', 80, 60);
  c.font = '19px GeistMono'; c.fillText(`${sys.title}   |   ${sys.N ? `${sys.N} maps` : sys.solid === 'quat' ? `slice w = ${state.slice.toFixed(2)}` : `power ${trim(state.power, 1)}`}   |   similarity dimension ${sys.dimension === null ? 'not defined' : sys.dimension.toFixed(6)}`, 80, 1280);
  c.fillStyle = '#56616a'; c.font = '17px Geist';
  c.fillText(`${state.mode === 'points' ? `Chaos game, ${fmt(state.points)} points` : `Sphere tracing, n = ${state.levels}`}${state.cut ? `, cut ${state.cutAt.toFixed(2)} from the centre along the diagonal` : ''}`, 80, 1320);
  c.fillText(`${state.ortho ? 'Parallel rays' : 'Perspective'}, turned ${degrees(state.yaw)}, raised ${degrees(state.pitch)}`, 80, 1350);
  const a = document.createElement('a'); a.download = `space-${state.ratio !== null ? 'corners' : state.preset}-${state.mode}.png`; a.href = out.toDataURL('image/png'); a.click();
  notify('The image is saved. Its caption names the system and the view.');
});

// ---------- Reproducible local links ----------
function updateURL() {
  if (spinFrame || sliding) return;   // a turning figure or a moving slider does not rewrite the address bar sixty times a second
  const params = new URLSearchParams({sys: state.preset, mode: state.mode, points: state.points, levels: state.levels, yaw: trim(state.yaw, 1), pitch: trim(state.pitch, 1), zoom: trim(state.zoom, 2), ortho: +state.ortho, colour: +state.colour, cut: +state.cut, at: trim(state.cutAt, 3), power: trim(state.power, 1)});
  if (state.preset === 'quat') params.set('w', trim(state.slice, 3));
  if (state.ratio !== null) params.set('r', trim(state.ratio, 4));
  history.replaceState(null, '', `${location.pathname}${location.search}#${params}`);
}
// Every user-controlled value is validated before it reaches the state.
function restoreURL() {
  try {
    const p = new URLSearchParams(location.hash.slice(1)); if (!presets.some(q => q.id === p.get('sys'))) return false;
    const number = (key, lo, hi) => { const v = Number(p.get(key)); return p.has(key) && Number.isFinite(v) && v >= lo && v <= hi ? v : null; };
    state.preset = p.get('sys'); state.levels = defaultLevels[presets.find(q => q.id === state.preset).solid] || state.levels;
    if (['points', 'solid'].includes(p.get('mode'))) state.mode = p.get('mode');
    const r = number('r', .2, .5); if (r !== null && state.preset === 'dust') state.ratio = r;
    for (const [key, field, lo, hi] of [['points', 'points', 1000, 1000000], ['levels', 'levels', 1, 16], ['yaw', 'yaw', -360, 360], ['pitch', 'pitch', -90, 90], ['zoom', 'zoom', .6, 6], ['at', 'cutAt', -.8, .8], ['power', 'power', 2, 12], ['w', 'slice', -.6, .6]]) { const v = number(key, lo, hi); if (v !== null) state[field] = key === 'points' || key === 'levels' ? Math.round(v) : v; }
    for (const [key, field] of [['ortho', 'ortho'], ['colour', 'colour'], ['cut', 'cut']]) if (p.has(key)) state[field] = p.get(key) === '1';
    return true;
  } catch { return false; }
}
if (!gl) {
  const note = document.createElement('p'); note.className = 'no-webgl'; note.innerHTML = '<span><b>This figure needs WebGL.</b>The browser has switched it off or does not support it. The text, the tables and the formulas work without it.</span>';
  $('.canvas-frame').append(note);
} else setup();
const restored = restoreURL();
window.addEventListener('hashchange', () => { if (restoreURL()) update(); });
makeTables(); makePresets(); playable(); update();
reading();
document.documentElement.dataset.ready = 'true';
