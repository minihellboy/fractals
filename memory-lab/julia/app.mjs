import {$, $$, fmt, sub, notify, createReading, reducedMotion, canHover, PAPER, RED, OCHRE} from '/book.mjs';
import {playable} from '/exhibit.mjs';
import {abs, arg, polar, orbit, escapeStep, sample, shade, INK, fixedPoints, cardioid, inCardioid, criticalFate, centre, backwardOrbit, ruelle, landing} from './engine.mjs';
import {presets, bulbCentre} from './presets.mjs';

const DARK = '#20262a', MUTED = '#55606a';
const canvas = $('#fractal'), ctx = canvas.getContext('2d'), W = canvas.width;
// A view is a centre, a half-width s and a turn a: the pixel (u, v) in [−1, 1]² shows centre + s·e^{ia}·(u + iv).
const home = (mode, d = 2) => mode === 'julia' ? {x: 0, y: 0, s: 1.7, a: 0} : {x: d === 2 ? -.6 : 0, y: 0, s: 1.5, a: 0};
// Below this half-width the 24-bit mantissa of the graphics card can no longer tell neighbouring pixels apart.
const MIN_SCALE = 1e-4, MAX_SCALE = 6;
const firstStart = [1.25, 1.05];
// The longest orbit of a starting point that the square draws. Chapter 1 can show fewer steps.
const ORBIT_STEPS = 60;
const rabbit = presets.find(p => p.id === 'rabbit');
const state = {mode: 'julia', c: [...rabbit.c], preset: 'rabbit', d: 2, iter: 300, julia: home('julia'), mandel: home('mandel'), z0: null, points: 0, fixed: false, critical: false, inset: true, link: false, pivot: 'beta', hoverC: null, seed: 2026, explored: false, steps: ORBIT_STEPS, filter: true};
let fate, animation = 0, hashTimer = 0, warned = false;

// ---------- Numbers as text ----------
const trim = (v, digits = 4) => String(+v.toFixed(digits));
const part = (v, digits) => trim(Math.abs(v), digits);
function cfmt([x, y], digits = 4) {
  const re = +x.toFixed(digits), im = +y.toFixed(digits), unit = Math.abs(im) === 1 ? '' : part(im, digits);
  if (im === 0) return `${re < 0 ? '−' : ''}${part(re, digits)}`;
  if (re === 0) return `${im < 0 ? '−' : ''}${unit}i`;
  return `${re < 0 ? '−' : ''}${part(re, digits)} ${im < 0 ? '−' : '+'} ${unit}i`;
}
const zoomText = factor => `×${factor < 10 ? trim(factor, 1) : fmt(Math.round(factor))}`;
const same = (a, b, tolerance = 1e-9) => Math.abs(a[0] - b[0]) < tolerance && Math.abs(a[1] - b[1]) < tolerance;
const presetFor = c => state.d === 2 ? presets.find(p => same(p.c, c))?.id || null : null;

// ---------- The escape-time picture ----------
// The fragment shader mirrors sample() and shade() in engine.mjs line for line.
const FRAGMENT = `precision highp float;
varying vec2 uv; uniform vec2 centre, axis, c; uniform float pixel; uniform int mode, limit, degree, filterOn;
vec2 cmul(vec2 a, vec2 b) { return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x); }
void main() {
  vec2 p = centre + cmul(axis, uv);
  vec2 z = mode == 1 ? vec2(0.0) : p, k = mode == 1 ? p : c, dz = mode == 1 ? vec2(0.0) : vec2(1.0, 0.0);
  float n = 0.0, r2 = 0.0; bool escaped = false;
  for (int i = 0; i < 1000; i++) {
    if (i >= limit) break;
    vec2 zp = z;
    for (int j = 2; j < 5; j++) { if (j >= degree) break; zp = cmul(zp, z); }
    dz = float(degree) * cmul(zp, dz); if (mode == 1) dz.x += 1.0;
    z = cmul(zp, z) + k; r2 = dot(z, z); n += 1.0;
    if (r2 > 1.0e6) { escaped = true; break; }
  }
  vec3 ink = vec3(${INK.map(v => (v / 255).toFixed(5)).join(', ')}), sheet = vec3(1.0, 0.99608, 0.98039);
  if (!escaped) { gl_FragColor = vec4(ink, 1.0); return; }
  float nu = n - log(0.5 * log(r2) / log(1000.0)) / log(float(degree));
  float wash = 0.24 * (1.0 - exp(-0.05 * nu));
  if (filterOn == 0) { gl_FragColor = vec4(mix(sheet, ink, wash), 1.0); return; }
  float dd = dot(dz, dz);
  float de = (dd > 1.0e30 || !(dd > 0.0)) ? 0.0 : sqrt(r2 / dd) * 0.5 * log(r2);
  float t = clamp(de / (1.5 * pixel), 0.0, 1.0);
  float edge = 1.0 - t * t * (3.0 - 2.0 * t);
  gl_FragColor = vec4(mix(sheet, ink, wash + (1.0 - wash) * edge * 0.92), 1.0);
}`;
function makeRenderer() {
  const surface = document.createElement('canvas'); surface.width = surface.height = W;
  const gl = surface.getContext('webgl', {antialias: false, preserveDrawingBuffer: true});
  if (!gl || !(gl.getShaderPrecisionFormat(gl.FRAGMENT_SHADER, gl.HIGH_FLOAT).precision >= 23)) return null;
  const compile = (type, source) => { const s = gl.createShader(type); gl.shaderSource(s, source); gl.compileShader(s); return gl.getShaderParameter(s, gl.COMPILE_STATUS) ? s : null; };
  const vertex = compile(gl.VERTEX_SHADER, 'attribute vec2 p; varying vec2 uv; void main() { uv = p; gl_Position = vec4(p, 0.0, 1.0); }'), fragment = compile(gl.FRAGMENT_SHADER, FRAGMENT);
  if (!vertex || !fragment) return null;
  const program = gl.createProgram(); gl.attachShader(program, vertex); gl.attachShader(program, fragment); gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) return null;
  gl.useProgram(program);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer()); gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  const at = gl.getAttribLocation(program, 'p'); gl.enableVertexAttribArray(at); gl.vertexAttribPointer(at, 2, gl.FLOAT, false, 0, 0);
  const u = Object.fromEntries(['centre', 'axis', 'c', 'pixel', 'mode', 'limit', 'degree', 'filterOn'].map(name => [name, gl.getUniformLocation(program, name)]));
  return (spec, size) => {
    const v = spec.view;
    gl.viewport(0, 0, size, size);
    gl.uniform2f(u.centre, v.x, v.y); gl.uniform2f(u.axis, v.s * Math.cos(v.a), v.s * Math.sin(v.a)); gl.uniform2f(u.c, spec.c[0], spec.c[1]);
    gl.uniform1f(u.pixel, 2 * v.s / size); gl.uniform1i(u.mode, spec.mode === 'mandel' ? 1 : 0); gl.uniform1i(u.limit, spec.iter); gl.uniform1i(u.degree, spec.d);
    gl.uniform1i(u.filterOn, spec.filter === false ? 0 : 1);
    gl.drawArrays(gl.TRIANGLES, 0, 3);
    return {source: surface, sx: 0, sy: W - size, size};
  };
}
// The same picture computed on the processor: for thumbnails, and for machines without WebGL.
function paintCPU(spec, size) {
  const tile = document.createElement('canvas'); tile.width = tile.height = size;
  const c = tile.getContext('2d'), im = c.createImageData(size, size), v = spec.view, cos = Math.cos(v.a), sin = Math.sin(v.a), pixel = 2 * v.s / size;
  for (let j = 0; j < size; j++) for (let i = 0; i < size; i++) {
    const a = (i + .5) / size * 2 - 1, b = 1 - (j + .5) / size * 2;
    const colour = shade(sample([v.x + v.s * (a * cos - b * sin), v.y + v.s * (a * sin + b * cos)], {mode: spec.mode, c: spec.c, d: spec.d, maxIter: spec.iter}), pixel, {filter: spec.filter !== false}), k = 4 * (j * size + i);
    im.data[k] = colour[0]; im.data[k + 1] = colour[1]; im.data[k + 2] = colour[2]; im.data[k + 3] = 255;
  }
  c.putImageData(im, 0, 0);
  return {source: tile, sx: 0, sy: 0, size};
}
const gpu = makeRenderer();
function paint(spec, x, y, size) {
  const tile = gpu ? gpu(spec, size) : paintCPU({...spec, iter: Math.min(spec.iter, 200)}, Math.min(size, 280));
  ctx.imageSmoothingEnabled = true; ctx.drawImage(tile.source, tile.sx, tile.sy, tile.size, tile.size, x, y, size, size);
}

// ---------- Coordinates ----------
const whole = {x: 0, y: 0, size: W};
const view = () => state[state.mode];
function toPx(z, v = view(), box = whole) {
  const dx = z[0] - v.x, dy = z[1] - v.y, cos = Math.cos(v.a), sin = Math.sin(v.a);
  return [box.x + ((dx * cos + dy * sin) / v.s + 1) / 2 * box.size, box.y + (1 - (-dx * sin + dy * cos) / v.s) / 2 * box.size];
}
function fromPx(px, py, v = view(), box = whole) {
  const a = (px - box.x) / box.size * 2 - 1, b = 1 - (py - box.y) / box.size * 2, cos = Math.cos(v.a), sin = Math.sin(v.a);
  return [v.x + v.s * (a * cos - b * sin), v.y + v.s * (a * sin + b * cos)];
}
// The corner view shows the other plane: the map of c beside a Julia set, the Julia set beside the map.
function inset() {
  if (!state.inset) return null;
  // Linked, the corner is large and sits below, clear of the filament that runs up from c = i.
  const size = Math.round(W * (state.link ? .46 : .3)), box = {x: W - size - 22, y: state.link ? W - size - 22 : 22, size};
  if (state.mode === 'julia') return {box, spec: {mode: 'mandel', c: state.c, d: state.d, iter: Math.min(state.iter, 300), view: home('mandel', state.d)}};
  const c = state.link ? state.c : state.hoverC || state.c;
  // Linked: the Julia set of c around the point z = c, at the magnification of the map around c.
  return {box, spec: {mode: 'julia', c, d: state.d, iter: Math.min(state.iter, 300), view: state.link ? {x: state.c[0], y: state.c[1], s: state.mandel.s, a: state.mandel.a} : home('julia')}};
}
const inBox = (px, py, box) => box && px >= box.x && px <= box.x + box.size && py >= box.y && py <= box.y + box.size;

// ---------- Marks on the picture ----------
// Marks are drawn at 1200 px and shown at about half that, on dark and on light ground alike.
function label(text, x, y, colour, size = 30) {
  ctx.font = `${size}px GeistMono`; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
  const w = ctx.measureText(text).width;
  ctx.fillStyle = '#fffefaf0'; ctx.fillRect(x - w / 2 - 8, y - size * .72, w + 16, size * 1.44);
  ctx.fillStyle = colour; ctx.fillText(text, x, y);
}
function path(points, colour, v, box) {
  if (points.length < 2) return;
  ctx.lineJoin = 'round';
  for (const [stroke, width] of [['rgba(255,254,250,.85)', 5], [colour, 2]]) {
    ctx.strokeStyle = stroke; ctx.lineWidth = width; ctx.beginPath();
    points.forEach((z, k) => { const [x, y] = toPx(z, v, box); if (k) ctx.lineTo(x, y); else ctx.moveTo(x, y); });
    ctx.stroke();
  }
}
function dot(z, colour, radius = 8, v, box) {
  const [x, y] = toPx(z, v, box);
  ctx.beginPath(); ctx.arc(x, y, radius, 0, 2 * Math.PI); ctx.fillStyle = colour; ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2.5; ctx.stroke();
}
function ring(z, colour, text, v, box, radius = 13) {
  const [x, y] = toPx(z, v, box);
  ctx.beginPath(); ctx.arc(x, y, radius, 0, 2 * Math.PI); ctx.strokeStyle = PAPER; ctx.lineWidth = 7; ctx.stroke(); ctx.strokeStyle = colour; ctx.lineWidth = 3.5; ctx.stroke();
  if (text) label(text, x + radius + 28, y - radius - 14, colour);
}
function cross(z, text, strong) {
  const [x, y] = toPx(z), a = 13;
  for (const [stroke, width] of [[PAPER, 8], [strong ? OCHRE : DARK, 3.5]]) { ctx.strokeStyle = stroke; ctx.lineWidth = width; ctx.beginPath(); ctx.moveTo(x - a, y - a); ctx.lineTo(x + a, y + a); ctx.moveTo(x - a, y + a); ctx.lineTo(x + a, y - a); ctx.stroke(); }
  label(text, x + 36, y + 30, strong ? OCHRE : DARK);
}
function drawOrbit(points, colour, v, box) {
  path(points, colour, v, box);
  points.slice(1).forEach(z => dot(z, colour, 7, v, box));
}
const pivot = () => { const f = fixedPoints(state.c), alpha = state.pivot === 'alpha'; return {point: alpha ? f.alpha : f.beta, lambda: alpha ? f.lambdaAlpha : f.lambdaBeta, name: alpha ? 'α' : 'β'}; };
function render() {
  ctx.globalAlpha = 1; ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W);
  paint({mode: state.mode, c: state.c, d: state.d, iter: state.iter, view: view(), filter: state.filter}, 0, 0, W);
  if (state.mode === 'julia') {
    if (state.critical) { const points = orbit([0, 0], state.c, 120, state.d); drawOrbit(points, fate.type === 'escapes' ? RED : DARK); ring([0, 0], fate.type === 'escapes' ? RED : DARK, '0', undefined, undefined, 10); }
    if (state.fixed && state.d === 2) { const f = fixedPoints(state.c); cross(f.alpha, 'α', state.pivot === 'alpha'); cross(f.beta, 'β', state.pivot === 'beta'); }
    if (state.points > 0) {
      const start = state.z0 || firstStart, n = state.points, points = backwardOrbit(state.c, n, {start, seed: state.seed, d: state.d});
      if (n <= 60) drawOrbit([start, ...Array.from({length: n}, (_, k) => [points[2 * k], points[2 * k + 1]])], OCHRE);
      else { const s = n <= 3000 ? 4 : 2.6; ctx.fillStyle = OCHRE; for (let k = 0; k < n; k++) { const [x, y] = toPx([points[2 * k], points[2 * k + 1]]); ctx.fillRect(x - s / 2, y - s / 2, s, s); } }
      ring(start, OCHRE, 'z₀');
    } else if (state.z0) {
      const points = orbit(state.z0, state.c, state.steps, state.d), colour = escapeStep(state.z0, state.c, state.iter, state.d) !== null ? RED : DARK;
      drawOrbit(points, colour); ring(state.z0, colour, 'z₀');
      // While the reader steps through the orbit, its newest point carries its number.
      if (state.steps < ORBIT_STEPS && points.length > 1) ring(points.at(-1), colour, `z${sub(points.length - 1)}`, undefined, undefined, 11);
    }
  } else {
    const c = state.hoverC || state.c;
    if (state.critical) drawOrbit(orbit([0, 0], c, 120, state.d), criticalFate(c, {d: state.d, maxIter: 600}).type === 'escapes' ? RED : DARK);
    ring(state.c, OCHRE, 'c');
  }
  const corner = inset();
  if (corner) {
    const {box, spec} = corner;
    ctx.fillStyle = PAPER; ctx.fillRect(box.x - 6, box.y - 6, box.size + 12, box.size + 12);
    paint(spec, box.x, box.y, box.size);
    ctx.save(); ctx.beginPath(); ctx.rect(box.x, box.y, box.size, box.size); ctx.clip();
    if (state.mode === 'julia') ring(state.c, OCHRE, '', spec.view, box, 11);
    else if (state.link) ring(state.c, OCHRE, '', spec.view, box, 11);
    ctx.restore();
    ctx.strokeStyle = DARK; ctx.lineWidth = 2.5; ctx.strokeRect(box.x, box.y, box.size, box.size);
    label(state.mode === 'julia' ? 'M' : 'J', box.x + 30, box.y + box.size - 28, DARK, 26);
  }
}

// ---------- The parameter and everything derived from it ----------
function describe(f, limit = 4000) {
  if (f.type === 'cycle') return f.period === 1 ? 'the orbit of 0 converges to an attracting fixed point' : `the orbit of 0 converges to an attracting cycle of period ${f.period}`;
  if (f.type === 'escapes') return `the orbit of 0 escapes after ${fmt(f.n)} step${f.n === 1 ? '' : 's'}`;
  return `the orbit of 0 stays bounded for ${fmt(limit)} steps, and no attracting cycle was found`;
}
function update() {
  const preset = presets.find(p => p.id === state.preset), v = view(), base = home(state.mode, state.d);
  fate = criticalFate(state.c, {d: state.d});
  $$('.mode-tabs button').forEach(b => { b.setAttribute('aria-selected', b.dataset.mode === state.mode); b.tabIndex = b.dataset.mode === state.mode ? 0 : -1; });
  const julia = state.mode === 'julia', sentence = describe(fate);
  $('#stage-title').textContent = julia ? (preset ? preset.name : `Julia set, c = ${cfmt(state.c, 3)}`) : state.link ? `M near c = ${cfmt(state.c, 3)}` : 'The Mandelbrot set';
  $('#observation').textContent = julia ? (preset ? preset.note : `Here ${sentence}.`) : state.link ? `The corner view shows the Julia set of c = ${cfmt(state.c, 3)} around z = ${cfmt(state.c, 3)}, at the same magnification.` : state.inset ? `Every point of the square is a parameter c. The corner view shows the Julia set of the ${canHover ? 'c under the pointer' : 'marked c'}.` : 'Every point of the square is a parameter c.';
  const turned = Math.round(((v.a * 180 / Math.PI) % 360 + 540) % 360 - 180);
  $('#stage-detail').textContent = `${zoomText(base.s / v.s)}${turned ? ` · turned ${String(turned).replace('-', '−')}°` : ''}${state.d === 2 ? '' : ` · d = ${state.d}`}`;

  // Legend.
  if (document.activeElement !== $('#c-re')) $('#c-re').value = trim(state.c[0], 6);
  if (document.activeElement !== $('#c-im')) $('#c-im').value = trim(state.c[1], 6);
  $('#c-kind').textContent = fate.type === 'escapes' ? 'outside M' : fate.type === 'cycle' ? 'in M' : 'in M, so far';
  // Ruelle's expansion is trusted only close to c = 0, where the neglected terms are small.
  const smallC = fate.type === 'cycle' && fate.period === 1 && abs(state.c) > 0 && abs(state.c) <= .1;
  $('#c-note').textContent = smallC ? `Ruelle, to second order${state.d === 2 ? '' : ` for d = ${state.d}`}: dim J ≈ ${ruelle(state.c, state.d).toFixed(4)}.` : julia ? (state.inset ? 'Type a value, or drag the mark in the corner view.' : 'Type a value to change the set.') : 'Type a value, or click the square.';
  $('#iter').value = state.iter; $('#iter-value').textContent = fmt(state.iter);
  $('#show-critical').checked = state.critical; $('#show-fixed').checked = state.fixed && state.d === 2; $('#show-fixed').disabled = state.d !== 2 || state.mode !== 'julia'; $('#show-inset').checked = state.inset;
  const fateEl = $('#fate'); fateEl.classList.toggle('bad', fate.type === 'escapes');
  fateEl.textContent = fate.type === 'cycle' ? `period ${fate.period}` : fate.type === 'escapes' ? 'escapes' : 'bounded';
  $('#fate-note').textContent = fate.type === 'cycle' ? (fate.abs < 1e-6 ? 'superattracting: the cycle contains 0, and its multiplier is 0' : `attracting, |λ| = ${trim(fate.abs, 3)}`) : fate.type === 'escapes' ? `after ${fmt(fate.n)} step${fate.n === 1 ? '' : 's'}: J is a Cantor dust` : 'no attracting cycle found';
  $('#stat-zoom').innerHTML = `magnification <strong>${zoomText(base.s / v.s)}</strong>`;
  $('#stat-abs').innerHTML = `|<i>c</i>| = <strong>${trim(abs(state.c), 4)}</strong>`;
  const limit = v.s <= MIN_SCALE * 1.0001;
  $('#view-hint').textContent = limit ? 'This is the largest magnification: single precision has no digits left.' : canHover ? 'Drag to move. To magnify, click the square, then turn the wheel.' : 'Pinch with two fingers to magnify. One finger scrolls the page.';
  $('#view-hint').classList.toggle('bad', limit);

  // Figures in the text that report on the current parameter.
  if (state.d === 2) {
    const p = pivot(), size = abs(p.lambda);
    $('#pivot-kind').textContent = `${p.name}, ${Math.abs(size - 1) < 1e-6 ? 'neutral' : size > 1 ? 'repelling' : 'attracting'}`;
    $('#pivot-point').textContent = cfmt(p.point); $('#pivot-lambda').textContent = cfmt(p.lambda); $('#pivot-abs').textContent = trim(size, 4);
    const turn = arg(p.lambda);
    $('#pivot-turn').textContent = Math.abs(turn) < 1e-9 ? 'none: λ is real and positive' : `${trim(turn * 180 / Math.PI, 1)}° = ${trim(turn / (2 * Math.PI), 3)} of a turn`;
  }
  const slider = $('#c-slider'), onAxis = state.d === 2 && Math.abs(state.c[1]) < 1e-12 && state.c[0] >= .15 && state.c[0] <= .4;
  if (onAxis) slider.value = state.c[0];
  const t = onAxis ? state.c[0] : Number(slider.value), out = t > .25 + 1e-12 ? escapeStep([0, 0], [t, 0], 1e6) : null;
  $('#c-slider-value').textContent = `c = ${t.toFixed(3)}`;
  $('#c-slider-fate').textContent = out === null ? 'stays bounded' : `escapes after ${fmt(out)} steps`;
  $('#c-slider-fate').classList.toggle('bad', out !== null);
  $('#c-slider-verdict').textContent = out === null ? (Math.abs(t - .25) < 1e-9 ? 'the set is in one piece, at the last possible value of c' : 'the set is in one piece') : 'the set is a Cantor dust';
  $('#degree').value = state.d; $('#degree-value').textContent = `d = ${state.d}`;
  // Chapter 1: how many steps of the orbit of z₀ the square shows.
  const shown = julia && state.z0 && !state.points ? orbit(state.z0, state.c, state.steps, state.d) : null;
  $('#orbit-steps').value = state.steps;
  $('#orbit-steps-value').textContent = state.steps === ORBIT_STEPS ? `all ${ORBIT_STEPS} steps` : `${state.steps} step${state.steps === 1 ? '' : 's'}`;
  $('#orbit-steps-note').textContent = shown ? orbitNote(shown) : 'Click the square to choose a starting point z₀. Then this slider steps through its orbit.';
  // Chapter 6: the multiplier μ of the fixed point α, and the parameter c that belongs to it.
  const turn = Number($('#mu-turn').value), length = Number($('#mu-size').value), cmu = cardioid(polar(length, 2 * Math.PI * turn)), fmu = criticalFate(cmu, {maxIter: 3000}), edge = Math.abs(length - 1) < 1e-9, inside = !edge && inCardioid(cmu);
  $('#mu-turn-value').textContent = `${turn.toFixed(3)} of a full turn${nearFraction(turn)}`; $('#mu-size-value').textContent = `|μ| = ${length.toFixed(2)}`;
  $('#mu-fate').textContent = inside ? 'spirals into α' : edge ? 'stays bounded' : fmu.type === 'cycle' ? `settles on a cycle of period ${fmu.period}` : fmu.type === 'escapes' ? `escapes after ${fmt(fmu.n)} steps` : 'stays bounded';
  $('#mu-fate').classList.toggle('bad', !inside && !edge && fmu.type === 'escapes');
  $('#mu-verdict').textContent = `c = ${cfmt(cmu, 3)}, ${inside ? 'inside the cardioid' : edge ? 'on the edge of the cardioid' : fmu.type === 'cycle' ? 'in a bulb' : fmu.type === 'escapes' ? 'outside M' : 'on the edge of M, as far as a computer can tell'}`;
  $$('#component-table tbody tr').forEach(row => row.classList.toggle('active', same(row.dataset.c.split(',').map(Number), state.c)));
  $$('.preset').forEach(b => { const active = b.dataset.preset === state.preset; b.classList.toggle('active', active); b.setAttribute('aria-pressed', active); });
  $$('[data-points]').forEach(b => b.setAttribute('aria-pressed', state.mode === 'julia' && Number(b.dataset.points) === state.points));
  $$('[data-z0]').forEach(b => b.setAttribute('aria-pressed', state.mode === 'julia' && !state.points && !!state.z0 && same(b.dataset.z0.split(',').map(Number), state.z0)));
  render(); inspect(null);
  clearTimeout(hashTimer); hashTimer = setTimeout(updateURL, 250);
}
// A sentence about the part of the orbit of z₀ that the square shows.
function orbitNote(points) {
  const n = points.length - 1, z = points[n], out = escapeStep(state.z0, state.c, Math.max(n, 1), state.d);
  const where = n === 0 ? `The orbit starts at z₀ = ${cfmt(z, 3)}.` : abs(z) > 1e3 ? `After ${n} steps the orbit is far away: z${sub(n)} is more than 1,000 from 0.` : `After ${n} step${n === 1 ? '' : 's'} the orbit is at z${sub(n)} = ${cfmt(z, 3)}, at distance ${trim(abs(z), 3)} from 0.`;
  return out === null || out > n ? where : out === 0 ? `${where} It starts outside the escape radius.` : `${where} It passed the escape radius at step ${out}.`;
}
// A turn close to a fraction with a small denominator is named, because a bulb is attached there.
function nearFraction(turn) {
  for (let q = 2; q <= 8; q++) for (let k = 1; k < q; k++) if (Math.abs(turn - k / q) < .0035 && gcd(k, q) === 1) return `, near ${k}/${q}`;
  return '';
}
const gcd = (a, b) => b ? gcd(b, a % b) : a;
// What the pointer is over: a starting point on a Julia set, a parameter on the Mandelbrot set.
function inspect(z) {
  const dotEl = $('#address-dot');
  if (!z) {
    const following = state.mode === 'julia' && state.z0 && !state.points;
    $('#address-label').textContent = following ? `z₀ = ${cfmt(state.z0, 3)}` : `c = ${cfmt(state.c)}`;
    $('#address-reason').textContent = state.mode === 'julia' ? (state.z0 && !state.points ? orbitSentence(state.z0) : canHover ? 'Move the pointer across the square to test starting points. Click to follow the orbit of one.' : 'Tap the square to follow an orbit.') : `${describe(fate)[0].toUpperCase()}${describe(fate).slice(1)}.`;
    dotEl.style.background = state.mode === 'julia' && state.z0 && !state.points && escapeStep(state.z0, state.c, state.iter, state.d) !== null ? 'var(--red)' : 'var(--blue)'; return;
  }
  if (state.mode === 'julia') {
    $('#address-label').textContent = `z₀ = ${cfmt(z, 3)}`; $('#address-reason').textContent = orbitSentence(z);
    dotEl.style.background = escapeStep(z, state.c, state.iter, state.d) === null ? 'var(--blue)' : 'var(--red)';
  } else {
    const f = criticalFate(z, {d: state.d, maxIter: 1500}), text = describe(f, 1500);
    $('#address-label').textContent = `c = ${cfmt(z, 4)}`; $('#address-reason').textContent = `${text[0].toUpperCase()}${text.slice(1)}.`;
    dotEl.style.background = f.type === 'escapes' ? 'var(--red)' : 'var(--blue)';
  }
}
function orbitSentence(z) {
  const n = escapeStep(z, state.c, state.iter, state.d);
  return n === null ? `After ${fmt(state.iter)} steps its orbit is still inside the escape radius. So the point is in K, as far as a computer can tell.` : n === 0 ? 'It starts outside the escape radius, so its orbit tends to infinity.' : `Its orbit leaves the escape radius at step ${fmt(n)} and tends to infinity.`;
}

// ---------- Changing the world ----------
function setC(c, {preset} = {}) { state.c = [c[0], c[1]]; state.preset = preset || presetFor(c); update(); }
function load(id, patch = {}) {
  const p = presets.find(q => q.id === id); if (!p) return;
  cancelAnimationFrame(animation); state.d = 2;
  Object.assign(state, {c: [...p.c], preset: p.id, hoverC: null}, patch); update();
}
// Centre the Julia view on a fixed point, ready to be magnified by its multiplier.
function aim(which) {
  state.pivot = which; state.fixed = true; state.mode = 'julia';
  // Start close enough for the linear part to dominate: the picture then repeats under each magnification.
  const p = pivot(); state.julia = {x: p.point[0], y: p.point[1], s: which === 'alpha' ? .12 : .3, a: 0};
}
const viewFrom = (list, fallback) => Array.isArray(list) ? {x: list[0], y: list[1], s: list[2], a: list[3] || 0} : fallback;
function applyScene(scene) {
  cancelAnimationFrame(animation); stopPlays();
  const p = presets.find(q => q.id === scene.preset);
  Object.assign(state, {mode: scene.mode, d: 2, c: p ? [...p.c] : [...scene.c], preset: p ? p.id : null, iter: scene.iter || 300,
    julia: viewFrom(scene.view, home('julia')), mandel: viewFrom(scene.viewM, home('mandel')), z0: scene.z0 ? [...scene.z0] : null, points: scene.points || 0,
    fixed: !!scene.fixed, critical: !!scene.critical, inset: !!scene.inset, link: !!scene.link, pivot: scene.pivot || 'beta', hoverC: null, seed: 2026, explored: false, steps: ORBIT_STEPS, filter: scene.filter !== false});
  if (!p) state.preset = presetFor(state.c);
  if (scene.pivot) aim(scene.pivot);
  update();
}
const snapshot = () => ({...state, c: [...state.c], julia: {...state.julia}, mandel: {...state.mandel}, z0: state.z0 && [...state.z0], hoverC: null});
const reading = () => createReading({
  apply: applyScene,
  capture: snapshot,
  restore: world => { cancelAnimationFrame(animation); stopPlays(); Object.assign(state, world); update(); },
  // A view the reader navigated to by hand is theirs: scrolling on does not throw it away.
  isOwn: () => state.explored,
  quiet: restored
});

// ---------- Moving the view ----------
function zoomBy(factor, anchor) {
  const v = view(), s = Math.min(MAX_SCALE, Math.max(MIN_SCALE, v.s / factor)), fixed = anchor || [v.x, v.y];
  v.x = fixed[0] + (v.x - fixed[0]) * s / v.s; v.y = fixed[1] + (v.y - fixed[1]) * s / v.s; v.s = s;
  if (s === MIN_SCALE && !warned) { warned = true; notify('This is the largest magnification. Single-precision arithmetic has no digits left.'); }
}
function animateTo(target, ms = 700, v = state.julia) {
  cancelAnimationFrame(animation);
  const from = {...v}, t0 = performance.now();
  if (reducedMotion) { Object.assign(v, target); update(); return; }
  const tick = now => {
    const u = Math.min(1, (now - t0) / ms), e = u * u * (3 - 2 * u);
    v.x = from.x + (target.x - from.x) * e; v.y = from.y + (target.y - from.y) * e; v.s = from.s * (target.s / from.s) ** e; v.a = from.a + (target.a - from.a) * e;
    update(); if (u < 1) animation = requestAnimationFrame(tick);
  };
  animation = requestAnimationFrame(tick);
}
// Magnify by the multiplier λ about the fixed point: scale by |λ| and turn by arg λ.
function magnifyByLambda(direction) {
  if (state.d !== 2) { notify('The fixed points α and β are defined only for the exponent d = 2.'); return; }
  state.mode = 'julia'; state.fixed = true;
  const p = pivot(), size = abs(p.lambda), v = state.julia;
  if (Math.abs(size - 1) < .02) { notify(`Here the multiplier at ${p.name} has length 1. Magnifying by it changes nothing.`); update(); return; }
  const s = v.s / size ** direction;
  if (s < MIN_SCALE || s > MAX_SCALE) { notify(s < MIN_SCALE ? 'This is the largest magnification. Single-precision arithmetic has no digits left.' : 'The square already shows the whole set.'); return; }
  animateTo({x: p.point[0], y: p.point[1], s, a: v.a - direction * arg(p.lambda)});
}
// Tan Lei's similarity at a Misiurewicz point c: magnify the map of parameters about c by the multiplier μ
// of the cycle on which the orbit of 0 lands. That is: scale by |μ| and turn by arg μ. The corner view
// shows the Julia set about z = c with the same scale and turn, so both pictures take the same step.
function magnifyByRatio(direction) {
  const found = state.d === 2 ? landing(state.c) : null;
  if (!found) { notify('This step needs a parameter whose orbit of 0 lands on a repelling cycle, such as c = i.'); return; }
  const v = state.mandel, size = abs(found.multiplier), s = v.s / size ** direction;
  if (s < MIN_SCALE || s > MAX_SCALE) { notify(s < MIN_SCALE ? 'This is the largest magnification. Single-precision arithmetic has no digits left.' : 'The square already shows the whole set.'); return; }
  state.mode = 'mandel';
  animateTo({x: state.c[0], y: state.c[1], s, a: v.a - direction * arg(found.multiplier)}, 700, v);
}
function resetView() { cancelAnimationFrame(animation); state[state.mode] = home(state.mode, state.d); state.explored = false; update(); }

const acts = {
  'lambda-in': () => magnifyByLambda(1),
  'lambda-out': () => magnifyByLambda(-1),
  'reset-view': resetView,
  'ratio-in': () => magnifyByRatio(1),
  'ratio-out': () => magnifyByRatio(-1),
  'show-m': () => { Object.assign(state, {mode: 'mandel', hoverC: null, link: false}); update(); },
  'demo-dendrite-raw': () => load('dendrite', {mode: 'julia', filter: false, z0: null, points: 0}),
  'demo-dendrite-de': () => load('dendrite', {mode: 'julia', filter: true, z0: null, points: 0})
};
$$('[data-act]').forEach(b => b.addEventListener('click', () => acts[b.dataset.act]()));
$$('[data-z0]').forEach(b => b.addEventListener('click', () => { Object.assign(state, {mode: 'julia', z0: b.dataset.z0.split(',').map(Number), points: 0}); update(); }));
$$('[data-points]').forEach(b => b.addEventListener('click', () => { Object.assign(state, {mode: 'julia', points: Number(b.dataset.points)}); if (!state.z0) state.z0 = [...firstStart]; update(); }));
$$('.act[data-load]').forEach(b => b.addEventListener('click', () => {
  const p = presets.find(q => q.id === b.dataset.load); state.c = [...p.c]; state.preset = p.id; state.d = 2;
  if (b.dataset.pivot) aim(b.dataset.pivot);
  update();
}));
$$('[data-view]').forEach(b => b.addEventListener('click', () => {
  const [x, y, s] = b.dataset.view.split(',').map(Number), c = centre([x, y], 3);
  Object.assign(state, {mode: 'mandel', mandel: {x, y, s, a: 0}, link: false, inset: true, hoverC: null}); setC(c);
}));

// ---------- Figures built from the presets ----------
function makePresets() {
  for (const p of presets) {
    const button = document.createElement('button'); button.className = 'preset'; button.dataset.preset = p.id;
    const thumb = paintCPU({mode: 'julia', c: p.c, d: 2, iter: 120, view: home('julia')}, 92).source; thumb.className = 'preset-thumb'; thumb.setAttribute('aria-hidden', 'true');
    const text = document.createElement('span'); text.innerHTML = `<span class="preset-name">${p.name}</span><small>c = ${cfmt(p.c, 3)}</small>`;
    button.title = p.note; button.append(thumb, text); button.addEventListener('click', () => load(p.id)); $('#presets').append(button);
  }
}
function makeComponents() {
  const rows = [['The main cardioid', 1, [0, 0]], ['The disc |c + 1| < ¼', 2, [-1, 0]], ['Bulb at angle 1/3', 3, bulbCentre(1, 3)], ['Bulb at angle 1/4', 4, bulbCentre(1, 4)], ['Bulb at angle 2/5', 5, bulbCentre(2, 5)], ['Bulb at angle 1/6', 6, bulbCentre(1, 6)], ['Small copy on the real axis', 3, centre([-1.75, 0], 3)]];
  $('#component-table tbody').innerHTML = rows.map(([name, period, c]) => `<tr data-c="${c.join(',')}"><th scope="row"><button data-centre="${c.join(',')}">${name}</button></th><td>${period}</td><td>${cfmt(c, 6)}</td></tr>`).join('');
  $$('[data-centre]').forEach(b => b.addEventListener('click', () => { state.hoverC = null; setC(b.dataset.centre.split(',').map(Number)); }));
}

// ---------- Controls ----------
$$('.mode-tabs button').forEach(b => {
  b.addEventListener('click', () => { cancelAnimationFrame(animation); state.mode = b.dataset.mode; state.hoverC = null; state.link = false; update(); });
  b.addEventListener('keydown', e => {
    if (!['ArrowLeft', 'ArrowRight', 'Home', 'End'].includes(e.key)) return; e.preventDefault();
    const tabs = $$('.mode-tabs button'), i = tabs.indexOf(b), next = e.key === 'Home' ? 0 : e.key === 'End' ? tabs.length - 1 : (i + (e.key === 'ArrowRight' ? 1 : -1) + tabs.length) % tabs.length;
    tabs[next].click(); tabs[next].focus();
  });
});
for (const id of ['c-re', 'c-im']) $(`#${id}`).addEventListener('change', () => {
  const re = Number($('#c-re').value), im = Number($('#c-im').value);
  if ($('#c-re').value.trim() === '' || $('#c-im').value.trim() === '' || !Number.isFinite(re) || !Number.isFinite(im) || Math.hypot(re, im) > 4) { $('#c-error').textContent = 'Type a number in each box. The length |c| can be at most 4.'; return; }
  $('#c-error').textContent = ''; state.hoverC = null; setC([re, im]);
});
$('#iter').addEventListener('input', e => { state.iter = Number(e.target.value); update(); });
$('#show-critical').addEventListener('change', e => { state.critical = e.target.checked; update(); });
$('#show-fixed').addEventListener('change', e => { state.fixed = e.target.checked; update(); });
$('#show-inset').addEventListener('change', e => { state.inset = e.target.checked; update(); });
$('#zoom-in').addEventListener('click', () => { zoomBy(2); state.explored = true; update(); });
$('#zoom-out').addEventListener('click', () => { zoomBy(.5); state.explored = true; update(); });
$('#reset-view').addEventListener('click', resetView);
$('#c-slider').addEventListener('input', e => { Object.assign(state, {mode: 'julia', d: 2, critical: true}); setC([Number(e.target.value), 0]); });
// Chapter 1: show only the first steps of the orbit of z₀.
$('#orbit-steps').addEventListener('input', e => {
  Object.assign(state, {mode: 'julia', points: 0, steps: Number(e.target.value)}); if (!state.z0) state.z0 = [.75, -.55];
  update();
});
// Chapter 6: choose the multiplier μ of the fixed point α; the parameter is c = μ/2 − μ²/4.
const setMu = () => {
  Object.assign(state, {mode: 'julia', d: 2, critical: true, inset: true, link: false, z0: null, points: 0, hoverC: null});
  setC(cardioid(polar(Number($('#mu-size').value), 2 * Math.PI * Number($('#mu-turn').value))));
};
$('#mu-turn').addEventListener('input', setMu); $('#mu-size').addEventListener('input', setMu);
$('#degree').addEventListener('input', e => {
  cancelAnimationFrame(animation); state.d = Number(e.target.value); state.julia = home('julia'); state.mandel = home('mandel', state.d); state.link = false; state.hoverC = null;
  if (state.d !== 2) state.fixed = false;
  state.preset = presetFor(state.c); update();
});

// Pointer: click chooses a point, drag moves the view, and in the corner map drag moves c itself.
const position = e => { const b = canvas.getBoundingClientRect(); return [(e.clientX - b.left) / b.width * W, (e.clientY - b.top) / b.height * W]; };
const touches = new Map(); let drag = null, pinch = null, hoverFrame = 0;
function choose(px, py) {
  const corner = inset();
  if (corner && inBox(px, py, corner.box)) {
    if (state.mode === 'julia') setC(fromPx(px, py, corner.spec.view, corner.box));
    else { state.mode = 'julia'; state.hoverC = null; state.link = false; update(); }
    return;
  }
  const z = fromPx(px, py);
  if (state.mode === 'julia') { state.z0 = z; update(); } else { state.hoverC = null; setC(z); }
}
canvas.addEventListener('pointerdown', e => {
  if (e.pointerType === 'touch') {
    touches.set(e.pointerId, position(e));
    if (touches.size === 2) { const [a, b] = [...touches.values()]; pinch = {distance: Math.hypot(a[0] - b[0], a[1] - b[1]), s: view().s}; drag = null; }
    else drag = {start: position(e), moved: false, touch: true};
    return;
  }
  if (e.button !== 0) return;
  const [px, py] = position(e), corner = inset(), v = view();
  drag = {start: [px, py], moved: false, centre: [v.x, v.y], inCorner: state.mode === 'julia' && corner && inBox(px, py, corner.box) ? corner : null};
  canvas.setPointerCapture(e.pointerId);
});
canvas.addEventListener('pointermove', e => {
  const [px, py] = position(e);
  if (e.pointerType === 'touch') {
    if (!touches.has(e.pointerId)) return;
    touches.set(e.pointerId, [px, py]);
    if (pinch && touches.size === 2) {
      const [a, b] = [...touches.values()], distance = Math.hypot(a[0] - b[0], a[1] - b[1]), v = view();
      zoomBy(v.s / Math.min(MAX_SCALE, Math.max(MIN_SCALE, pinch.s * pinch.distance / Math.max(distance, 1))), fromPx((a[0] + b[0]) / 2, (a[1] + b[1]) / 2));
      state.explored = true; update();
    } else if (drag && Math.hypot(px - drag.start[0], py - drag.start[1]) > 14) drag.moved = true;
    return;
  }
  if (drag) {
    const dx = px - drag.start[0], dy = py - drag.start[1];
    if (!drag.moved && Math.hypot(dx, dy) < 7) return;
    drag.moved = true;
    if (drag.inCorner) { setC(fromPx(Math.min(Math.max(px, drag.inCorner.box.x), drag.inCorner.box.x + drag.inCorner.box.size), Math.min(Math.max(py, drag.inCorner.box.y), drag.inCorner.box.y + drag.inCorner.box.size), drag.inCorner.spec.view, drag.inCorner.box)); return; }
    const v = view(), a = -2 * dx / W * v.s, b = 2 * dy / W * v.s, cos = Math.cos(v.a), sin = Math.sin(v.a);
    cancelAnimationFrame(animation); v.x = drag.centre[0] + a * cos - b * sin; v.y = drag.centre[1] + a * sin + b * cos;
    state.explored = true; canvas.classList.add('is-grabbing'); update(); return;
  }
  // Hovering: report on the point, and on the map preview its Julia set in the corner.
  cancelAnimationFrame(hoverFrame);
  hoverFrame = requestAnimationFrame(() => {
    const corner = inset();
    if (corner && inBox(px, py, corner.box)) { if (state.hoverC) { state.hoverC = null; render(); } inspect(null); return; }
    const z = fromPx(px, py);
    if (state.mode === 'mandel' && !state.link) { state.hoverC = z; render(); }
    inspect(z);
  });
});
const release = e => {
  canvas.classList.remove('is-grabbing');
  if (e.pointerType === 'touch') {
    const was = drag; touches.delete(e.pointerId); if (touches.size < 2) pinch = null;
    if (e.type === 'pointerup' && was && was.touch && !was.moved && touches.size === 0) choose(...was.start);
    if (touches.size === 0) drag = null;
    return;
  }
  if (drag && !drag.moved && e.type === 'pointerup') choose(...drag.start);
  drag = null;
};
canvas.addEventListener('pointerup', release); canvas.addEventListener('pointercancel', release);
canvas.addEventListener('pointerleave', () => { cancelAnimationFrame(hoverFrame); if (state.hoverC) { state.hoverC = null; render(); } inspect(null); });
// The wheel zooms only once the square has been clicked: until then it scrolls the page, as everywhere else.
canvas.addEventListener('wheel', e => {
  if (document.activeElement !== canvas) return;
  e.preventDefault(); const [px, py] = position(e);
  cancelAnimationFrame(animation); zoomBy(Math.exp(-e.deltaY * .0016), fromPx(px, py)); state.explored = true; update();
}, {passive: false});
canvas.addEventListener('keydown', e => {
  const v = view(), cos = Math.cos(v.a), sin = Math.sin(v.a), move = (a, b) => { v.x += .12 * v.s * (a * cos - b * sin); v.y += .12 * v.s * (a * sin + b * cos); };
  if (e.key === '+' || e.key === '=') zoomBy(1.5); else if (e.key === '-' || e.key === '_') zoomBy(1 / 1.5);
  else if (e.key === 'ArrowLeft') move(-1, 0); else if (e.key === 'ArrowRight') move(1, 0); else if (e.key === 'ArrowUp') move(0, 1); else if (e.key === 'ArrowDown') move(0, -1);
  else if (e.key === '0') { resetView(); e.preventDefault(); return; }
  else if (e.key === 'Escape') { state.z0 = null; update(); canvas.blur(); return; }
  else return;
  e.preventDefault(); cancelAnimationFrame(animation); state.explored = true; update();
});
$('#export').addEventListener('click', () => {
  render();
  const out = document.createElement('canvas'); out.width = 1280; out.height = 1400;
  const c = out.getContext('2d'); c.fillStyle = '#faf9f6'; c.fillRect(0, 0, 1280, 1400); c.drawImage(canvas, 80, 100, 1120, 1120);
  c.strokeStyle = '#b4b6b0'; c.strokeRect(80, 100, 1120, 1120);
  c.fillStyle = '#315eb4'; c.font = '22px GeistMono'; c.fillText('JULIA AND MANDELBROT SETS / SELF-SIMILARITY', 80, 60);
  const v = view();
  c.font = '19px GeistMono'; c.fillText(`${state.mode === 'julia' ? 'Julia set' : 'Mandelbrot set'} of z^${state.d} + c   |   c = ${cfmt(state.c, 6)}   |   ${describe(fate)}`.slice(0, 96), 80, 1280);
  c.fillStyle = '#56616a'; c.font = '17px Geist'; c.fillText(`Centre ${cfmt([v.x, v.y], 6)}, half-width ${v.s.toPrecision(4)}, up to ${state.iter} iterations per point`, 80, 1320);
  const a = document.createElement('a'); a.download = `${state.mode}-${state.preset || 'custom'}.png`; a.href = out.toDataURL('image/png'); a.click();
  notify('The image is saved, with its parameter and its view.');
});

// ---------- Reproducible local links ----------
function updateURL() {
  const j = state.julia, m = state.mandel, n = v => trim(v, 8);
  const params = new URLSearchParams({mode: state.mode, c: state.c.map(n).join(','), d: state.d, iter: state.iter, vj: [j.x, j.y, j.s, j.a].map(n).join(','), vm: [m.x, m.y, m.s, m.a].map(n).join(',')});
  history.replaceState(null, '', `${location.pathname}${location.search}#${params}`);
}
// Every user-controlled value is validated before it reaches the state.
function restoreURL() {
  try {
    const p = new URLSearchParams(location.hash.slice(1)); if (!p.has('c')) return false;
    const numbers = (key, count) => { const list = (p.get(key) || '').split(',').map(Number); return list.length === count && list.every(Number.isFinite) ? list : null; };
    const c = numbers('c', 2); if (!c || Math.hypot(...c) > 4) return false;
    const d = Number(p.get('d') || 2), iter = Number(p.get('iter') || 300);
    if (![2, 3, 4, 5].includes(d)) return false;
    state.d = d; state.c = c; state.preset = presetFor(c);
    if (['julia', 'mandel'].includes(p.get('mode'))) state.mode = p.get('mode');
    if (Number.isInteger(iter) && iter >= 50 && iter <= 1000) state.iter = iter;
    const ok = v => Math.abs(v[0]) <= 8 && Math.abs(v[1]) <= 8 && v[2] >= MIN_SCALE && v[2] <= MAX_SCALE, vj = numbers('vj', 4), vm = numbers('vm', 4) || numbers('vm', 3);
    state.julia = vj && ok(vj) ? {x: vj[0], y: vj[1], s: vj[2], a: vj[3]} : home('julia');
    state.mandel = vm && ok(vm) ? {x: vm[0], y: vm[1], s: vm[2], a: vm[3] || 0} : home('mandel', d);
    state.explored = true;
    return true;
  } catch { return false; }
}
// A slider that is being played stops when the reader does anything else, and when a new passage takes the square.
function stopPlays(keep) { $$('.play-button[aria-pressed="true"]').forEach(b => { if (b !== keep) b.click(); }); }
for (const type of ['pointerdown', 'click', 'input']) document.addEventListener(type, e => { if (e.isTrusted) stopPlays(e.target.closest?.('.play-button')); }, true);
const restored = restoreURL();
window.addEventListener('hashchange', () => { if (restoreURL()) update(); });
if (!gpu) notify('WebGL is not available in this browser. The processor computes the pictures, more coarsely.');
makePresets(); makeComponents(); playable();
// While a slider is being played the readout changes many times a second: it is not announced then.
const quiet = new MutationObserver(() => $('.inspector').setAttribute('aria-live', $('.play-button[aria-pressed="true"]') ? 'off' : 'polite'));
$$('.play-button').forEach(b => quiet.observe(b, {attributes: true, attributeFilter: ['aria-pressed']}));
update();
reading();
updateURL();
document.documentElement.dataset.ready = 'true';
