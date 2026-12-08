import {palette, followPalette} from '/experiments/palette.mjs';
import {quatJacobianSingularValues, bicomplexToIdempotent} from '/space/engine.mjs';
import {VERT_300, FRAG_300, VERT_100, FRAG_100} from './shaders.mjs';

const $ = s => document.querySelector(s);
const $$ = s => [...document.querySelectorAll(s)];

const reducedMotion = matchMedia('(prefers-reduced-motion: reduce)').matches;
const canvas = $('#quat-canvas');

const PRESETS = {
  coral:    {algebra: 0, c: [-0.20, 0.60, 0.20, 0.20], slice: 0.00, sliceMode: 0, yaw: 0.52, pitch: 0.32, dist: 2.75},
  ribbons:  {algebra: 0, c: [-0.40, 0.60, 0.00, 0.00], slice: 0.00, sliceMode: 0, yaw: 0.85, pitch: 0.28, dist: 2.75},
  feathers: {algebra: 0, c: [-0.12, 0.74, 0.15, -0.10], slice: 0.04, sliceMode: 0, yaw: 0.35, pitch: 0.36, dist: 2.65},
  bridges:  {algebra: 0, c: [-0.80, 0.156, 0.00, 0.00], slice: 0.00, sliceMode: 0, yaw: 0.65, pitch: 0.22, dist: 2.85},
  product:  {algebra: 1, c: [-0.50, 0.20, 0.25, -0.20], slice: 0.05, sliceMode: 0, yaw: 0.72, pitch: 0.38, dist: 2.75}
};

const state = {
  preset: 'coral',
  algebra: 0,
  c: [...PRESETS.coral.c],
  slice: 0.0,
  sliceMode: 0,
  pass: 0,
  palette: 0,
  iter: 14,
  shadowK: 16,
  aoStrength: 1.0,
  aa: 1,
  yaw: PRESETS.coral.yaw,
  pitch: PRESETS.coral.pitch,
  dist: PRESETS.coral.dist,
  velYaw: 0,
  velPitch: 0,
  animating: false,
  hudHidden: false,
  frame: 0
};

function parseHexUnit(cssColor, fallback) {
  const m = /^#([0-9a-f]{6})$/i.exec((cssColor || '').trim());
  if (m) { const n = parseInt(m[1], 16); return [((n >> 16) & 255) / 255, ((n >> 8) & 255) / 255, (n & 255) / 255]; }
  const rgb = /rgb\(\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)/i.exec(cssColor || '');
  return rgb ? [+rgb[1] / 255, +rgb[2] / 255, +rgb[3] / 255] : fallback;
}

// Initialize WebGL2 (with clean WebGL1 fallback).
let gl = canvas.getContext('webgl2', {antialias: false, alpha: false, preserveDrawingBuffer: true});
let isWebGL2 = !!gl;
if (!gl) {
  gl = canvas.getContext('webgl', {antialias: false, alpha: false, preserveDrawingBuffer: true});
}

let prog = null, uniforms = {}, buf = null, posLoc = -1;

function compile(type, src) {
  const s = gl.createShader(type);
  gl.shaderSource(s, src);
  gl.compileShader(s);
  if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(gl.getShaderInfoLog(s));
  return s;
}

function initGL() {
  if (!gl) {
    $('#quat-fallback').hidden = false;
    $('#quat-info').textContent = 'No WebGL · the numbers below still work';
    return;
  }
  try {
    const p = gl.createProgram();
    gl.attachShader(p, compile(gl.VERTEX_SHADER, isWebGL2 ? VERT_300 : VERT_100));
    gl.attachShader(p, compile(gl.FRAGMENT_SHADER, isWebGL2 ? FRAG_300 : FRAG_100));
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(gl.getProgramInfoLog(p));
    prog = p;
    buf = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
    posLoc = gl.getAttribLocation(prog, 'aPos');
    for (const name of ['uRes', 'uCamPos', 'uCamRight', 'uCamUp', 'uCamFwd', 'uC', 'uSlice', 'uShadowK', 'uAoStrength', 'uIter', 'uAlgebra', 'uSliceMode', 'uPass', 'uPalette', 'uAA', 'uFrame', 'uPaper', 'uInk', 'uBlue', 'uOchre']) {
      uniforms[name] = gl.getUniformLocation(prog, name);
    }
    $('#quat-info').textContent = `${isWebGL2 ? 'WebGL2' : 'WebGL1'} · drag to turn · wheel to zoom`;
  } catch (err) {
    gl = null;
    $('#quat-fallback').hidden = false;
    $('#quat-fallback').textContent = `The WebGL shader did not compile: ${err.message}`;
  }
}

let rafId = 0, coarseTimer = 0, lastTime = 0, sweepPhase = 0;

function render(scale = 1) {
  updateTelemetry();
  if (!gl || !prog || gl.isContextLost()) return;
  const cssW = canvas.clientWidth || 640;
  const dpr = Math.min(window.devicePixelRatio || 1, 1.5);
  const w = Math.max(160, Math.round(Math.min(cssW * dpr, 960) * scale));
  const h = Math.max(120, Math.round(w * 0.75));
  if (canvas.width !== w || canvas.height !== h) { canvas.width = w; canvas.height = h; }

  gl.viewport(0, 0, w, h);
  gl.useProgram(prog);
  gl.bindBuffer(gl.ARRAY_BUFFER, buf);
  gl.enableVertexAttribArray(posLoc);
  gl.vertexAttribPointer(posLoc, 2, gl.FLOAT, false, 0, 0);

  const cp = Math.cos(state.pitch), sp = Math.sin(state.pitch);
  const sy = Math.sin(state.yaw), cy = Math.cos(state.yaw);
  const ro = [state.dist * cp * sy, state.dist * sp, state.dist * cp * cy];
  const fwdLen = Math.hypot(ro[0], ro[1], ro[2]) || 1;
  const fwd = [-ro[0] / fwdLen, -ro[1] / fwdLen, -ro[2] / fwdLen];
  // right = normalize(cross(fwd, up=(0,1,0))) = normalize((-fwd.z, 0, fwd.x))
  const rx = -fwd[2], rz = fwd[0], rLen = Math.hypot(rx, rz) || 1;
  const right = [rx / rLen, 0, rz / rLen];
  const up = [
    right[1] * fwd[2] - right[2] * fwd[1],
    right[2] * fwd[0] - right[0] * fwd[2],
    right[0] * fwd[1] - right[1] * fwd[0]
  ];

  const pal = palette();
  gl.uniform2f(uniforms.uRes, w, h);
  gl.uniform3fv(uniforms.uCamPos, ro);
  gl.uniform3fv(uniforms.uCamRight, right);
  gl.uniform3fv(uniforms.uCamUp, up);
  gl.uniform3fv(uniforms.uCamFwd, fwd);
  gl.uniform4fv(uniforms.uC, state.c);
  gl.uniform1f(uniforms.uSlice, state.slice);
  gl.uniform1f(uniforms.uShadowK, state.shadowK);
  gl.uniform1f(uniforms.uAoStrength, state.aoStrength);
  gl.uniform1i(uniforms.uIter, state.iter);
  gl.uniform1i(uniforms.uAlgebra, state.algebra);
  gl.uniform1i(uniforms.uSliceMode, state.sliceMode);
  gl.uniform1i(uniforms.uPass, state.pass);
  gl.uniform1i(uniforms.uPalette, state.palette);
  gl.uniform1i(uniforms.uAA, scale < 1 ? 1 : state.aa);
  gl.uniform1i(uniforms.uFrame, state.frame++);
  gl.uniform3fv(uniforms.uPaper, parseHexUnit(pal.paper, [0.98, 0.976, 0.965]));
  gl.uniform3fv(uniforms.uInk, parseHexUnit(pal.ink, [0.12, 0.15, 0.18]));
  gl.uniform3fv(uniforms.uBlue, parseHexUnit(pal.blue, [0.18, 0.34, 0.65]));
  gl.uniform3fv(uniforms.uOchre, parseHexUnit(pal.ochre, [0.63, 0.30, 0.14]));

  gl.drawArrays(gl.TRIANGLES, 0, 3);
}

function requestRender(coarse = false) {
  if (!rafId) {
    rafId = requestAnimationFrame(() => {
      rafId = 0;
      render(coarse ? 0.62 : 1);
    });
  }
  clearTimeout(coarseTimer);
  if (coarse) coarseTimer = setTimeout(() => render(1), 150);
}

// Membership test for the Mandelbrot set: the orbit of 0 stays within radius 2 for 2000 steps.
// A numerical test, not a proof; it can be wrong very near the edge of M.
function seemsInMandelbrot([cx, cy]) {
  let x = 0, y = 0;
  for (let i = 0; i < 2000; i++) {
    const nx = x * x - y * y + cx; y = 2 * x * y + cy; x = nx;
    if (x * x + y * y > 4) return false;
  }
  return true;
}

function updateTelemetry() {
  if (state.algebra === 0) {
    const sv = quatJacobianSingularValues(state.c);
    const ratio = Math.abs(state.c[0]) > 1e-4 ? (sv[0] / sv[2]).toFixed(2) + '×' : '∞ (Re c = 0)';
    $('#t-1-k').textContent = 'Stretch factors of the derivative at c';
    $('#t-1').textContent = `${sv[0].toFixed(2)}, ${sv[2].toFixed(2)} (each twice)`;
    $('#t-2-k').textContent = 'Largest ÷ smallest stretch, |c|/|Re c|';
    $('#t-2').textContent = ratio;
    $('#t-3-k').textContent = 'Distance estimate';
    $('#t-3').textContent = 'Rule of thumb, not proved';
    $('#t-4-k').textContent = 'Symmetry';
    $('#t-4').textContent = 'Rotations that fix span{1, c}';
  } else {
    const [c1, c2] = bicomplexToIdempotent(state.c);
    const fmtC = ([a, b]) => `${a >= 0 ? '' : '−'}${Math.abs(a).toFixed(2)}${b >= 0 ? '+' : '−'}${Math.abs(b).toFixed(2)}i`;
    $('#t-1-k').textContent = 'First complex part c₁';
    $('#t-1').textContent = fmtC(c1);
    $('#t-2-k').textContent = 'Second complex part c₂';
    $('#t-2').textContent = fmtC(c2);
    const both = seemsInMandelbrot(c1) && seemsInMandelbrot(c2);
    $('#t-3-k').textContent = 'Distance estimate';
    $('#t-3').textContent = both ? 'Proved lower bound (c₁ and c₂ appear to lie in M)' : 'Not proved: c₁ or c₂ is outside M';
    $('#t-4-k').textContent = 'Shape';
    $('#t-4').textContent = 'K(c₁) × K(c₂), scaled by 1/√2';
  }
}

function syncUI() {
  const ids = ['cx', 'cy', 'cz', 'cw'];
  ids.forEach((id, i) => {
    $(`#${id}`).value = state.c[i];
    $(`#${id}-val`).textContent = state.c[i].toFixed(2);
  });
  $('#wslice').value = state.slice;
  $('#wslice-val').textContent = state.slice.toFixed(2);
  $('#qiter').value = state.iter; $('#qiter-val').textContent = String(state.iter);
  $('#qshadow').value = state.shadowK; $('#qshadow-val').textContent = String(state.shadowK);
  $('#qao').value = state.aoStrength; $('#qao-val').textContent = state.aoStrength.toFixed(1);

  $$('[data-algebra]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.algebra) === state.algebra));
  $$('[data-qpreset]').forEach(b => b.setAttribute('aria-pressed', b.dataset.qpreset === state.preset));
  $$('[data-slicemode]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.slicemode) === state.sliceMode));
  $$('[data-pass]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.pass) === state.pass));
  $$('[data-qpal]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.qpal) === state.palette));
  $$('[data-aa]').forEach(b => b.setAttribute('aria-pressed', Number(b.dataset.aa) === state.aa));
  $('#btn-animate').setAttribute('aria-pressed', state.animating);
  $('#btn-animate').textContent = state.animating ? 'Ⅱ Pause w' : '▷ Sweep w';
  $('#btn-hud').setAttribute('aria-pressed', state.hudHidden);
  $('#btn-hud').textContent = state.hudHidden ? 'Show panel (H)' : 'Hide panel (H)';
  $('#quat-layout').classList.toggle('hud-hidden', state.hudHidden);
}

// Smooth animation loop (for w-slice sweep and inertial orbit damping)
let loopId = 0;
function startLoop() {
  if (loopId) return;
  lastTime = performance.now();
  const tick = now => {
    const dt = Math.min(0.05, (now - lastTime) / 1000);
    lastTime = now;
    let moving = false;
    if (state.animating && !reducedMotion) {
      sweepPhase += dt * 0.75;
      state.slice = 0.34 * Math.sin(sweepPhase);
      state.yaw += dt * 0.24;
      $('#wslice').value = state.slice;
      $('#wslice-val').textContent = state.slice.toFixed(2);
      moving = true;
    }
    if (Math.abs(state.velYaw) > 1e-4 || Math.abs(state.velPitch) > 1e-4) {
      state.yaw += state.velYaw;
      state.pitch = Math.max(-1.25, Math.min(1.25, state.pitch + state.velPitch));
      state.velYaw *= Math.pow(0.04, dt);
      state.velPitch *= Math.pow(0.04, dt);
      moving = true;
    }
    if (moving) {
      render(state.animating ? 0.75 : 0.8);
      loopId = requestAnimationFrame(tick);
    } else {
      loopId = 0;
      render(1);
    }
  };
  loopId = requestAnimationFrame(tick);
}

// Pointer orbit & zoom controls
const pointers = new Map();
let pinchDist = 0;
canvas.addEventListener('pointerdown', e => {
  canvas.setPointerCapture(e.pointerId);
  pointers.set(e.pointerId, [e.clientX, e.clientY]);
  state.velYaw = state.velPitch = 0;
  if (pointers.size === 2) {
    const [a, b] = [...pointers.values()];
    pinchDist = Math.hypot(a[0] - b[0], a[1] - b[1]);
  }
});
canvas.addEventListener('pointermove', e => {
  const prev = pointers.get(e.pointerId);
  if (!prev) return;
  pointers.set(e.pointerId, [e.clientX, e.clientY]);
  if (pointers.size === 2) {
    const [a, b] = [...pointers.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]);
    if (pinchDist > 0) state.dist = Math.max(1.45, Math.min(4.6, state.dist * (pinchDist / d)));
    pinchDist = d;
    requestRender(true);
  } else {
    const dx = e.clientX - prev[0], dy = e.clientY - prev[1];
    state.velYaw = -dx * 0.006;
    state.velPitch = dy * 0.006;
    state.yaw += state.velYaw;
    state.pitch = Math.max(-1.25, Math.min(1.25, state.pitch + state.velPitch));
    requestRender(true);
  }
});
const endPointer = e => {
  if (!pointers.delete(e.pointerId)) return;
  pinchDist = 0;
  if (!pointers.size && !reducedMotion && (Math.abs(state.velYaw) > 0.001 || Math.abs(state.velPitch) > 0.001)) {
    startLoop();
  } else if (!pointers.size) {
    render(1);
  }
};
canvas.addEventListener('pointerup', endPointer);
canvas.addEventListener('pointercancel', endPointer);
canvas.addEventListener('wheel', e => {
  e.preventDefault();
  state.dist = Math.max(1.45, Math.min(4.6, state.dist * Math.exp(e.deltaY * 0.0012)));
  requestRender(true);
}, {passive: false});
canvas.addEventListener('dblclick', () => {
  const p = PRESETS[state.preset] || PRESETS.coral;
  state.yaw = p.yaw; state.pitch = p.pitch; state.dist = p.dist; state.velYaw = state.velPitch = 0;
  render(1);
});

// UI bindings
$$('[data-algebra]').forEach(b => b.addEventListener('click', () => { state.algebra = Number(b.dataset.algebra); syncUI(); render(1); }));
$$('[data-qpreset]').forEach(b => b.addEventListener('click', () => {
  const key = b.dataset.qpreset, p = PRESETS[key];
  Object.assign(state, {preset: key, algebra: p.algebra, c: [...p.c], slice: p.slice, sliceMode: p.sliceMode, yaw: p.yaw, pitch: p.pitch, dist: p.dist, velYaw: 0, velPitch: 0});
  syncUI(); render(1);
}));
$$('[data-slicemode]').forEach(b => b.addEventListener('click', () => { state.sliceMode = Number(b.dataset.slicemode); syncUI(); render(1); }));
$$('[data-pass]').forEach(b => b.addEventListener('click', () => { state.pass = Number(b.dataset.pass); syncUI(); render(1); }));
$$('[data-qpal]').forEach(b => b.addEventListener('click', () => { state.palette = Number(b.dataset.qpal); syncUI(); render(1); }));
$$('[data-aa]').forEach(b => b.addEventListener('click', () => { state.aa = Number(b.dataset.aa); syncUI(); render(1); }));

['cx', 'cy', 'cz', 'cw'].forEach((id, i) => {
  $(`#${id}`).addEventListener('input', e => {
    state.c[i] = Number(e.target.value);
    state.preset = '';
    syncUI(); requestRender(true);
  });
});
$('#wslice').addEventListener('input', e => { state.slice = Number(e.target.value); syncUI(); requestRender(true); });
$('#qiter').addEventListener('input', e => { state.iter = Number(e.target.value); syncUI(); requestRender(true); });
$('#qshadow').addEventListener('input', e => { state.shadowK = Number(e.target.value); syncUI(); requestRender(true); });
$('#qao').addEventListener('input', e => { state.aoStrength = Number(e.target.value); syncUI(); requestRender(true); });

$('#btn-animate').addEventListener('click', () => {
  if (reducedMotion) {
    state.slice = state.slice > 0.1 ? -0.22 : 0.22;
    syncUI(); render(1); return;
  }
  state.animating = !state.animating;
  syncUI();
  if (state.animating) startLoop();
});
$('#btn-random').addEventListener('click', () => {
  // Sample near the interesting quaternion / bicomplex boundary shell
  const ang = Math.random() * 2 * Math.PI, r = 0.55 + Math.random() * 0.35;
  state.c = [
    +(-0.65 + Math.random() * 0.65).toFixed(2),
    +(r * Math.cos(ang)).toFixed(2),
    +(r * Math.sin(ang) * 0.65).toFixed(2),
    +((Math.random() - 0.5) * 0.55).toFixed(2)
  ];
  state.preset = '';
  syncUI(); render(1);
});
$('#btn-reset').addEventListener('click', () => {
  const p = PRESETS.coral;
  Object.assign(state, {preset: 'coral', algebra: p.algebra, c: [...p.c], slice: p.slice, sliceMode: p.sliceMode, pass: 0, yaw: p.yaw, pitch: p.pitch, dist: p.dist, animating: false, velYaw: 0, velPitch: 0});
  syncUI(); render(1);
});
$('#btn-hud').addEventListener('click', () => {
  state.hudHidden = !state.hudHidden;
  syncUI();
  setTimeout(() => render(1), 20);
});
$('#btn-export').addEventListener('click', () => {
  render(1);
  const a = document.createElement('a');
  a.download = `${state.algebra === 0 ? 'quaternion' : 'bicomplex'}-julia-w${state.slice.toFixed(2)}.png`;
  a.href = canvas.toDataURL('image/png');
  a.click();
});

document.addEventListener('keydown', e => {
  if (e.target.matches('input, select, textarea, button')) return;
  if (e.key === 'h' || e.key === 'H') { e.preventDefault(); $('#btn-hud').click(); }
  else if (e.key === ' ') { e.preventDefault(); $('#btn-animate').click(); }
});

new ResizeObserver(() => render(1)).observe(canvas);
initGL();
syncUI();
followPalette(() => render(1));
