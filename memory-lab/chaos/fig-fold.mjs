// Figure of the exhibit "fold": a square and its images under the Hénon or the Ikeda map, the attractor, and a magnified frame.
import {$, $$, fmt, BLUE, OCHRE, PAPER, reducedMotion} from '../book.mjs';
import {plot, pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {MAPS, HENON, IKEDA, HENON_FRAMES, HENON_TRAP, determinant, areaFactor, squareImage, polygonLength, squareIsSafe,
  henonFixedPoints, ikedaFixedPoint, accumulate, settle, lyapunov} from './engine-fold.mjs';

export const TOTAL = 2e7;                     // points of the orbit for one picture of the attractor
const STEPS = 10;                             // the largest number of whole steps
const W = 640, H = 880, X0 = 20, PW = 600;
const TOP = {y: 34, h: 540}, ZOOM = {y: 616, h: 240};
// The overview of each map: equal scales on both axes, wide enough for the parts of a step.
const VIEW = {henon: [-1.61, 1.61, -1.45, 1.45], ikeda: [-2, 2, -2.6, 1]};
const SIDE = {henon: .1, ikeda: .2}, MOVE = .02;
const rgbOf = hex => [1, 3, 5].map(i => parseInt(hex.slice(i, i + 2), 16));
const minus = s => String(s).replace(/-/g, '−');
const SUP = n => String(n).replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);

// The magnified frames: Hénon's own three, or three around the fixed point of the Ikeda map, each 6 times smaller.
function frames(kind, p) {
  if (kind === 'henon') return HENON_FRAMES;
  const [cx, cy] = ikedaFixedPoint(p);
  return [.4, .4 / 6, .4 / 36].map(w => [cx - w / 2, cx + w / 2, cy - w / 5, cy + w / 5]);
}
const centre = (kind, p) => kind === 'henon' ? henonFixedPoints(p)[0] : ikedaFixedPoint(p);
const raster = ([x0, x1, y0, y1], h) => ({x0, x1, y0, y1, w: PW, h, counts: new Uint32Array(PW * h), hits: 0});

export function build(el) {
  const canvas = $('#fold-canvas', el), ctx = canvas.getContext('2d');
  const state = {kind: 'henon', show: 'images', k: 9, zoom: 1, u: IKEDA.u};
  let p = HENON, square = null, outline = null, lengths = [], orbit = null, rasters = null, job = 0, timer = 0, lyap = null;
  const layers = [document.createElement('canvas'), document.createElement('canvas')];
  const tints = [document.createElement('canvas'), document.createElement('canvas')];
  for (const pair of [layers, tints]) { pair[0].width = PW; pair[0].height = TOP.h; pair[1].width = PW; pair[1].height = ZOOM.h; }

  const view = () => VIEW[state.kind];
  const frame = () => frames(state.kind, p)[state.zoom - 1];
  // map coordinates of a panel: [x0, x1, y0, y1] into the pixels of the panel at (X0, top)
  const mapper = ([x0, x1, y0, y1], top, h) => ({px: x => X0 + (x - x0) / (x1 - x0) * PW, py: y => top + (y1 - y) / (y1 - y0) * h, scale: PW / (x1 - x0)});

  // ---- the orbit, counted into two rasters over many frames
  function restartOrbit() {
    const id = ++job; clearTimeout(timer);
    rasters = [raster(view(), TOP.h), raster(frame(), ZOOM.h)];
    const [x, y] = settle(state.kind, p); orbit = {x, y, n: 0};
    let shown = 0;
    const slice = () => {
      if (id !== job) return;
      if (!visible.has(el)) { timer = setTimeout(slice, 200); return; }
      const until = performance.now() + 9, per = state.kind === 'henon' ? 100000 : 40000;
      while (orbit.n < TOTAL && performance.now() < until) accumulate(state.kind, p, orbit, Math.min(per, TOTAL - orbit.n), rasters);
      const done = orbit.n >= TOTAL, now = performance.now();
      // With reduced motion the picture is drawn once at the start and then at the end.
      if (done || (!reducedMotion && now - shown > 100)) { shown = now; paintLayers(); draw(); }
      report();
      if (!done) timer = setTimeout(slice, 0);
    };
    paintLayers(); draw(); report();
    timer = setTimeout(slice, 0);
  }
  // Each raster becomes an image: a pixel with more points is darker, on a logarithmic scale.
  function paintLayers() {
    rasters.forEach((r, i) => {
      const c = layers[i].getContext('2d'), img = c.createImageData(r.w, r.h), data = img.data;
      let top = 1, used = 0; for (const v of r.counts) { if (v > top) top = v; if (v) used++; }
      // a few occupied pixels, as for a cycle, are drawn larger so that they can be seen
      const log = Math.log(top + 1), grow = used < 300 ? 3 : used < 3000 ? 1 : 0;
      for (let j = 0; j < r.counts.length; j++) {
        const v = r.counts[j]; if (!v) continue;
        const alpha = Math.round(255 * Math.min(1, .42 + .58 * Math.log(v + 1) / log)), x = j % r.w, y = (j - x) / r.w;
        for (let dy = -grow; dy <= grow; dy++) for (let dx = -grow; dx <= grow; dx++) {
          const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= r.w || Y >= r.h) continue;
          const at = 4 * (Y * r.w + X) + 3; if (data[at] < alpha) data[at] = alpha;
        }
      }
      c.putImageData(img, 0, 0);
    });
  }
  // the images painted in one colour: the alpha of the layer is kept, the colour is replaced
  function stamp(i, colour, alpha, top) {
    ctx.save(); ctx.globalAlpha = alpha;
    const t = tints[i], tc = t.getContext('2d'); tc.globalCompositeOperation = 'copy'; tc.drawImage(layers[i], 0, 0); tc.globalCompositeOperation = 'source-in'; tc.fillStyle = colour; tc.fillRect(0, 0, PW, t.height);
    ctx.drawImage(t, X0, top); ctx.restore();
  }

  // ---- the square and its images
  function placeSquare(cx, cy) {
    if (!squareIsSafe(state.kind, p, cx, cy, square.side)) return false;
    const [x0, x1, y0, y1] = view(), h = square.side / 2;
    if (cx - h < x0 || cx + h > x1 || cy - h < y0 || cy + h > y1) return false;
    square.cx = cx; square.cy = cy; return true;
  }
  function trace() {
    const v = mapper(view(), TOP.y, TOP.h), f = frame(), z = mapper(f, ZOOM.y, ZOOM.h);
    // one outline serves both panels: it is finer inside the frame
    outline = squareImage(state.kind, p, state.k, square, {tol: 1.2 / v.scale, box: f, boxTol: 1 / z.scale});
  }
  // the length of the outline after 0, 1, …, 10 whole steps, for the plot; one step for each animation frame
  function measureSteps() {
    const id = job + ':' + square.cx + ':' + square.cy, tol = 1.2 / mapper(view(), TOP.y, TOP.h).scale, start = 4 * square.side;
    lengths = []; lengths.id = id;
    const next = () => {
      if (lengths.id !== id) return;
      const n = lengths.length; lengths.push(polygonLength(squareImage(state.kind, p, 3 * n, square, {tol})) / start);
      report();
      if (lengths.length <= STEPS) requestAnimationFrame(next);
    };
    requestAnimationFrame(next);
  }

  function draw() {
    const v = mapper(view(), TOP.y, TOP.h), f = frame(), z = mapper(f, ZOOM.y, ZOOM.h), images = state.show === 'images';
    ctx.globalAlpha = 1; ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.font = '21px Geist, sans-serif'; ctx.textAlign = 'left'; ctx.fillStyle = MUTED;
    ctx.fillText(images ? 'The square and its image' : 'The attractor', X0, 24);
    ctx.fillText(`The ochre frame, magnified ${fmt(Math.round((view()[1] - view()[0]) / (f[1] - f[0])))} times`, X0, ZOOM.y - 11);
    // frames of the two panels, and the axes through 0
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.strokeRect(X0 + .5, TOP.y + .5, PW - 1, TOP.h - 1); ctx.strokeRect(X0 + .5, ZOOM.y + .5, PW - 1, ZOOM.h - 1);
    ctx.beginPath(); ctx.moveTo(v.px(0), TOP.y); ctx.lineTo(v.px(0), TOP.y + TOP.h); ctx.moveTo(X0, v.py(0)); ctx.lineTo(X0 + PW, v.py(0)); ctx.stroke();
    // the attractor: blue when it is the subject, faint grey behind the images
    stamp(0, images ? MUTED : BLUE, images ? .45 : 1, TOP.y);
    stamp(1, images ? MUTED : BLUE, images ? .45 : 1, ZOOM.y);
    // Hénon's trapping region
    if (state.kind === 'henon') {
      ctx.save(); ctx.setLineDash([5, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath();
      HENON_TRAP.forEach(([x, y], i) => i ? ctx.lineTo(v.px(x), v.py(y)) : ctx.moveTo(v.px(x), v.py(y))); ctx.closePath(); ctx.stroke(); ctx.restore();
    }
    if (images) {
      // where the square started, then its image
      if (state.k) { ctx.save(); ctx.setLineDash([3, 3]); ctx.strokeStyle = rgb(INK); ctx.lineWidth = 1; const h = square.side / 2; ctx.strokeRect(v.px(square.cx - h), v.py(square.cy + h), 2 * h * v.scale, 2 * h * (TOP.h / (view()[3] - view()[2]))); ctx.restore(); }
      shape(outline, v, [X0, TOP.y, PW, TOP.h]);
      shape(outline, z, [X0, ZOOM.y, PW, ZOOM.h]);
    }
    // the fixed point: a small ring
    const [fx, fy] = centre(state.kind, p);
    for (const [m, top, h] of [[v, TOP.y, TOP.h], [z, ZOOM.y, ZOOM.h]]) {
      ctx.save(); ctx.beginPath(); ctx.rect(X0, top, PW, h); ctx.clip();
      ctx.strokeStyle = rgb(INK); ctx.lineWidth = 1.3; ctx.beginPath(); ctx.arc(m.px(fx), m.py(fy), 4, 0, 2 * Math.PI); ctx.stroke(); ctx.restore();
    }
    // the frame in the overview, at least 8 pixels wide, and the lines that lead to its magnified view
    const bx0 = v.px(f[0]), bx1 = v.px(f[1]), by0 = v.py(f[3]), by1 = v.py(f[2]), cx = (bx0 + bx1) / 2, cy = (by0 + by1) / 2;
    const hw = Math.max(4, (bx1 - bx0) / 2), hh = Math.max(4 / 2.5, (by1 - by0) / 2);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(cx - hw, cy + hh); ctx.lineTo(X0, ZOOM.y); ctx.moveTo(cx + hw, cy + hh); ctx.lineTo(X0 + PW, ZOOM.y); ctx.stroke();
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5; ctx.strokeRect(cx - hw, cy - hh, 2 * hw, 2 * hh); ctx.strokeRect(X0 + .75, ZOOM.y + .75, PW - 1.5, ZOOM.h - 1.5);
    // the numbers at the edges of the two panels
    ctx.font = '18px Geist, sans-serif'; ctx.fillStyle = MUTED;
    const [x0, x1, y0, y1] = view(), tick = t => minus(t);
    ctx.textAlign = 'center';
    for (const t of [-1, 0, 1]) if (t > x0 && t < x1) ctx.fillText(tick(t), v.px(t) + (t ? 0 : 10), TOP.y + TOP.h - 8);
    ctx.textAlign = 'left';
    for (const t of [-2, -1, 1]) if (t > y0 && t < y1) ctx.fillText(tick(t), X0 + 6, v.py(t) - 5);
    const digits = Math.max(2, Math.ceil(-Math.log10(f[1] - f[0])) + 2), num = t => minus(t.toFixed(digits));
    ctx.textAlign = 'left'; ctx.fillText(num(f[0]), X0, ZOOM.y + ZOOM.h + 21);
    ctx.textAlign = 'right'; ctx.fillText(num(f[1]), X0 + PW, ZOOM.y + ZOOM.h + 21);
    ctx.textAlign = 'center'; ctx.fillText('x →', X0 + PW / 2, ZOOM.y + ZOOM.h + 21);
    ctx.textAlign = 'left'; ctx.fillText(`y from ${num(f[2])} to ${num(f[3])}`, X0 + 7, ZOOM.y + 21);
  }
  const rgb = c => `rgb(${c.join(',')})`;
  // an outline, filled lightly and drawn in blue, clipped to its panel
  function shape(o, m, [x, y, w, h]) {
    if (!o || !o.count) return;
    ctx.save(); ctx.beginPath(); ctx.rect(x, y, w, h); ctx.clip();
    ctx.beginPath();
    for (let i = 0; i < o.count; i++) { const X = m.px(o.xs[i]), Y = m.py(o.ys[i]); if (i) ctx.lineTo(X, Y); else ctx.moveTo(X, Y); }
    ctx.closePath(); ctx.fillStyle = `rgba(${rgbOf(BLUE).join(',')},.22)`; ctx.fill('nonzero');
    ctx.strokeStyle = BLUE; ctx.lineWidth = 1.2; ctx.lineJoin = 'round'; ctx.stroke(); ctx.restore();
  }

  // ---- the side: slider texts, readings and the plot
  function stepText(k) {
    const n = Math.floor(k / 3), j = k % 3, names = MAPS[state.kind].names;
    return j === 0 ? `n = ${n}` : `n = ${n}, then ${names.slice(0, j).join(' and ')}`;
  }
  function report() {
    const det = determinant(state.kind, p), names = MAPS[state.kind].names, kind = state.kind;
    $('#fold-k-value', el).textContent = stepText(state.k);
    $('#fold-zoom-value', el).textContent = `${fmt(Math.round((view()[1] - view()[0]) / (frame()[1] - frame()[0])))} times`;
    $('#fold-u-value', el).textContent = `u = ${p.u !== undefined ? p.u.toFixed(3) : ''}`;
    $('#fold-u-row', el).hidden = kind !== 'ikeda'; $('#fold-u', el).hidden = kind !== 'ikeda';
    $('#fold-what', el).innerHTML = kind === 'henon'
      ? 'The Hénon map (<i>x</i>, <i>y</i>) ↦ (1 − <i>a</i><i>x</i>² + <i>y</i>, <i>b</i><i>x</i>) with <i>a</i> = 1.4 and <i>b</i> = 0.3. One step is three parts: fold, squeeze, flip.'
      : 'The Ikeda map: turn the point about 0 by the angle <i>t</i> = 0.4 − 6/(1 + <i>x</i>² + <i>y</i>²), shrink by the factor <i>u</i>, shift by 1 to the right.';
    const area = areaFactor(kind, p, state.k), n = Math.floor(state.k / 3);
    $('#fold-area', el).textContent = state.k % 3 ? area.toPrecision(3) : `${kind === 'henon' ? '0.3' : '(' + (p.u * p.u).toFixed(4).replace(/0+$/, '') + ')'}${SUP(n)} = ${area < 1e-3 ? area.toExponential(2).replace('e-', ' × 10^-') : area.toPrecision(3)}`.replace(/10\^-(\d+)/, (_, e) => '10⁻' + SUP(e));
    $('#fold-length', el).textContent = outline ? (polygonLength(outline) / (4 * square.side)).toFixed(1) : '…';
    $('#fold-points', el).textContent = orbit.n >= TOTAL ? fmt(orbit.n) : `counting, ${Math.round(100 * orbit.n / TOTAL)}%`;
    $('#fold-hits', el).textContent = fmt(rasters[1].hits);
    $('#fold-lyap', el).textContent = minus(lyap.largest.toFixed(3));
    $('#fold-sum-label', el).innerHTML = `Sum of the two exponents, ${kind === 'henon' ? 'ln |−<i>b</i>|' : 'ln <i>u</i>²'}`;
    $('#fold-sum', el).textContent = minus(Math.log(Math.abs(det)).toFixed(3));
    pressed($$('[data-map]', el), b => b.dataset.map === kind); pressed($$('[data-show]', el), b => b.dataset.show === state.show);
    // the plot: log10 of the area (exact) and of the length (measured) after whole steps
    const lg = Math.log10, areaPts = Array.from({length: STEPS + 1}, (_, s) => [s, s * lg(Math.abs(det))]);
    const lenPts = lengths.map((l, s) => [s, lg(l)]), now = state.k / 3;
    const marks = [{x: now, y: lg(area), colour: OCHRE}];
    if (state.k % 3 === 0 && lengths[n] !== undefined) marks.push({x: n, y: lg(lengths[n]), colour: OCHRE});
    plot($('#fold-plot', el), [...lenPts.map(([x, y]) => ({x, y, colour: MUTED, small: true})), ...marks], {
      curves: [{points: areaPts, colour: BLUE, width: 1.4}, {points: lenPts, colour: MUTED, width: 1}],
      xrange: [0, STEPS], yrange: [-6, 3], xlabel: 'steps n', ylabel: 'log₁₀ of area (blue), of length (grey)',
      xticks: [0, 2, 4, 6, 8, 10].map(at => ({at, label: String(at)})), yticks: [-6, -4, -2, 0, 2].map(at => ({at, label: minus(at)}))
    });
    el.dataset.state = orbit.n >= TOTAL && lengths.length === STEPS + 1 ? 'done' : 'working';
  }

  // ---- changes
  function setMap(kind) {
    state.kind = kind; p = kind === 'henon' ? HENON : {u: state.u};
    const [cx, cy] = centre(kind, p); square = {cx, cy, side: SIDE[kind]};
    lyap = lyapunov(kind, p); trace(); restartOrbit(); measureSteps();
  }
  function moveSquare(cx, cy) { if (!placeSquare(cx, cy)) return; trace(); draw(); measureSteps(); report(); }

  $$('[data-map]', el).forEach(b => b.addEventListener('click', () => { if (b.dataset.map !== state.kind) setMap(b.dataset.map); }));
  $$('[data-show]', el).forEach(b => b.addEventListener('click', () => { state.show = b.dataset.show; draw(); report(); }));
  $('#fold-k', el).addEventListener('input', e => { const k = Math.round(Number(e.target.value)); if (k === state.k) return; state.k = k; trace(); draw(); report(); });
  $('#fold-zoom', el).addEventListener('input', e => { const z = Math.round(Number(e.target.value)); if (z === state.zoom) return; state.zoom = z; trace(); restartOrbit(); });
  $('#fold-u', el).addEventListener('input', e => {
    const u = Number(e.target.value); if (u === state.u) return; state.u = u; p = {u};
    lyap = lyapunov('ikeda', p); if (!placeSquare(square.cx, square.cy)) { const [cx, cy] = centre('ikeda', p); placeSquare(cx, cy); }
    trace(); restartOrbit(); measureSteps();
  });
  $('#fold-reset', el).addEventListener('click', () => { const [cx, cy] = centre(state.kind, p); state.show = 'images'; moveSquare(cx, cy); });
  // Drag in the upper panel to move the square; the arrow keys move it too.
  const toMap = e => {
    const r = canvas.getBoundingClientRect(), x = (e.clientX - r.left) * W / r.width, y = (e.clientY - r.top) * H / r.height, [x0, x1, y0, y1] = view();
    if (x < X0 || x > X0 + PW || y < TOP.y || y > TOP.y + TOP.h) return null;
    return [x0 + (x - X0) / PW * (x1 - x0), y1 - (y - TOP.y) / TOP.h * (y1 - y0)];
  };
  let dragging = false;
  canvas.addEventListener('pointerdown', e => { const at = toMap(e); if (!at) return; dragging = true; canvas.setPointerCapture(e.pointerId); if (state.show !== 'images') { state.show = 'images'; } moveSquare(...at); });
  canvas.addEventListener('pointermove', e => { if (!dragging) return; const at = toMap(e); if (at) moveSquare(...at); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { dragging = false; });
  canvas.addEventListener('keydown', e => {
    const d = {ArrowLeft: [-MOVE, 0], ArrowRight: [MOVE, 0], ArrowUp: [0, MOVE], ArrowDown: [0, -MOVE]}[e.key]; if (!d) return;
    e.preventDefault(); moveSquare(square.cx + d[0], square.cy + d[1]);
  });
  setMap('henon');
}
