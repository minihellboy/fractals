// Exhibit 6 of "Fractals with data": subdivision curves, and the two maps that draw one piece of them.
import {$, $$, fmt, reducedMotion, BLUE, OCHRE, PAPER} from '../book.mjs';
import {plot, pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {W_STAR, subdivide, record, splinePoint, windowAt, windowMatrices, applyMatrix, windows, hullTriangle, planeMaps, images, boxCounts, boxSlope} from './engine-subdivide.mjs';

// The control polygon at the start, in the unit square with y downwards. With w = 0.3 its curve stays inside the square.
const START = [[.2, .51], [.3, .22], [.52, .33], [.74, .21], [.81, .5], [.64, .72], [.35, .73]];
const SHOWN = 7;      // the picture draws up to this step
const DEEP = 12;      // the readings follow the polygons up to this step
const WHOLE = {x: .5, y: .5, half: .5};   // the view that shows the whole unit square
// The colours of the book with the opacity a.
const fade = (hex, a) => `rgba(${[1, 3, 5].map(k => parseInt(hex.slice(k, k + 2), 16)).join(',')},${a})`;
const ink = a => `rgba(${INK.join(',')},${a})`, blue = a => fade(BLUE, a), ochre = a => fade(OCHRE, a);

export function build(el) {
  const canvas = $('#subdivide-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width;
  const state = {points: START.map(p => [...p]), kind: 'corner', w: 1 / 16, steps: 4, maps: false, selected: 1, drag: false};
  const scheme = () => state.kind === 'four' ? {kind: 'four', w: state.w} : {kind: 'corner'};
  // The canvas shows the square with the centre (view.x, view.y) and the half side view.half.
  let view = WHOLE, moving = 0;
  const px = p => [((p[0] - view.x) / (2 * view.half) + .5) * W, ((p[1] - view.y) / (2 * view.half) + .5) * W];

  function path(points, closed) {
    ctx.beginPath(); points.forEach((p, k) => { const [x, y] = px(p); if (k) ctx.lineTo(x, y); else ctx.moveTo(x, y); }); if (closed) ctx.closePath();
  }
  const stroke = (points, colour, width, {closed = false, dash = []} = {}) => { ctx.setLineDash(dash); ctx.strokeStyle = colour; ctx.lineWidth = width; path(points, closed); ctx.stroke(); ctx.setLineDash([]); };
  const dot = (p, r, fill, line, width = 1.5) => { const [x, y] = px(p); ctx.beginPath(); ctx.arc(x, y, r, 0, 2 * Math.PI); if (fill) { ctx.fillStyle = fill; ctx.fill(); } if (line) { ctx.strokeStyle = line; ctx.lineWidth = width; ctx.stroke(); } };

  // The piece at the selected point, in two colours, with the two maps that cut it into its halves.
  // Returns the control points that fix the piece, or null if they fix no maps of the plane.
  function drawMaps() {
    const s = scheme(), i = state.selected, n = state.points.length, window = windowAt(state.points, s, i);
    if (s.kind === 'corner') {
      // The triangle M, B, N holds the arc. Its images under all compositions of `depth` maps hold the parts of the arc.
      const triangle = hullTriangle(window), maps = planeMaps(window), depth = Math.max(1, state.steps);
      const level = d => maps ? images(maps, triangle, d) : windows(s, window, d).map(hullTriangle);
      const shade = (list, alpha, width) => list.forEach((t, k) => { const left = k < list.length / 2; path(t, true); ctx.fillStyle = left ? blue(alpha) : ochre(alpha); ctx.fill(); ctx.strokeStyle = left ? blue(.8) : ochre(.8); ctx.lineWidth = width; ctx.stroke(); });
      stroke(triangle, ink(.85), 1.4, {closed: true});
      shade(level(1), .1, 1.3); if (depth > 1) shade(level(depth), .32, .9);
      // the arc itself, evaluated directly
      const half = from => Array.from({length: 41}, (_, k) => splinePoint(state.points, i, from + k / 80));
      stroke(half(0), BLUE, 3.4); stroke(half(.5), OCHRE, 3.4);
      // the letters A, B, C, each on the side of its point that faces away from its two neighbours
      ctx.font = '500 22px Geist, system-ui, sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle'; ctx.fillStyle = ink(.92);
      [i - 1, i, i + 1].forEach((j, k) => {
        const at = m => state.points[((m % n) + n) % n], p = at(j), away = q => { const d = Math.hypot(p[0] - q[0], p[1] - q[1]) || 1; return [(p[0] - q[0]) / d, (p[1] - q[1]) / d]; };
        const a = away(at(j - 1)), c = away(at(j + 1)); let u = [a[0] + c[0], a[1] + c[1]]; if (Math.hypot(...u) < 1e-6) u = [-a[1], a[0]];
        const d = Math.hypot(...u), [x, y] = px(p); ctx.fillText('ABC'[k], x + 30 * u[0] / d, y + 30 * u[1] / d);
      });
      return maps && window;
    }
    // Four points: the window of six control points and its two images, which are windows of the next polygon.
    const [S0, S1] = windowMatrices(s), left = applyMatrix(S0, window), right = applyMatrix(S1, window);
    stroke(left, blue(.9), 1.6); stroke(right, ochre(.95), 1.6, {dash: [6, 6]});
    const fine = subdivide(state.points, s, SHOWN), size = 2 ** SHOWN, at = k => fine[(size * i + k) % fine.length];
    stroke(Array.from({length: size / 2 + 1}, (_, k) => at(k)), BLUE, 3.4); stroke(Array.from({length: size / 2 + 1}, (_, k) => at(size / 2 + k)), OCHRE, 3.4);
    // the three new points of the step
    [left[1], left[3], left[5]].forEach(p => dot(p, 4, PAPER, ink(.9), 1.5));
    return window;
  }

  // Draws the picture. Returns what drawMaps returned, or true when the maps are not shown.
  function paint() {
    const s = scheme(), polygon = subdivide(state.points, s, state.steps);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.lineJoin = 'round'; ctx.lineCap = 'round';
    stroke(state.points, fade(MUTED, .75), 1.2, {closed: true, dash: [5, 6]});
    stroke(polygon, state.maps ? ink(.36) : BLUE, state.maps ? 1.7 : 2.3, {closed: true});
    if (polygon.length <= 112 * (.5 / view.half)) polygon.forEach(p => dot(p, 2.6, state.maps ? ink(.5) : BLUE, null));
    const fixed = state.maps ? drawMaps() : true, six = s.kind === 'four' && Array.isArray(fixed) ? fixed : [];
    // control points: filled when they belong to the six points that fix the coloured piece of the four-point curve
    state.points.forEach(p => dot(p, 6.5, six.includes(p) ? ink(.9) : PAPER, ink(.95), 1.7));
    // the selected point: the arrow keys move it while the figure has the focus
    const focused = document.activeElement === canvas, p = state.points[state.selected];
    dot(p, 12, null, focused ? BLUE : blue(.6), focused ? 2.8 : 1.5); dot(p, 2.4, focused ? BLUE : blue(.75), null);
    return fixed;
  }

  function draw() {
    const s = scheme(), n = state.points.length, fixed = paint();
    // readings: the polygons of the steps 0 … DEEP, of which the picture shows one
    const rows = record(state.points, s, DEEP), here = rows[state.steps];
    plot($('#subdivide-plot', el), rows.map(r => ({x: r.step, y: r.turn, used: r.step <= SHOWN, colour: r.step === state.steps ? OCHRE : BLUE})), {
      curves: [{points: rows.map(r => [r.step, r.turn]), colour: LINE, width: 1.2}], xrange: [0, DEEP], yrange: [0, 180], xlabel: 'step',
      xticks: [0, 4, 8, 12].map(at => ({at, label: String(at)})), yticks: [0, 90, 180].map(at => ({at, label: `${at}°`}))
    });
    $('#subdivide-steps-value', el).textContent = `${state.steps} of ${SHOWN}`;
    $('#subdivide-w-value', el).textContent = `${state.w.toFixed(4)}${Math.abs(state.w - 1 / 16) < 1e-9 ? ' = 1/16' : ''}`;
    $('#subdivide-points', el).textContent = `${n} × ${2 ** state.steps} = ${fmt(here.points)}`;
    $('#subdivide-turn', el).textContent = `${here.turn.toFixed(here.turn < 10 ? 2 : 1)}°`;
    $('#subdivide-ratio', el).textContent = state.steps ? `× ${here.ratio.toFixed(4)}` : 'no step yet';
    $('#subdivide-box', el).textContent = boxSlope(boxCounts(subdivide(state.points, s, DEEP))).toFixed(2);
    $('#subdivide-theorem', el).textContent = s.kind === 'corner' ? 'continuous: arcs of parabolas'
      : s.w <= 0 ? 'not continuous: the corners stay' : s.w < W_STAR ? 'continuous, for every polygon' : 'not continuous for some polygons';
    const depth = Math.max(1, state.steps);
    $('#subdivide-note', el).textContent = !state.maps ? 'The two maps are not shown. They belong to one piece of the curve: the piece at the selected point.'
      : s.kind === 'four' ? 'The six filled control points fix the piece from the selected point to the next one. Each map sends the six points to the six points of one half. These are not maps of the plane.'
      : fixed ? `Enlarged. The two maps are affine maps of the plane. The picture shows the images of the dark triangle under the ${depth > 1 ? `${fmt(2 ** depth)} compositions of ${depth} maps` : 'two maps'}.`
      : 'A, B and C lie on one line. Three such points fix no affine map of the plane, and the arc is a straight piece.';
    $('#subdivide-w-row', el).hidden = s.kind !== 'four';
    pressed($$('[data-scheme]', el), b => b.dataset.scheme === state.kind);
    $('#subdivide-maps', el).setAttribute('aria-pressed', state.maps);
    el.dataset.selected = state.selected; el.dataset.view = view.half.toFixed(3);
  }

  // ---------- the view ----------
  // The view that the picture should have: the whole square, or the three control points of the piece of a corner-cutting curve.
  function goal() {
    if (!state.maps || state.kind !== 'corner') return WHOLE;
    const three = windowAt(state.points, scheme(), state.selected), xs = three.map(p => p[0]), ys = three.map(p => p[1]);
    const span = list => Math.max(...list) - Math.min(...list), mid = list => (Math.max(...list) + Math.min(...list)) / 2;
    return {x: mid(xs), y: mid(ys), half: Math.min(.5, Math.max(.12, .62 * Math.max(span(xs), span(ys)) + .035))};
  }
  // Moves the view to its goal: at once under reduced motion or off screen, and in a third of a second otherwise.
  function frame() {
    const to = goal(), from = view; cancelAnimationFrame(moving); moving = 0;
    if (Math.abs(to.x - from.x) + Math.abs(to.y - from.y) + Math.abs(to.half - from.half) < 1e-9) return draw();
    if (reducedMotion || !visible.has(el)) { view = to; return draw(); }
    const started = performance.now();
    const tick = now => {
      const t = visible.has(el) ? Math.min(1, (now - started) / 340) : 1, e = 1 - (1 - t) ** 3;
      view = {x: from.x + (to.x - from.x) * e, y: from.y + (to.y - from.y) * e, half: from.half + (to.half - from.half) * e};
      if (t < 1) { paint(); moving = requestAnimationFrame(tick); } else { moving = 0; view = to; draw(); }
    };
    draw(); moving = requestAnimationFrame(tick);
  }
  // True if a control point of the piece is at the edge of an enlarged view or outside it.
  const outOfView = () => state.maps && state.kind === 'corner' && windowAt(state.points, scheme(), state.selected).some(p => Math.max(Math.abs(p[0] - view.x), Math.abs(p[1] - view.y)) > .88 * view.half);

  // ---------- controls ----------
  $$('[data-scheme]', el).forEach(b => b.addEventListener('click', () => { state.kind = b.dataset.scheme; frame(); }));
  $('#subdivide-maps', el).addEventListener('click', () => { state.maps = !state.maps; frame(); });
  $('#subdivide-steps', el).addEventListener('input', e => { state.steps = Math.round(Number(e.target.value)); draw(); });
  $('#subdivide-w', el).addEventListener('input', e => { state.w = Number(e.target.value); draw(); });
  $('#subdivide-reset', el).addEventListener('click', () => { state.points = START.map(p => [...p]); frame(); });

  // Dragging a control point. A touch that starts on a point moves the point; any other touch scrolls the page.
  const clamp = v => Math.max(.03, Math.min(.97, v));
  const place = e => { const r = canvas.getBoundingClientRect(); return [view.x + ((e.clientX - r.left) / r.width - .5) * 2 * view.half, view.y + ((e.clientY - r.top) / r.height - .5) * 2 * view.half]; };
  // Returns the control point within `reach` of p, where reach is a part of the width of the canvas, or −1.
  const nearest = (p, reach) => { let best = -1, least = reach * 2 * view.half; state.points.forEach((q, k) => { const d = Math.hypot(q[0] - p[0], q[1] - p[1]); if (d < least) { least = d; best = k; } }); return best; };
  canvas.addEventListener('pointerdown', e => {
    const k = nearest(place(e), e.pointerType === 'touch' ? .08 : .05); if (k < 0 || moving) return;
    state.selected = k; state.drag = true; canvas.setPointerCapture(e.pointerId); draw();
  });
  canvas.addEventListener('pointermove', e => {
    const p = place(e);
    if (!state.drag) { canvas.style.cursor = nearest(p, .05) < 0 ? 'default' : 'grab'; return; }
    state.points[state.selected] = [clamp(p[0]), clamp(p[1])]; draw();
  });
  // The view does not move during a drag, so that the point stays under the pointer. It moves when the drag ends.
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { if (!state.drag) return; state.drag = false; frame(); });
  canvas.addEventListener('touchstart', e => { const t = e.touches[0]; if (t && nearest(place(t), .08) >= 0) e.preventDefault(); }, {passive: false});
  // The arrow keys move the selected point. The space bar selects the next point, and with Shift the one before.
  canvas.addEventListener('keydown', e => {
    const step = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1]}[e.key], n = state.points.length;
    if (step) {
      const size = e.shiftKey ? .05 : .01, p = state.points[state.selected]; state.points[state.selected] = [clamp(p[0] + size * step[0]), clamp(p[1] + size * step[1])];
      e.preventDefault(); return outOfView() ? frame() : draw();
    }
    if (e.key !== ' ' && e.key !== 'Enter') return;
    state.selected = (state.selected + (e.shiftKey ? n - 1 : 1)) % n; e.preventDefault(); frame();
  });
  for (const type of ['focus', 'blur']) canvas.addEventListener(type, () => { if (!moving) paint(); });
  draw();
}
