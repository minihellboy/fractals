// Figure of the exhibit "rotation": one orbit on the circle with its gaps, the devil's staircase of the circle map,
// and the Arnold tongues.
import {$, $$, fmt, BLUE, OCHRE, PAPER, hues, rgb} from '../book.mjs';
import {plot, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {GOLDEN, SQRT2, circleOrbit, circleGaps, gapLengths, gapClasses, lockedCycle, rotationNumber, stepEdges, staircase, widestRuns, coverage, farey, tongue, goldenParameters} from './engine-rotation.mjs';

const FONT = '20px Geist, sans-serif', SMALL = '18px Geist, sans-serif';
const GAP_COLOURS = [BLUE, rgb(hues[2]), rgb(hues[3])];           // shortest, middle, longest gap
const CX = 320, CY = 222, R = 150;                                  // the circle
const SX0 = 70, SX1 = 616, SY0 = 530, SY1 = 900, COLUMNS = 600;    // the staircase
const Q_COVER = 16, Q_STEP = 30, Q_CYCLE = 400;
const PRESETS = {golden: GOLDEN, root2: SQRT2, third: 1 / 3, twofifths: 2 / 5};
const minus = s => String(s).replace(/-/g, '−');
const num = (x, d = 4) => minus(x.toFixed(d));

export function build(el) {
  const canvas = $('#rotation-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const state = {omega: GOLDEN, n: 12, K: 0, zoom: 0, preset: 'golden', from: 0, to: 1};
  let grid = null, gridJob = 0, gridFrame = 0, cover = null, coverJob = 0, coverFrame = 0, tongues = null, golden = null, current = null;

  // ---- the state of the chosen Ω: its cycle, rotation number and step ----
  function measure() {
    const cycle = lockedCycle(state.omega, state.K, {transient: 3000, qMax: Q_CYCLE});
    const rho = cycle ? cycle.p / cycle.q : rotationNumber(state.omega, state.K, {steps: 100000, transient: 1000});
    let step = null;
    if (cycle && state.K > 0 && cycle.q <= Q_STEP) step = {p: cycle.p, q: cycle.q, ...stepEdges(cycle.p, cycle.q, state.K)};
    current = {cycle, rho, step};
  }

  // ---- drawing ----
  const angle = t => -2 * Math.PI * t;                               // counterclockwise from the right; the canvas y axis points down
  const at = (t, r) => [CX + r * Math.cos(angle(t)), CY + r * Math.sin(angle(t))];

  function paintCircle() {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, SY0 - 48);
    const pts = circleOrbit(state.omega, state.K, state.n), {order, gaps} = circleGaps(pts);
    const lengths = gapLengths(gaps), classes = gapClasses(gaps, lengths);
    ctx.font = FONT; ctx.fillStyle = MUTED; ctx.textAlign = 'left';
    ctx.fillText(state.n === 1 ? 'The first point of the orbit' : `The first ${fmt(state.n)} points of the orbit`, 24, 30);
    // the circle and its quarter marks
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.arc(CX, CY, R, 0, 2 * Math.PI); ctx.stroke();
    ctx.font = SMALL; ctx.fillStyle = MUTED;
    for (const [t, label, dx, dy, align] of [[0, '0', 42, 6, 'left'], [.25, '¼', 0, -40, 'center'], [.5, '½', -40, 6, 'right'], [.75, '¾', 0, 54, 'center']]) {
      const [x, y] = at(t, R), [x2, y2] = at(t, R - 8); ctx.beginPath(); ctx.moveTo(x, y); ctx.lineTo(x2, y2); ctx.stroke();
      ctx.textAlign = align; ctx.fillText(label, x + dx, y + dy);
    }
    // the gaps, as a ring of arcs outside the circle
    const ring = R + 20, colourOf = c => state.K > 0 ? 'rgba(85,96,106,.45)' : GAP_COLOURS[lengths.length === 2 ? [0, 2][c] : lengths.length === 1 ? 0 : c];
    ctx.lineWidth = 9; ctx.lineCap = 'butt';
    for (let i = 0; i < order.length; i++) {
      if (classes[i] < 0) continue;
      const t0 = pts[order[i]], t1 = t0 + gaps[i], pad = Math.min(.0015, gaps[i] / 4);
      ctx.strokeStyle = colourOf(classes[i]); ctx.beginPath(); ctx.arc(CX, CY, ring, angle(t0 + pad), angle(t1 - pad), true); ctx.stroke();
    }
    // the last step, as an arc inside the circle
    if (state.n > 1) {
      const a = pts[state.n - 2], b = pts[state.n - 1], d = ((b - a) % 1 + 1) % 1;
      ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(CX, CY, R - 18, angle(a), angle(a + d), true); ctx.stroke();
      // an arrowhead at the end: T is the direction of motion, N points outward
      const end = angle(a + d), [x, y] = at(a + d, R - 18), T = [Math.sin(end), -Math.cos(end)], N = [Math.cos(end), Math.sin(end)];
      if (d > .02) { ctx.beginPath(); ctx.moveTo(x - 9 * T[0] + 5 * N[0], y - 9 * T[1] + 5 * N[1]); ctx.lineTo(x, y); ctx.lineTo(x - 9 * T[0] - 5 * N[0], y - 9 * T[1] - 5 * N[1]); ctx.stroke(); }
    }
    // the points, the last one in ochre
    const size = state.n > 150 ? 3 : 4.2;
    for (let k = 0; k < state.n; k++) {
      const [x, y] = at(pts[k], R), last = k === state.n - 1;
      ctx.fillStyle = last ? OCHRE : `rgb(${INK.join(',')})`; ctx.beginPath(); ctx.arc(x, y, last ? 6 : size, 0, 2 * Math.PI); ctx.fill();
      if (last) { ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke(); }
    }
    ctx.font = FONT; ctx.fillStyle = MUTED; ctx.textAlign = 'center';
    ctx.fillText(state.K > 0 ? `θ ↦ θ + ${num(state.omega, 4)} − (${state.K.toFixed(2)}/2π) sin 2πθ  mod 1` : `θ ↦ θ + ${num(state.omega, 4)}  mod 1`, CX, CY + R + 92);
    return lengths;
  }

  function paintStaircase() {
    ctx.fillStyle = PAPER; ctx.fillRect(0, SY0 - 48, W, H - SY0 + 48);
    ctx.font = FONT; ctx.fillStyle = MUTED; ctx.textAlign = 'left';
    ctx.fillText(state.K > 0 ? `Rotation number ρ against Ω, for K = ${state.K.toFixed(2)}` : 'Rotation number ρ against Ω, for K = 0', 24, SY0 - 20);
    if (!grid) return;
    const {omega, rho} = grid, last = rho.length - 1;
    let lo = rho[0], hi = rho[last];
    if (!(hi > lo)) { lo = state.from; hi = state.to; }
    const pad = (hi - lo) * .04; lo -= pad; hi += pad;
    const px = w => SX0 + (w - state.from) / (state.to - state.from) * (SX1 - SX0), py = r => SY1 - (r - lo) / (hi - lo) * (SY1 - SY0);
    // axes and the diagonal ρ = Ω, the staircase of the pure rotation
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(SX0, SY0); ctx.lineTo(SX0, SY1); ctx.lineTo(SX1, SY1); ctx.stroke();
    ctx.save(); ctx.beginPath(); ctx.rect(SX0, SY0 - 2, SX1 - SX0, SY1 - SY0 + 4); ctx.clip();
    ctx.setLineDash([6, 5]); ctx.beginPath(); ctx.moveTo(px(state.from), py(state.from)); ctx.lineTo(px(state.to), py(state.to)); ctx.stroke(); ctx.setLineDash([]);
    // the step that contains Ω
    if (current.step) {
      ctx.strokeStyle = OCHRE; ctx.lineWidth = 5; ctx.globalAlpha = .45; const y = py(current.step.p / current.step.q);
      ctx.beginPath(); ctx.moveTo(px(current.step.left), y); ctx.lineTo(px(current.step.right), y); ctx.stroke(); ctx.globalAlpha = 1;
    }
    ctx.strokeStyle = BLUE; ctx.lineWidth = 2; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let i = 0; i <= last; i++) { const x = px(omega[i]), y = py(rho[i]); if (i) ctx.lineTo(x, y); else ctx.moveTo(x, y); }
    ctx.stroke(); ctx.restore();
    // labels of the widest steps in view
    if (state.K > 0) {
      ctx.font = SMALL; ctx.fillStyle = MUTED; ctx.textAlign = 'center'; const boxes = [];
      for (const run of widestRuns(grid, 8)) {
        if (run.to - run.from < 5) continue;
        const x = (px(omega[run.from]) + px(omega[run.to])) / 2, y = py(run.p / run.q) - 10, label = `${run.p}/${run.q}`, w = ctx.measureText(label).width + 8;
        if (y < SY0 + 4 || boxes.some(b => Math.abs(b.x - x) < (b.w + w) / 2 && Math.abs(b.y - y) < 20)) continue;
        boxes.push({x, y, w}); ctx.fillText(label, x, y);
      }
    }
    // the chosen Ω
    if (state.omega >= state.from && state.omega <= state.to) {
      const x = px(state.omega), y = py(current.rho);
      ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([3, 4]); ctx.beginPath(); ctx.moveTo(x, SY1); ctx.lineTo(x, y); ctx.stroke(); ctx.setLineDash([]);
      ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 6, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke();
    }
    // the ends of the axes
    ctx.font = SMALL; ctx.fillStyle = MUTED;
    const digits = Math.max(0, Math.ceil(-Math.log10(state.to - state.from)) + 2);
    ctx.textAlign = 'left'; ctx.fillText(minus(state.from.toFixed(digits)), SX0, SY1 + 24);
    ctx.textAlign = 'right'; ctx.fillText(minus(state.to.toFixed(digits)), SX1, SY1 + 24);
    ctx.textAlign = 'center'; ctx.fillText('Ω →', (SX0 + SX1) / 2, SY1 + 24);
    ctx.textAlign = 'right'; ctx.fillText(num(hi - pad, digits), SX0 - 8, SY0 + 6); ctx.fillText(num(lo + pad, digits), SX0 - 8, SY1);
    ctx.textAlign = 'left'; ctx.fillText('↑ ρ', SX0 + 8, SY0 + 6);
  }

  // ---- the readings ----
  function report(lengths) {
    const {cycle, rho, step} = current;
    $('#rotation-omega-value', el).textContent = `Ω = ${num(state.omega, 6)}`;
    $('#rotation-n-value', el).textContent = `n = ${fmt(state.n)}`;
    $('#rotation-k-value', el).textContent = `K = ${state.K.toFixed(2)}`;
    $('#rotation-zoom-value', el).textContent = `× ${fmt(2 ** state.zoom)}`;
    $('#rotation-rho', el).textContent = cycle ? `${cycle.p}/${cycle.q} = ${num(rho, 6)}, a cycle of ${fmt(cycle.q)}` : `${num(rho, 6)}, no cycle up to period ${Q_CYCLE}`;
    $('#rotation-gaps-label', el).textContent = `Gap lengths among the ${fmt(state.n)} points`;
    $('#rotation-gaps', el).textContent = state.K > 0
      ? `${fmt(lengths.length)} different length${lengths.length === 1 ? '' : 's'}`
      : `${lengths.length}: ${lengths.map(l => l.length.toFixed(4)).join(', ')}`;
    $('#rotation-step', el).textContent = state.K === 0 ? 'none: for K = 0 every step has width 0'
      : step ? `${step.p}/${step.q}, from ${num(step.left, 5)} to ${num(step.right, 5)}, width ${step.width.toPrecision(4)}`
      : cycle ? `${cycle.p}/${cycle.q}, too narrow to compute here (q > ${Q_STEP})` : `none with period up to ${Q_CYCLE} was found`;
    $('#rotation-ratio', el).textContent = num(golden.ratios.at(-1), 4);
    pressed($$('[data-omega]', el), b => b.dataset.omega === state.preset);
    $('#rotation-omega', el).value = state.omega;
    drawTongues();
  }

  function drawTongues() {
    if (!tongues) return;
    const curves = tongues.map(({p, q, edge}) => {
      const mine = current.step && current.step.p * q === current.step.q * p;
      const colour = mine ? 'var(--ochre)' : 'var(--blue)', width = mine ? 1.6 : .9;
      return [{points: edge.map(e => [e.left, e.K]), colour, width}, {points: edge.map(e => [e.right, e.K]), colour, width}];
    }).flat();
    curves.push({points: [[0, state.K], [1, state.K]], colour: 'var(--muted)', dash: true, width: .8});
    plot($('#rotation-tongues', el), [{x: state.omega, y: state.K, colour: 'var(--ochre)'}], {
      curves, xrange: [0, 1], yrange: [0, 1], xlabel: 'Ω', ylabel: 'K',
      xticks: [0, .25, .5, .75, 1].map(at => ({at, label: String(at)})), yticks: [0, .5, 1].map(at => ({at, label: String(at)}))
    });
  }

  function coverReport(done) {
    const c = $('#rotation-cover', el);
    if (state.K === 0) { c.textContent = '0 %'; return; }
    c.textContent = done ? `${(100 * cover.result().covered).toFixed(1)} %` : `computing, ${Math.round(100 * cover.progress)} %`;
  }

  // ---- the work, cut into slices for the animation frames ----
  // data-state is "done" when the careful staircase and the part covered by steps are both finished
  const busy = {grid: false, cover: false}, settle = () => { el.dataset.state = busy.grid || busy.cover ? 'computing' : 'done'; };
  function window_() {
    const width = 1 / 2 ** state.zoom;
    if (state.zoom === 0) { state.from = 0; state.to = 1; return; }
    const from = Math.min(1 - width, Math.max(0, state.omega - width / 2));
    state.from = from; state.to = from + width;
  }

  function regrid() {
    const id = ++gridJob; cancelAnimationFrame(gridFrame);
    // a quick pass first, then a careful one; a zoom needs longer orbits
    grid = staircase(state.K, state.from, state.to, COLUMNS, {steps: 300, transient: 150, qMax: 40}); grid.advance(); paintStaircase();
    const fine = staircase(state.K, state.from, state.to, COLUMNS, {steps: Math.min(40000, 1500 * 2 ** state.zoom), transient: 2000, qMax: Q_CYCLE});
    busy.grid = true; settle();
    const slice = () => {
      if (id !== gridJob) return;
      fine.advance(12);
      if (fine.done) { grid = fine; paintStaircase(); busy.grid = false; settle(); return; }
      gridFrame = requestAnimationFrame(slice);
    };
    gridFrame = requestAnimationFrame(slice);
  }

  function recover() {
    const id = ++coverJob; cancelAnimationFrame(coverFrame);
    cover = coverage(state.K, Q_COVER); cover.progress = state.K === 0 ? 1 : 0; coverReport(state.K === 0);
    busy.cover = state.K > 0; settle();
    if (state.K === 0) return;
    const slice = () => {
      if (id !== coverJob) return;
      cover.progress = cover.advance(8); coverReport(cover.progress >= 1);
      if (cover.progress < 1) coverFrame = requestAnimationFrame(slice); else { busy.cover = false; settle(); }
    };
    coverFrame = requestAnimationFrame(slice);
  }

  function update({circle = true, stair = false, k = false} = {}) {
    if (k) { golden = goldenParameters(state.K, 16); if (state.preset === 'locked') state.omega = golden.limit; }
    measure();
    const lengths = paintCircle();
    if (stair) { window_(); regrid(); } else paintStaircase();
    if (k) recover();
    report(lengths);
  }

  // Ω changes: recentre the zoomed window only when Ω leaves its middle part
  function setOmega(w, preset = null) {
    state.omega = Math.min(1, Math.max(0, w)); state.preset = preset;
    const width = state.to - state.from, inside = state.omega >= state.from + .1 * width && state.omega <= state.to - .1 * width;
    update({stair: state.zoom > 0 && !inside});
  }

  $$('[data-omega]', el).forEach(b => b.addEventListener('click', () => {
    const key = b.dataset.omega;
    setOmega(key === 'locked' ? golden.limit : PRESETS[key], key);
  }));
  $('#rotation-omega', el).addEventListener('input', e => setOmega(Number(e.target.value)));
  $('#rotation-n', el).addEventListener('input', e => { state.n = Math.round(Number(e.target.value)); update(); });
  $('#rotation-k', el).addEventListener('input', e => { const K = Math.round(100 * Number(e.target.value)) / 100; if (K === state.K) return; state.K = K; update({stair: true, k: true}); });
  $('#rotation-zoom', el).addEventListener('input', e => { const z = Math.round(Number(e.target.value)); if (z === state.zoom) return; state.zoom = z; update({stair: true}); });

  // Drag on the staircase, or use the arrow keys, to choose Ω.
  const fromPointer = e => {
    const box = canvas.getBoundingClientRect(), x = (e.clientX - box.left) * W / box.width;
    return state.from + Math.min(1, Math.max(0, (x - SX0) / (SX1 - SX0))) * (state.to - state.from);
  };
  const inStair = e => { const box = canvas.getBoundingClientRect(); return (e.clientY - box.top) * H / box.height > SY0 - 30; };
  let dragging = false;
  canvas.addEventListener('pointerdown', e => { if (!inStair(e)) return; dragging = true; canvas.setPointerCapture(e.pointerId); setOmegaInWindow(fromPointer(e)); });
  canvas.addEventListener('pointermove', e => { if (dragging) setOmegaInWindow(fromPointer(e)); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { dragging = false; });
  // while dragging, the window stays where it is
  function setOmegaInWindow(w) { state.omega = w; state.preset = null; update(); }
  canvas.addEventListener('keydown', e => {
    const dir = {ArrowLeft: -1, ArrowDown: -1, ArrowRight: 1, ArrowUp: 1}[e.key]; if (!dir) return;
    e.preventDefault(); setOmega(state.omega + dir * (e.shiftKey ? 10 : 1) * (state.to - state.from) / COLUMNS);
  });

  golden = goldenParameters(state.K, 16);
  update({stair: true, k: true});
  // the Arnold tongues do not depend on the state: they are computed once, after the first drawing
  requestAnimationFrame(() => { tongues = farey(5).map(({p, q}) => ({p, q, edge: tongue(p, q, 20)})); drawTongues(); });
}
