// Figure of the exhibit "split": the graph of f or of f∘f with its fixed points and their slopes, an orbit near x*,
// and a plot of the slope at x* and of the multiplier of the cycle of 2 against r.
import {$, $$, OCHRE, PAPER, BLUE, RED, hues, rgb} from '../book.mjs';
import {plot, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {R_MIN, R_MAX, R_FOUR, f, f2, fixedPoint, fixedSlope, fixedPoints, fixedPointsOfTwo, twoCycle, cycleMultiplier, stability, orbit, longRun, LONG_RUN} from './engine-split.mjs';

const X0 = 54, TOP = 50, SIDE = 520, BOTTOM = TOP + SIDE;              // the square of the graph, for 0 ≤ x, y ≤ 1
const STRIP_TOP = 668, STRIP_BOTTOM = 800, STRIP = [.3, .95], STEPS = 60, OFFSET = .03;
const GREEN = rgb(hues[2]), FONT = '19px Geist, sans-serif';
const COLOUR = {attracting: BLUE, repelling: RED, neutral: `rgb(${INK.join(',')})`};
const PRESETS = {R_FOUR};
const tint = (c, a) => `rgba(${c.join(',')},${a})`;
const num = (v, d) => v.toFixed(d).replace('-', '−');
const WORD = {attracting: 'attracts', repelling: 'repels', neutral: 'undecided'};

export function build(el) {
  const canvas = $('#split-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const slider = $('#split-r', el), presets = $$('[data-r]', el);
  const valueOf = b => PRESETS[b.dataset.r] ?? Number(b.dataset.r);
  const state = {r: Number(slider.value), graph: 1};
  const px = x => X0 + x * SIDE, py = y => BOTTOM - y * SIDE;

  function curve(g, colour, width) {
    ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let i = 0; i <= 520; i++) { const x = i / 520, y = g(x); if (i) ctx.lineTo(px(x), py(y)); else ctx.moveTo(px(x), py(y)); }
    ctx.stroke();
  }
  // a fixed point on the diagonal, with a short line of the slope of the graph through it
  function mark(x, slope, kind, label, labelled) {
    const cx = px(x), cy = py(x), len = 46, n = Math.hypot(1, slope), dx = len / n, dy = len * slope / n, colour = COLOUR[kind];
    ctx.strokeStyle = colour; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.moveTo(cx - dx, cy + dy); ctx.lineTo(cx + dx, cy - dy); ctx.stroke();
    ctx.beginPath(); ctx.arc(cx, cy, 6.5, 0, 2 * Math.PI);
    if (kind === 'attracting') { ctx.fillStyle = colour; ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke(); }
    else { ctx.fillStyle = PAPER; ctx.fill(); ctx.strokeStyle = colour; ctx.lineWidth = 2.5; ctx.stroke(); }
    if (labelled) { ctx.fillStyle = colour; ctx.textAlign = "left"; ctx.font = "500 23px Geist, sans-serif"; ctx.fillText(label, cx + 12, cy + 28); }
  }

  function paint() {
    const r = state.r, two = state.graph === 2, cycle = twoCycle(r), star = fixedPoint(r), starKind = stability(fixedSlope(r));
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H); ctx.font = FONT; ctx.textAlign = 'left';
    ctx.fillStyle = MUTED; ctx.fillText(two ? 'The graph of f∘f: two steps at once' : 'The graph of f(x) = r x (1 − x)', X0, 30);
    // frame, ticks and the diagonal
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.strokeRect(X0, TOP, SIDE, SIDE);
    ctx.textAlign = 'center'; for (const [t, s] of [[0, '0'], [.5, '½'], [1, '1']]) { ctx.fillText(s, px(t), BOTTOM + 24); }
    ctx.textAlign = 'right'; for (const [t, s] of [[.5, '½'], [1, '1']]) ctx.fillText(s, X0 - 10, py(t) + 6);
    ctx.fillText('x →', X0 + SIDE, BOTTOM + 24);
    ctx.strokeStyle = tint(INK, .3); ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(px(0), py(0)); ctx.lineTo(px(1), py(1)); ctx.stroke();
    ctx.save(); ctx.beginPath(); ctx.rect(X0, TOP, SIDE, SIDE); ctx.clip();
    if (two) curve(x => f(r, x), MUTED, 1);
    curve(two ? x => f2(r, x) : x => f(r, x), tint(INK, .9), 2.4);
    // in the view of f the cycle of 2 is a dashed square: up to the graph, across to the diagonal, and back
    if (!two && cycle) {
      const [a, b] = [cycle.lo, cycle.hi];
      ctx.strokeStyle = COLOUR[cycle.kind]; ctx.lineWidth = 1.5; ctx.setLineDash([6, 5]); ctx.beginPath();
      ctx.moveTo(px(a), py(a)); ctx.lineTo(px(a), py(b)); ctx.lineTo(px(b), py(b)); ctx.lineTo(px(b), py(a)); ctx.closePath(); ctx.stroke(); ctx.setLineDash([]);
    }
    ctx.restore();
    const points = two ? fixedPointsOfTwo(r) : fixedPoints(r);
    if (!two && cycle) for (const x of [cycle.lo, cycle.hi]) { ctx.fillStyle = COLOUR[cycle.kind]; ctx.beginPath(); ctx.arc(px(x), py(x), 3.5, 0, 2 * Math.PI); ctx.fill(); }
    // labels that would overlap are left out; the point x* is labelled first
    const placed = [];
    for (const p of [...points].sort((a, b) => (b.name === 'x*') - (a.name === 'x*'))) {
      const free = placed.every(x => Math.abs(px(x) - px(p.x)) > 34); if (free) placed.push(p.x);
      mark(p.x, p.slope, p.kind, p.name, free && p.name !== '0');
    }

    // the orbit from x* + 0.03, with the fixed point and the cycle of 2 as dashed lines
    const sx = n => X0 + n / STEPS * SIDE, sy = v => STRIP_BOTTOM - (v - STRIP[0]) / (STRIP[1] - STRIP[0]) * (STRIP_BOTTOM - STRIP_TOP);
    ctx.font = FONT; ctx.textAlign = 'left'; ctx.fillStyle = MUTED; ctx.fillText(`An orbit from x₀ = x* + ${OFFSET}, for ${STEPS} steps`, X0, STRIP_TOP - 16);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.strokeRect(X0, STRIP_TOP, SIDE, STRIP_BOTTOM - STRIP_TOP);
    ctx.textAlign = 'right'; for (const t of [.4, .6, .8]) ctx.fillText(String(t), X0 - 8, sy(t) + 6);
    ctx.textAlign = 'center'; for (const n of [0, 20, 40]) ctx.fillText(String(n), sx(n), STRIP_BOTTOM + 24);
    ctx.textAlign = 'right'; ctx.fillText('n →', X0 + SIDE, STRIP_BOTTOM + 24);
    ctx.setLineDash([6, 5]); ctx.lineWidth = 1.5;
    const level = (v, kind) => { ctx.strokeStyle = COLOUR[kind]; ctx.beginPath(); ctx.moveTo(X0, sy(v)); ctx.lineTo(X0 + SIDE, sy(v)); ctx.stroke(); };
    level(star, starKind); if (cycle) { level(cycle.lo, cycle.kind); level(cycle.hi, cycle.kind); }
    ctx.setLineDash([]);
    const x = orbit(r, star + OFFSET, STEPS);
    ctx.save(); ctx.beginPath(); ctx.rect(X0, STRIP_TOP, SIDE, STRIP_BOTTOM - STRIP_TOP); ctx.clip();
    ctx.strokeStyle = tint([161, 76, 35], .55); ctx.lineWidth = 1.2; ctx.beginPath();
    x.forEach((v, n) => { if (n) ctx.lineTo(sx(n), sy(v)); else ctx.moveTo(sx(n), sy(v)); }); ctx.stroke();
    ctx.fillStyle = OCHRE; x.forEach((v, n) => { ctx.beginPath(); ctx.arc(sx(n), sy(v), 3, 0, 2 * Math.PI); ctx.fill(); });
    ctx.restore();
  }

  function report() {
    const r = state.r, cycle = twoCycle(r), slope = fixedSlope(r), run = longRun(r);
    const exact = presets.find(b => Math.abs(valueOf(b) - r) < 1e-12);
    $('#split-r-value', el).textContent = exact && exact.dataset.r === 'R_FOUR' ? `r = 1 + √6 ≈ ${r.toFixed(4)}` : `r = ${r.toFixed(3)}`;
    pressed(presets, b => b === exact);
    pressed($$('[data-graph]', el), b => Number(b.dataset.graph) === state.graph);
    $('#split-star', el).textContent = fixedPoint(r).toFixed(4);
    $('#split-slope', el).textContent = `${num(slope, 3)}, ${WORD[stability(slope)]}`;
    $('#split-cycle', el).textContent = cycle ? `${cycle.lo.toFixed(4)} and ${cycle.hi.toFixed(4)}` : 'none for r ≤ 3';
    $('#split-multiplier', el).textContent = cycle ? `${num(cycle.multiplier, 3)}, ${WORD[cycle.kind]}` : '—';
    $('#split-long', el).textContent = run.period === 1 ? 'settles on x*' : run.period ? `cycle of ${run.period}` : run.slow ? 'not settled' : `no period up to ${LONG_RUN.maxPeriod}`;
    el.dataset.period = run.period ?? '';

    const rs = Array.from({length: 101}, (_, k) => R_MIN + (R_MAX - R_MIN) * k / 100);
    const band = y => ({points: [[R_MIN, y], [R_MAX, y]], colour: 'var(--muted)', dash: true, width: .8});
    const curves = [band(1), band(-1),
      {points: rs.map(t => [t, fixedSlope(t)]), colour: 'var(--blue)', width: 1.8},
      {points: rs.filter(t => t >= 3).map(t => [t, cycleMultiplier(t)]), colour: GREEN, width: 1.8},
      {points: [[r, -2.3], [r, 1.6]], colour: OCHRE, width: 1.2}];
    const marks = [{x: r, y: slope, colour: OCHRE}]; if (cycle) marks.push({x: r, y: cycle.multiplier, colour: OCHRE});
    plot($('#split-plot', el), marks, {curves, xrange: [R_MIN, R_MAX], yrange: [-2.3, 1.6], xlabel: 'r', ylabel: 'slope',
      xticks: [2.6, 3, 3.4].map(at => ({at, label: String(at)})), yticks: [-2, -1, 0, 1].map(at => ({at, label: num(at, 0)}))});
  }

  const update = () => { paint(); report(); };
  slider.addEventListener('input', () => { state.r = Number(slider.value); update(); });
  presets.forEach(b => b.addEventListener('click', () => {
    slider.dispatchEvent(new Event('playstop'));
    state.r = valueOf(b); slider.value = String(state.r); update();
  }));
  $$('[data-graph]', el).forEach(b => b.addEventListener('click', () => { state.graph = Number(b.dataset.graph); update(); }));
  update();
}
