import {$, $$, fmt, trackReading, PAPER, BLUE, OCHRE} from '../book.mjs';
import {exhibit, plot, fitLine, pressed, MUTED, LINE, playable} from '../exhibit.mjs';
import {central, digitSet, pieces, shadow, shadowCounts, exponent, resonantSlopes, shadowLengths, lineHits, randomLine, seededRandom, lineAt, sliceCounts, crowdedLine, perronTree, treeArea, treeBound, bestOverlap, needle, exceptionalBounds, furstenbergBound, elementaryFurstenbergBound} from './engine.mjs';

const INK = '#20262a', rad = d => d * Math.PI / 180, deg = t => t * 180 / Math.PI;
// An exponent inside the label of a plot.
const raised = text => `<tspan dy="-4" font-size="8">${text}</tspan>`;
const degreeTicks = [0, 45, 90, 135, 180].map(d => ({at: d, label: `${d}°`}));
// The stage of a set whose pieces are about one pixel long when the unit length is `size` pixels.
const drawDepth = (set, size, cap = 7) => Math.max(1, Math.min(cap, Math.round(Math.log(size) / Math.log(1 / set.r))));
// Shadows of pieces, joined where they touch.
function joined({starts, width}) {
  const out = [];
  for (const p of starts) { const last = out.at(-1); if (last && p <= last[1] + 1e-12) last[1] = Math.max(last[1], p + width); else out.push([p, p + width]); }
  return out;
}
// A product A × B and its shadow. The set is turned so that the line it is projected onto lies flat at the
// bottom and the light falls straight down; turning the direction turns the set.
function shadowScene(canvas, A, B, theta) {
  const ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, S = .62 * W, cx = W / 2, cy = .418 * H, floor = H - 60;
  const c = Math.cos(theta), s = Math.sin(theta), nA = drawDepth(A, S / 2), nB = drawDepth(B, S / 2), a = pieces(A, nA), b = pieces(B, nB), wa = A.r ** nA, wb = B.r ** nB;
  const qc = (c + s) / 2, low = Math.min(0, c) + Math.min(0, s), high = Math.max(0, c) + Math.max(0, s), across = q => cx + (q - qc) * S;
  // where the point (x, y) of the unit square is drawn: across by its shadow coordinate, up by its height
  const at = (x, y) => [across(c * x + s * y), cy - (c * (y - .5) - s * (x - .5)) * S];
  ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
  // light: one band from each first-level piece down to its shadow; bands that overlap are darker
  ctx.fillStyle = 'rgba(49,94,180,.075)';
  for (const ta of A.t) for (const tb of B.t) {
    const corners = [[ta, tb], [ta + A.r, tb], [ta, tb + B.r], [ta + A.r, tb + B.r]].map(([x, y]) => ({x, y, q: c * x + s * y}));
    const near = corners.reduce((m, p) => p.q < m.q ? p : m), far = corners.reduce((m, p) => p.q > m.q ? p : m);
    ctx.beginPath(); ctx.moveTo(...at(near.x, near.y)); ctx.lineTo(across(near.q), floor); ctx.lineTo(across(far.q), floor); ctx.lineTo(...at(far.x, far.y)); ctx.closePath(); ctx.fill();
  }
  ctx.save(); ctx.translate(cx, cy); ctx.rotate(theta);
  ctx.strokeStyle = '#b4b6b0'; ctx.lineWidth = 1; ctx.strokeRect(-S / 2, -S / 2, S, S);
  // the pieces of the first two levels in outline, then the stage itself
  for (const level of [1, 2]) {
    if (level >= Math.min(nA, nB)) break;
    const pa = pieces(A, level), pb = pieces(B, level), ua = A.r ** level * S, ub = B.r ** level * S;
    ctx.strokeStyle = `rgba(49,94,180,${level === 1 ? .5 : .32})`; for (const x of pa) for (const y of pb) ctx.strokeRect((x - .5) * S, -(y - .5) * S - ub, ua, ub);
  }
  ctx.fillStyle = BLUE;
  for (let i = 0; i < a.length; i++) for (let j = 0; j < b.length; j++) ctx.fillRect((a[i] - .5) * S, -(b[j] - .5) * S - wb * S, Math.max(1.5, wa * S), Math.max(1.5, wb * S));
  ctx.restore();
  // the line, and the shadow on it, one stage deeper than the set is drawn while that stays cheap
  const deeper = a.length * b.length * A.t.length * B.t.length <= 70000 ? 1 : 0, here = joined(shadow(A, B, theta, nA + deeper, nB + deeper));
  ctx.strokeStyle = '#8d969f'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(across(low) - 22, floor + .5); ctx.lineTo(across(high) + 22, floor + .5); ctx.stroke();
  ctx.fillStyle = BLUE; for (const [p, q] of here) ctx.fillRect(across(p), floor + 5, Math.max(1, (q - p) * S), 26);
  return {intervals: here.length, length: here.reduce((sum, [p, q]) => sum + q - p, 0), stage: nA + deeper};
}
// A drag across the figure turns the direction; so do the arrow keys.
function turning(canvas, get, set) {
  let last = null;
  canvas.addEventListener('pointerdown', e => { last = e.clientX; canvas.setPointerCapture(e.pointerId); });
  canvas.addEventListener('pointermove', e => { if (last === null) return; set(get() + (e.clientX - last) * .3); last = e.clientX; });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { last = null; });
  canvas.addEventListener('keydown', e => { const step = {ArrowLeft: -1, ArrowRight: 1, ArrowDown: -.25, ArrowUp: .25}[e.key]; if (step === undefined) return; e.preventDefault(); set(get() + step); });
}
const wrap = angle => Math.round((((angle % 180) + 180) % 180) * 100) / 100;
// The measured exponent for every direction from 0° to 180°. `measure` takes an angle in degrees between 0°
// and `period`; the symmetries of the set give the other directions.
function scan(measure, period, step, extra) {
  const angles = new Set(extra.filter(d => d >= 0 && d <= period).map(d => Number(d.toFixed(4))));
  for (let d = 0; d <= period + 1e-9; d += step) angles.add(Number(d.toFixed(4)));
  const half = [...angles].sort((p, q) => p - q).map(d => [d, measure(d)]), out = new Map();
  for (const [d, value] of half) for (let turn = 0; turn < 180; turn += 2 * period) for (const angle of [turn + d, turn + 2 * period - d]) if (angle <= 180 + 1e-9) out.set(Number(angle.toFixed(4)), value);
  return [...out].sort((p, q) => p[0] - q[0]);
}
const scanPlot = (svg, curve, level, marker) => plot(svg, [marker], {curves: [{points: curve, width: 1.3}], guide: {slope: 0, intercept: level}, xrange: [-3, 183], yrange: [0, 1.08], xticks: degreeTicks, yticks: [0, .5, 1].map(v => ({at: v, label: String(v)}))});

// ---------- 1. Marstrand's theorem on the four-corner set ----------
exhibit('#fig-marstrand', () => {
  const canvas = $('#mar-canvas'), state = {r: .2, angle: 27, preset: 'typical'}; let curve = [], timer = 0;
  const scales = to => ({ratio: state.r, from: 2, to}), setOf = () => central(state.r);
  const measure = degrees => { const K = setOf(); return exponent(shadowCounts(K, K, Math.cos(rad(degrees)), Math.sin(rad(degrees)), scales(5))); };
  const special = () => resonantSlopes(state.r).map(t => deg(Math.atan(t)));
  // a direction far from every direction in which two pieces of the first two levels share a shadow
  function typical() {
    const avoid = [0, 90, ...special()]; let best = 20, room = -1;
    for (let d = 8; d <= 40; d += .5) { const gap = Math.min(...avoid.map(x => Math.abs(x - d))); if (gap > room) { room = gap; best = d; } }
    return best;
  }
  function draw() {
    const K = setOf(), s = Math.log(4) / Math.log(1 / state.r), value = measure(state.angle), scene = shadowScene(canvas, K, K, rad(state.angle));
    $('#mar-ratio').value = state.r; $('#mar-angle').value = state.angle;
    $('#mar-ratio-value').textContent = `r = ${state.r.toFixed(2)}`; $('#mar-angle-value').textContent = `${state.angle.toFixed(2)}°`;
    $('#mar-dim').textContent = s.toFixed(3); $('#mar-typical').textContent = Math.min(s, 1).toFixed(3); $('#mar-measured').textContent = value.toFixed(2);
    $('#mar-shadow').textContent = `stage ${scene.stage}: ${fmt(scene.intervals)} interval${scene.intervals === 1 ? '' : 's'}, length ${scene.length.toFixed(3)}`;
    const diagonal = state.r < 1 / 3 ? `exactly log 3 / log(1/r) = ${(Math.log(3) / Math.log(1 / state.r)).toFixed(3)}` : 'the shadow is a whole interval';
    $('#mar-name').textContent = {side: `exactly s/2 = ${(s / 2).toFixed(3)}`, diagonal, typical: 'no pieces line up here'}[state.preset] || '';
    pressed($$('[data-dir]'), b => b.dataset.dir === state.preset);
    scanPlot($('#mar-scan'), curve, Math.min(s, 1), {x: state.angle, y: value, colour: OCHRE});
  }
  const rescan = () => { curve = scan(measure, 45, .5, special()); draw(); };
  const turn = angle => { state.angle = wrap(angle); state.preset = null; draw(); };
  $('#mar-ratio').addEventListener('input', e => { state.r = Number(e.target.value); if (state.preset === 'typical') state.angle = typical(); draw(); clearTimeout(timer); timer = setTimeout(rescan, 90); });
  $('#mar-angle').addEventListener('input', e => turn(Number(e.target.value)));
  $$('[data-dir]').forEach(b => b.addEventListener('click', () => { state.preset = b.dataset.dir; state.angle = {side: 0, diagonal: 45, typical: typical()}[state.preset]; draw(); }));
  turning(canvas, () => state.angle, turn);
  state.angle = typical(); rescan();
});

// ---------- 2. The Favard length of the four-corner set, and Buffon's needle ----------
exhibit('#fig-favard', () => {
  const canvas = $('#fav-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, M = 44, size = W - 2 * M, r = 1 / 4, DEEP = 8, SHOWN = 400;
  const K = central(r), state = {n: 3}, random = seededRandom(11), lines = []; let thrown = 0, crossed = 0, fav = null, profile = null, exact = false;
  const X = x => M + x * size, Y = y => M + (1 - y) * size;
  // the shadow of every stage for directions in an eighth of a turn; the slope 1/2 is one of them
  function profiles() {
    const angles = [Math.atan(.5)]; for (let i = 0; i <= 180; i++) angles.push(rad(i / 4));
    angles.sort((p, q) => p - q); profile = angles.map(t => ({degrees: deg(t), lengths: shadowLengths(r, DEEP, t)}));
  }
  // the average over directions, first on a coarse grid and then on the fine one
  function average(directions, done) {
    const sums = new Float64Array(DEEP + 1); let i = 0;
    (function chunk() {
      const until = performance.now() + 14;
      while (i < directions && performance.now() < until) { const lengths = shadowLengths(r, DEEP, (i + .5) * Math.PI / 4 / directions); for (let k = 0; k <= DEEP; k++) sums[k] += lengths[k]; i++; }
      if (i < directions) return setTimeout(chunk, 0);
      fav = Array.from(sums, v => v / directions); done();
    })();
  }
  const judge = () => { crossed = 0; for (const line of lines) { line.hit = lineHits(r, state.n, line.nx, line.ny, line.p); if (line.hit) crossed++; } };
  function draw() {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W);
    ctx.save(); ctx.beginPath(); ctx.rect(M - 30, M - 30, size + 60, size + 60); ctx.clip(); ctx.lineWidth = 1;
    for (const line of lines.slice(-SHOWN)) {
      const px = line.nx * line.p, py = line.ny * line.p, dx = -line.ny, dy = line.nx;
      ctx.strokeStyle = line.hit ? 'rgba(49,94,180,.4)' : 'rgba(85,96,106,.13)';
      ctx.beginPath(); ctx.moveTo(X(px - 2 * dx), Y(py - 2 * dy)); ctx.lineTo(X(px + 2 * dx), Y(py + 2 * dy)); ctx.stroke();
    }
    ctx.restore();
    ctx.strokeStyle = '#b4b6b0'; ctx.strokeRect(X(0) + .5, Y(1) + .5, size, size);
    const depth = Math.min(state.n, 5), p = pieces(K, depth), side = Math.max(1, r ** depth * size);
    ctx.fillStyle = INK; for (const x of p) for (const y of p) ctx.fillRect(X(x), Y(y) - side, side, side);
    $('#fav-stage-value').textContent = `n = ${state.n} · ${fmt(4 ** state.n)} squares`;
    $('#fav-thrown').textContent = fmt(thrown); $('#fav-hit').textContent = thrown ? `${(100 * crossed / thrown).toFixed(1)}%` : '—';
    if (!fav) return;
    const mark = exact ? '' : ' …';
    $('#fav-length').textContent = fav[state.n].toFixed(4) + mark; $('#fav-chance').textContent = `${(100 * Math.PI * fav[state.n] / 4).toFixed(1)}%${mark}`;
    if (profile) {
      const eighth = profile.map(p => [p.degrees, p.lengths[state.n]]), curve = [];
      for (let turn = 0; turn < 180; turn += 90) { for (const [d, v] of eighth) curve.push([turn + d, v]); for (const [d, v] of [...eighth].reverse()) curve.push([turn + 90 - d, v]); }
      plot($('#fav-profile'), [], {curves: [{points: curve, width: 1.2}], guide: {slope: 0, intercept: fav[state.n]}, xrange: [-3, 183], yrange: [0, 1.45], xticks: degreeTicks, yticks: [0, .5, 1].map(v => ({at: v, label: String(v)}))});
    }
    const x = n => Math.log10(n), y1 = Math.log10(fav[1]), end = x(DEEP), points = []; for (let n = 1; n <= DEEP; n++) points.push({x: x(n), y: Math.log10(fav[n]), colour: n === state.n ? OCHRE : BLUE});
    plot($('#fav-decay'), points, {curves: [{points: [[0, y1], [end, y1 - end / 6]], dash: true, colour: MUTED, width: 1.2}, {points: [[0, y1], [end, y1 - end]], dash: true, colour: MUTED, width: 1.2}], xrange: [-.04, end + .04], yrange: [y1 - .62, y1 + .04], xticks: [1, 2, 4, 8].map(n => ({at: x(n), label: String(n)})), yticks: [1, .5, .25].map(v => ({at: Math.log10(v), label: String(v)})), xlabel: 'stage n'});
  }
  function toss(count) { for (let i = 0; i < count; i++) { const line = randomLine(random); line.hit = lineHits(r, state.n, line.nx, line.ny, line.p); lines.push(line); thrown++; if (line.hit) crossed++; } draw(); }
  $('#fav-stage').addEventListener('input', e => { state.n = Number(e.target.value); judge(); draw(); });
  $('#fav-throw').addEventListener('click', () => toss(500));
  $('#fav-clear').addEventListener('click', () => { lines.length = 0; thrown = crossed = 0; draw(); });
  draw();
  average(160, () => { draw(); setTimeout(() => { profiles(); draw(); average(2000, () => { exact = true; draw(); document.documentElement.dataset.favard = 'done'; }); }, 0); });
});

// ---------- 3. Sums of Cantor sets ----------
exhibit('#fig-sums', () => {
  const canvas = $('#sum-canvas'), A = central(1 / 5), others = {resonant: central(1 / 5), independent: central(1 / 8)}, scales = {ratio: .5, from: 5, to: 16}, state = {pair: 'resonant', angle: 45}, curves = {};
  const measure = degrees => exponent(shadowCounts(A, others[state.pair], Math.cos(rad(degrees)), Math.sin(rad(degrees)), scales));
  // with equal ratios the pieces of the first two levels line up at these directions
  const special = () => state.pair === 'resonant' ? resonantSlopes(1 / 5).map(t => deg(Math.atan(t))) : [];
  function draw() {
    const B = others[state.pair], value = measure(state.angle), sum = A.dim + B.dim, t = Math.tan(rad(state.angle));
    shadowScene(canvas, A, B, rad(state.angle));
    $('#sum-angle').value = state.angle; $('#sum-angle-value').textContent = `${state.angle.toFixed(2)}°`;
    $('#sum-dims').textContent = `${A.dim.toFixed(3)} and ${B.dim.toFixed(3)}`; $('#sum-predicted').textContent = sum.toFixed(3);
    $('#sum-slope').textContent = state.angle === 90 ? 'vertical: the shadow is B' : state.angle === 0 ? 't = 0: the shadow is A' : `t = ${t.toFixed(3)}`;
    $('#sum-measured').textContent = value.toFixed(2);
    const resonance = state.pair === 'resonant' && [45, 135].includes(state.angle) ? `digits 0, 4, 8: exactly log 3 / log 5 = ${(Math.log(3) / Math.log(5)).toFixed(3)}` : '';
    $('#sum-name').textContent = resonance || (state.pair === 'resonant' ? 'both sets in base 5' : 'bases 5 and 8: no common power');
    pressed($$('[data-pair]'), b => b.dataset.pair === state.pair);
    scanPlot($('#sum-scan'), curves[state.pair], Math.min(1, sum), {x: state.angle, y: value, colour: OCHRE});
  }
  const load = () => { curves[state.pair] ||= scan(measure, 90, 1, special()); draw(); };
  const turn = angle => { state.angle = wrap(angle); draw(); };
  $$('[data-pair]').forEach(b => b.addEventListener('click', () => { state.pair = b.dataset.pair; load(); }));
  $('#sum-angle').addEventListener('input', e => turn(Number(e.target.value)));
  turning(canvas, () => state.angle, turn);
  load();
});

// ---------- 4. Slices ----------
exhibit('#fig-slices', () => {
  const canvas = $('#slice-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, M = 40, size = W - 2 * M, A = central(1 / 3), others = {33: central(1 / 3), 34: digitSet(4, [0, 1, 3])};
  const scales = {ratio: 1 / 3, from: 2, to: 14}, state = {bases: '33', angle: 45, offset: .05}, found = {};
  const X = x => M + x * size, Y = y => M + (1 - y) * size;
  function draw() {
    const B = others[state.bases], theta = rad(state.angle), {nx, ny, p} = lineAt(theta, state.offset), dx = Math.cos(theta), dy = Math.sin(theta), result = sliceCounts(A, B, theta, state.offset, scales);
    const nA = drawDepth(A, size / 2, 6), nB = drawDepth(B, size / 2, 6), a = pieces(A, nA), b = pieces(B, nB), wa = Math.max(2, A.r ** nA * size), wb = Math.max(2, B.r ** nB * size);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(X(0) + .5, Y(1) + .5, size, size);
    ctx.fillStyle = BLUE; for (const x of a) for (const y of b) ctx.fillRect(X(x), Y(y) - wb, wa, wb);
    ctx.save(); ctx.beginPath(); ctx.rect(M - 24, M - 24, size + 48, size + 48); ctx.clip();
    ctx.strokeStyle = 'rgba(32,38,42,.55)'; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(X(nx * p - 2 * dx), Y(ny * p - 2 * dy)); ctx.lineTo(X(nx * p + 2 * dx), Y(ny * p + 2 * dy)); ctx.stroke();
    // where pieces of the set lie on the line
    ctx.fillStyle = OCHRE; const stride = Math.max(1, Math.floor(result.marks.length / 4000));
    for (let i = 0; i < result.marks.length; i += stride) ctx.fillRect(X(nx * p + result.marks[i] * dx) - 3, Y(ny * p + result.marks[i] * dy) - 3, 6, 6);
    ctx.restore();
    const points = result.counts.filter(c => c.count > 0).map(c => ({x: c.k * Math.log10(3), y: Math.log10(c.count), used: c.k >= 6})), used = points.filter(q => q.used), bound = Math.max(0, A.dim + B.dim - 1);
    const fit = used.length >= 4 && result.counts.at(-1).count >= 8 ? fitLine(used) : null, axis = Math.abs(state.angle - 90) < .26;
    plot($('#slice-plot'), points, {fit, guide: used.length ? {slope: bound, intercept: used[0].y - bound * used[0].x} : null, xrange: [.8, 6.9], yrange: [0, 4.8], xticks: [2, 6, 10, 14].map(k => ({at: k * Math.log10(3), label: `3${raised(`−${k}`)}`})), yticks: [0, 2, 4].map(v => ({at: v, label: v ? `10${raised(v)}` : '1'})), xlabel: 'ρ'});
    $('#slice-angle').value = state.angle; $('#slice-offset').value = state.offset;
    $('#slice-angle-value').textContent = `${state.angle.toFixed(1)}°`; $('#slice-offset-value').textContent = `${state.offset >= 0 ? '+' : '−'}${Math.abs(state.offset).toFixed(3)} from the centre`;
    $('#slice-pieces').textContent = fmt(result.pieces);
    $('#slice-measured').textContent = axis ? 'parallel to an axis: not covered' : !result.pieces ? 'the line misses the set' : fit ? fit.slope.toFixed(2) : 'too few pieces to fit';
    $('#slice-bound').textContent = `${bound.toFixed(3)}${state.bases === '33' ? ' for a typical line' : ' for every line'}`;
    const best = found[state.bases];
    $('#slice-note').textContent = best ? `${fmt(best.tried)} · best at ${best.degrees}°, ${best.offset >= 0 ? '+' : '−'}${Math.abs(best.offset).toFixed(3)}` : 'not run yet';
    pressed($$('[data-bases]'), b => b.dataset.bases === state.bases);
  }
  function search() {
    const button = $('#slice-find'); button.disabled = true; button.textContent = 'Searching…';
    setTimeout(() => {
      const best = crowdedLine(A, others[state.bases], 3 ** -7); found[state.bases] = best; state.angle = best.degrees; state.offset = Math.round(best.offset * 1000) / 1000;
      button.disabled = false; button.textContent = 'Find a crowded line'; draw(); document.documentElement.dataset.search = state.bases;
    }, 30);
  }
  const place = e => { const box = canvas.getBoundingClientRect(), x = ((e.clientX - box.left) / box.width * W - M) / size, y = 1 - ((e.clientY - box.top) / box.height * W - M) / size, {nx, ny} = lineAt(rad(state.angle), 0); state.offset = Math.max(-.6, Math.min(.6, Math.round((nx * (x - .5) + ny * (y - .5)) * 1000) / 1000)); draw(); };
  let dragging = false;
  canvas.addEventListener('pointerdown', e => { dragging = true; canvas.setPointerCapture(e.pointerId); place(e); });
  canvas.addEventListener('pointermove', e => { if (dragging) place(e); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { dragging = false; });
  canvas.addEventListener('keydown', e => {
    const step = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, .005], ArrowDown: [0, -.005]}[e.key]; if (!step) return;
    e.preventDefault(); state.angle = Math.max(10, Math.min(170, state.angle + step[0])); state.offset = Math.max(-.6, Math.min(.6, Math.round((state.offset + step[1]) * 1000) / 1000)); draw();
  });
  $$('[data-bases]').forEach(b => b.addEventListener('click', () => { state.bases = b.dataset.bases; draw(); }));
  $('#slice-angle').addEventListener('input', e => { state.angle = Number(e.target.value); draw(); });
  $('#slice-offset').addEventListener('input', e => { state.offset = Number(e.target.value); draw(); });
  $('#slice-find').addEventListener('click', search);
  draw();
});

// ---------- 5. The Perron tree ----------
exhibit('#fig-kakeya', () => {
  const canvas = $('#kak-canvas'), ctx = canvas.getContext('2d'), CW = canvas.width, CH = canvas.height, KMAX = 10, bests = [], state = {k: 5, alpha: .8, best: true, needle: 70};
  let series = [], seriesFor = -1, timer = 0;
  const bestFor = k => bests[k] ||= k === 0 ? {alpha: .8, area: 1} : bestOverlap(k, k > 8 ? 300 : 400);
  function draw() {
    if (state.best) state.alpha = Math.round(bestFor(state.k).alpha * 1000) / 1000;
    const tree = perronTree(state.k, state.alpha), {N, W, h, left, apex} = tree, area = treeArea(tree);
    // the pile is symmetric about the middle of its base; it is drawn with that middle under the first apex
    const pad = 26, scale = Math.min((CW - 2 * pad) / 2.16, (CH - 2 * pad) / h), ox = CW / 2 - scale, oy = CH - pad, shift = W / 2 * (1 - state.alpha ** state.k), X = x => ox + x * scale, Y = y => oy - y * scale;
    const path = i => { ctx.beginPath(); ctx.moveTo(X(left[i] + shift), Y(0)); ctx.lineTo(X(left[i] + shift + W / N), Y(0)); ctx.lineTo(X(apex[i] + shift), Y(h)); ctx.closePath(); };
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, CW, CH);
    ctx.setLineDash([6, 5]); ctx.strokeStyle = '#b4b6b0'; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(X(0), Y(0)); ctx.lineTo(X(W), Y(0)); ctx.lineTo(X(W / 2), Y(h)); ctx.closePath(); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = 'rgb(190,204,233)'; for (let i = 0; i < N; i++) { path(i); ctx.fill(); }
    // a second, faint layer: the more triangles cover a place, the darker it is
    ctx.fillStyle = `rgba(49,94,180,${Math.min(.3, 16 / N).toFixed(4)})`; for (let i = 0; i < N; i++) { path(i); ctx.fill(); }
    if (N <= 64) { ctx.strokeStyle = 'rgba(49,94,180,.5)'; ctx.lineWidth = .8; for (let i = 0; i < N; i++) { path(i); ctx.stroke(); } }
    // the needle: the part of length 1 that starts at the apex of its thin triangle
    const stick = needle(tree, rad(state.needle)), ux = (stick.from[0] - stick.to[0]) / stick.length, uy = (stick.from[1] - stick.to[1]) / stick.length;
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 3; ctx.lineCap = 'round'; ctx.beginPath(); ctx.moveTo(X(stick.to[0] + shift), Y(stick.to[1])); ctx.lineTo(X(stick.to[0] + shift + ux), Y(stick.to[1] + uy)); ctx.stroke();
    $('#kak-k').value = state.k; $('#kak-alpha').value = state.alpha; $('#kak-best').checked = state.best; $('#kak-needle').value = state.needle;
    $('#kak-k-value').textContent = `k = ${state.k}`; $('#kak-alpha-value').textContent = `α = ${state.alpha.toFixed(3)}`; $('#kak-needle-value').textContent = `${state.needle.toFixed(1)}°, in triangle ${stick.index + 1} of ${fmt(N)}`;
    $('#kak-count').textContent = fmt(N); $('#kak-area').textContent = `${(100 * area).toFixed(1)}%`;
    $('#kak-bound').textContent = `${(100 * Math.min(1, treeBound(state.k, state.alpha))).toFixed(1)}%`;
    const dots = bests.map((b, k) => b && {x: k, y: b.area}).filter(Boolean), line = seriesFor === state.alpha ? [{points: series.map((v, k) => [k, v]), colour: OCHRE, width: 1.4}] : [];
    plot($('#kak-plot'), [...dots, {x: state.k, y: area, colour: OCHRE}], {curves: line, xrange: [0, KMAX], yrange: [0, 1.04], xticks: [0, 2, 4, 6, 8, 10].map(k => ({at: k, label: String(k)})), yticks: [0, .5, 1].map(v => ({at: v, label: String(v)})), xlabel: 'k'});
    clearTimeout(timer); if (seriesFor !== state.alpha) timer = setTimeout(() => { const alpha = state.alpha; series = []; for (let k = 0; k <= KMAX; k++) series.push(treeArea(perronTree(k, alpha), k > 8 ? 250 : 400)); seriesFor = alpha; draw(); }, 120);
  }
  $('#kak-k').addEventListener('input', e => { state.k = Number(e.target.value); draw(); });
  $('#kak-alpha').addEventListener('input', e => { state.alpha = Number(e.target.value); state.best = false; draw(); });
  $('#kak-best').addEventListener('change', e => { state.best = e.target.checked; draw(); });
  $('#kak-needle').addEventListener('input', e => { state.needle = Number(e.target.value); draw(); });
  draw();
  // the best overlap for every k, one at a time so that the page stays responsive
  (function next(k) { if (k > KMAX) { document.documentElement.dataset.kakeya = 'done'; return draw(); } bestFor(k); setTimeout(() => next(k + 1), 0); })(0);
});

// ---------- 6. Bounds for exceptional directions and for Furstenberg sets ----------
exhibit('#fig-furstenberg', () => {
  const state = {view: 'directions', dimension: 1.4, u: .9, s: .6, t: 1}, sub = '<i>s</i>';
  const ticks = values => values.map(v => ({at: v, label: String(v)}));
  function draw() {
    const directions = state.view === 'directions', svg = $('#fur-plot'), rows = [];
    pressed($$('[data-view]'), b => b.dataset.view === state.view);
    if (directions) {
      const s = state.dimension, top = Math.min(s, 1); state.u = Math.min(state.u, top);
      const b = exceptionalBounds(s, state.u), curves = [{points: [[0, 0], [top, top]], dash: true, colour: OCHRE, width: 1.3}];
      if (s > 1) curves.push({points: [[0, 0], [Math.max(0, s - 1), 0], [1, 2 - s]], dash: true, colour: MUTED, width: 1.3});
      curves.push({points: [[0, 0], [s / 2, 0], [top, 2 * top - s]], width: 2});
      plot(svg, [{x: s / 2, y: 0, used: false}, {x: state.u, y: b.sharp}], {curves, xrange: [0, 1], yrange: [0, 1.02], xticks: ticks([0, .5, 1]), yticks: ticks([0, .5, 1]), xlabel: 'u', ylabel: 'dimension of the exceptional directions, at most'});
      Object.assign($('#fur-s'), {min: .1, max: 2, step: .05, value: s}); Object.assign($('#fur-u'), {min: 0, max: top, step: .01, value: state.u});
      $('#fur-s-label').innerHTML = `Dimension of the set, ${sub}`; $('#fur-s-value').textContent = s.toFixed(2);
      $('#fur-u-label').innerHTML = 'Shadows of dimension below <i>u</i>'; $('#fur-u-value').textContent = `u = ${state.u.toFixed(2)}`;
      rows.push(['Kaufman, 1968', '<i>u</i>', b.kaufman.toFixed(2)], ['Falconer, 1982; Peres and Schlag, 2000', '1 + <i>u</i> − <i>s</i>', b.falconer === null ? 'needs s > 1' : b.falconer.toFixed(2)], ['Ren and Wang, 2023', 'max(0, 2<i>u</i> − <i>s</i>)', b.sharp.toFixed(2)]);
      $('#fur-name').textContent = 'directions whose shadow has dimension below u';
      $('#fur-caption').textContent = 'Solid blue: the bound of Ren and Wang. Dashed ochre: Kaufman. Dashed grey: Falconer, and Peres and Schlag. The open dot is Bourgain’s theorem: at u = s/2 no dimension is left. For s ≤ 1 the blue line meets Kaufman’s at u = s. For s ≥ 1 it meets Falconer’s at u = 1. Those two end values were already known to be the best possible.';
    } else {
      const s = state.s, t = state.t, value = furstenbergBound(s, t), sample = f => Array.from({length: 81}, (_, i) => [i / 40, f(s, i / 40)]);
      plot(svg, [{x: t, y: value}], {curves: [{points: sample(elementaryFurstenbergBound), dash: true, colour: MUTED, width: 1.3}, {points: sample(furstenbergBound), width: 2}], xrange: [0, 2], yrange: [0, 2.04], xticks: ticks([0, 1, 2]), yticks: ticks([0, 1, 2]), xlabel: 't', ylabel: 'dimension of the set, at least'});
      Object.assign($('#fur-s'), {min: .1, max: 1, step: .05, value: s}); Object.assign($('#fur-u'), {min: 0, max: 2, step: .05, value: t});
      $('#fur-s-label').innerHTML = 'Dimension of each slice, <i>s</i>'; $('#fur-s-value').textContent = s.toFixed(2);
      $('#fur-u-label').innerHTML = 'Dimension of the family of lines, <i>t</i>'; $('#fur-u-value').textContent = `t = ${t.toFixed(2)}`;
      const term = t <= s ? 's + t' : t <= 2 - s ? '(3s + t)/2' : 's + 1';
      rows.push(['Elementary bound', 'max(<i>s</i> + <i>t</i>/2, <i>s</i> + min(<i>s</i>, <i>t</i>))', elementaryFurstenbergBound(s, t).toFixed(2)], ['Ren and Wang, 2023', 'min(<i>s</i> + <i>t</i>, (3<i>s</i> + <i>t</i>)/2, <i>s</i> + 1)', value.toFixed(2)], ['The smallest term here', term.replace(/[st]/g, c => `<i>${c}</i>`), value.toFixed(2)]);
      $('#fur-name').textContent = 'a family of lines of dimension t, each with a slice of dimension s';
      $('#fur-caption').textContent = 'Solid blue: the bound of Ren and Wang. Dashed grey: the elementary bound that was known before. The two agree for t ≤ s and at t = 2. For s = t = 1, a Kakeya set, the bound is 2.';
    }
    $('#fur-table tbody').innerHTML = rows.map((r, i) => `<tr class="${r[0].startsWith('Ren') ? 'active' : ''}"><th scope="row">${r[0]}</th><td>${r[1]}</td><td data-bound="${i}">${r[2]}</td></tr>`).join('');
  }
  $$('[data-view]').forEach(b => b.addEventListener('click', () => { state.view = b.dataset.view; draw(); }));
  $('#fur-s').addEventListener('input', e => { state[state.view === 'directions' ? 'dimension' : 's'] = Number(e.target.value); draw(); });
  $('#fur-u').addEventListener('input', e => { state[state.view === 'directions' ? 'u' : 't'] = Number(e.target.value); draw(); });
  draw();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
document.documentElement.dataset.ready = 'true';
