import {$, $$, fmt, trackReading, PAPER, BLUE, RED, OCHRE, hues, rgb} from '../book.mjs';
import {exhibit, plot, fitLine, pressed, MUTED, playable} from '../exhibit.mjs';
import {bernoulliHistogram, histogramMoments, selfSimilarParts, similarityDimension, units, multinacci, rootOf, exactLevels, LINE as TWO_MAPS, overlapTable, lowestTerms, shadowLevels, shadowCover, kenyonSeparated, shadowPieces, shadowWidth, minGaps, minGapsRational, minGapsExact, fatGasketDensity, ZERO_AREA_BELOW, INTERIOR_FROM, goldenGasketDimension, gasketPieceCounts} from './engine.mjs';

const GOLDEN = rootOf(units.golden.reduce), PLASTIC = rootOf(units.plastic.reduce), INK = '#20262a';
// Canvas text is drawn large: the canvases are shown at about half their pixel width.
const SANS = '19px Geist, sans-serif', MONO = '17px GeistMono, monospace';
const label = (ctx, text, x, y, align = 'left', colour = MUTED, font = SANS) => { ctx.font = font; ctx.fillStyle = colour; ctx.textAlign = align; ctx.fillText(text, x, y); };
// A small number as HTML: 2.87 × 10⁻¹⁰ with a real superscript.
const power = x => { const [m, e] = x.toExponential(2).split('e'); return `${m} × 10<sup>${String(Number(e)).replace('-', '−')}</sup>`; };

// ---------- 1. Bernoulli convolutions ----------
exhibit('#fig-bernoulli', () => {
  const canvas = $('#bern-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, ALL = 25;
  const special = {
    half: {value: .5, name: 'uniform', known: 'The two copies meet end to end. The distribution is uniform: the signs are the binary digits of a random number.'},
    golden: {value: GOLDEN, name: 'inverse golden ratio', known: 'Singular (Erdős, 1939). Its dimension is 0.9957, too close to 1 for any picture to show.'},
    root2: {value: Math.SQRT1_2, name: '0.7071…', known: 'A trapezoid: the sum of two independent uniform variables (Wintner, 1935).'},
    plastic: {value: PLASTIC, name: 'inverse of the smallest Pisot number', known: 'Singular (Erdős, 1939): 1/λ = 1.3247… is a Pisot number.'},
    root3: {value: 2 ** (-1 / 3), name: '0.7937…', known: 'A smooth density: the sum of three independent uniform variables (Wintner, 1935).'}
  };
  const state = {lambda: GOLDEN, key: 'golden', terms: ALL};
  function draw() {
    const lambda = state.lambda, whole = bernoulliHistogram(lambda), all = state.terms >= ALL || state.terms > whole.terms;
    const before = all ? whole : bernoulliHistogram(lambda, {terms: state.terms - 1}), {left, right} = selfSimilarParts(before.mass, lambda), n = left.length;
    const total = Float64Array.from(left, (v, i) => v + right[i]), peak = Math.max(...total);
    const x0 = 16, x1 = W - 16, base = H - 98, top = 18, px = i => x0 + i / n * (x1 - x0), py = v => base - v / peak * (base - top);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    // the copy made by the first map, then the copy made by the second stacked on it
    ctx.fillStyle = 'rgba(49,94,180,.88)'; ctx.beginPath(); ctx.moveTo(x0, base);
    for (let i = 0; i < n; i++) { ctx.lineTo(px(i), py(left[i])); ctx.lineTo(px(i + 1), py(left[i])); }
    ctx.lineTo(x1, base); ctx.fill();
    ctx.fillStyle = 'rgba(161,76,35,.82)'; ctx.beginPath(); ctx.moveTo(x0, py(left[0]));
    for (let i = 0; i < n; i++) { ctx.lineTo(px(i), py(total[i])); ctx.lineTo(px(i + 1), py(total[i])); }
    for (let i = n - 1; i >= 0; i--) { ctx.lineTo(px(i + 1), py(left[i])); ctx.lineTo(px(i), py(left[i])); }
    ctx.fill();
    ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(x0, base + .5); ctx.lineTo(x1, base + .5); ctx.stroke();
    // where each copy lies: the first map covers [−1, 2λ − 1] of the range, the second [1 − 2λ, 1]
    const at = x => x0 + (x + 1) / 2 * (x1 - x0);
    ctx.fillStyle = BLUE; ctx.fillRect(at(-1), base + 12, at(2 * lambda - 1) - at(-1), 23);
    ctx.fillStyle = OCHRE; ctx.fillRect(at(1 - 2 * lambda), base + 39, at(1) - at(1 - 2 * lambda), 23);
    label(ctx, 'copy made by the first map', x0 + 9, base + 30, 'left', PAPER); label(ctx, 'copy made by the second map', x1 - 9, base + 57, 'right', PAPER);
    const end = 1 / (1 - lambda);
    label(ctx, `−${end.toFixed(2)}`, x0, H - 11); label(ctx, '0', at(0), H - 11, 'center'); label(ctx, end.toFixed(2), x1, H - 11, 'right');
    const moments = histogramMoments(total), t = all ? Infinity : state.terms, exact = (1 - lambda ** (2 * t)) / (1 - lambda * lambda), sim = similarityDimension(2, lambda);
    $('#bern-value').textContent = `λ = ${lambda.toFixed(4)}`; $('#bern-name').textContent = state.key ? special[state.key].name : '';
    $('#bern-terms-value').textContent = all ? `all (${whole.terms} are enough for this picture)` : `the first ${state.terms}: ${fmt(2 ** state.terms)} words`;
    $('#bern-sim').textContent = sim > 1 + 1e-9 ? `${sim.toFixed(3)} (> 1)` : sim.toFixed(3);
    $('#bern-overlap').textContent = `${(100 * (2 * lambda - 1)).toFixed(1)}%`;
    $('#bern-variance').textContent = `${(moments.variance / (1 - lambda) ** 2).toFixed(3)} · ${exact.toFixed(3)}`;
    $('#bern-known').textContent = state.key ? special[state.key].known : 'For almost every λ there is a density (Solomyak, 1995). That theorem says nothing about one given value, such as this one.';
    $('#bern-lambda').value = lambda; $('#bern-terms').value = Math.min(ALL, state.terms);
    pressed($$('[data-lambda]'), b => b.dataset.lambda === state.key);
  }
  $('#bern-lambda').addEventListener('input', e => { state.lambda = Number(e.target.value); state.key = Object.keys(special).find(k => Math.abs(special[k].value - state.lambda) < 1e-9) || null; draw(); });
  $('#bern-terms').addEventListener('input', e => { state.terms = Number(e.target.value); draw(); });
  $$('[data-lambda]').forEach(b => b.addEventListener('click', () => { state.key = b.dataset.lambda; state.lambda = special[state.key].value; draw(); }));
  draw();
});

// ---------- 2. Exact overlaps ----------
exhibit('#fig-golden', () => {
  const canvas = $('#golden-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, H = canvas.height, DRAWN = 10;
  const systems = {
    golden: {reduce: units.golden.reduce, deep: 22, relation: 'λ + λ² = 1'},
    tribonacci: {reduce: units.tribonacci.reduce, deep: 17, relation: 'λ + λ² + λ³ = 1'},
    free: {lambda: 2 / 3, relation: 'λ = ⅔ satisfies no such relation'}
  };
  const state = {key: 'golden', level: 7, hit: null}, loaded = {};
  function load(key) {
    if (loaded[key]) return loaded[key];
    const system = systems[key]; let lambda, levels, table;
    if (system.reduce) {
      lambda = rootOf(system.reduce);
      levels = exactLevels(system.reduce, TWO_MAPS, DRAWN).map(level => level.map(p => ({x: p.x[0], count: p.count})));
      table = overlapTable(system.reduce, system.deep);
    } else {
      // A fraction is not an algebraic integer, so no two words can meet: every point is reached by one word.
      lambda = system.lambda; levels = [[{x: 0, count: 1}]];
      for (let k = 0; k < DRAWN; k++) levels.push(levels[k].flatMap(p => [{x: p.x, count: 1}, {x: p.x + lambda ** k, count: 1}]));
      table = Array.from({length: 23}, (_, n) => ({n, words: 2 ** n, points: 2 ** n, entropy: n, estimate: 1 / Math.log2(1 / lambda)}));
    }
    levels.forEach(level => level.sort((a, b) => a.x - b.x));
    // start on the first point that two words share
    const k = levels.findIndex(level => level.some(p => p.count > 1)), first = k < 0 ? {k: 3, i: 4} : {k, i: levels[k].findIndex(p => p.count > 1)};
    return loaded[key] = {...system, lambda, levels, table, first};
  }
  // The words b₀b₁…b_{k−1} whose sum Σ b_j λ^j is the point x.
  function wordsOf(system, k, x) {
    const out = [];
    for (let w = 0; w < 2 ** k; w++) { let v = 0; for (let j = 0; j < k; j++) if (w >> j & 1) v += system.lambda ** j; if (Math.abs(v - x) < 1e-9) out.push(Array.from({length: k}, (_, j) => w >> j & 1).join('')); }
    return out;
  }
  function geometry(system) {
    const L = state.level, span = 1 / (1 - system.lambda), left = 46, right = 20, top = 30, rowH = (H - top - 26) / L;
    return {L, px: x => left + x / span * (W - left - right), py: k => top + k * rowH, radius: k => k <= 6 ? 3.3 : k <= 8 ? 2.3 : 1.6};
  }
  function draw() {
    const system = load(state.key), {lambda, levels, table} = system, {L, px, py, radius} = geometry(system);
    if (!state.hit || state.hit.k > L) state.hit = system.first.k <= L ? {...system.first} : {k: L, i: 0};
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    for (let k = 0; k <= L; k++) label(ctx, String(k), 10, py(k) + 6, 'left', MUTED, MONO);
    ctx.strokeStyle = 'rgba(49,94,180,.24)'; ctx.lineWidth = 1; ctx.beginPath();
    for (let k = 0; k < L; k++) for (const p of levels[k]) { ctx.moveTo(px(p.x), py(k)); ctx.lineTo(px(p.x), py(k + 1)); ctx.moveTo(px(p.x), py(k)); ctx.lineTo(px(p.x + lambda ** k), py(k + 1)); }
    ctx.stroke();
    for (let k = 0; k <= L; k++) for (const p of levels[k]) {
      const shared = p.count > 1; ctx.fillStyle = shared ? RED : BLUE; ctx.beginPath(); ctx.arc(px(p.x), py(k), radius(k) + (shared ? .8 : 0), 0, 2 * Math.PI); ctx.fill();
    }
    const hit = levels[state.hit.k][state.hit.i];
    ctx.strokeStyle = INK; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.arc(px(hit.x), py(state.hit.k), radius(state.hit.k) + 4.5, 0, 2 * Math.PI); ctx.stroke();
    const words = wordsOf(system, state.hit.k, hit.x), shown = words.slice(0, 6).join(', ') + (words.length > 6 ? ', …' : '');
    $('#golden-hit').textContent = `Ringed: level ${state.hit.k}, the point ${hit.x.toFixed(4)}. ${words.length === 1 ? `One word reaches it: ${shown}.` : `${words.length} words reach it: ${shown}.`} Move the pointer over a dot, or focus the figure and use the arrow keys.`;
    const row = table[L], last = table.at(-1), bits = Math.log2(1 / lambda), N = table.length - 1;
    plot($('#golden-plot'), table.flatMap(r => [{x: r.n, y: Math.log2(r.points), small: true, colour: BLUE}, {x: r.n, y: r.entropy, small: true, colour: OCHRE}]),
      {guide: {slope: 1, intercept: 0}, xrange: [0, N], yrange: [0, N], xticks: [0, 10, 20].filter(t => t <= N).map(at => ({at, label: at})), yticks: [10, 20].filter(t => t <= N).map(at => ({at, label: at})), xlabel: 'level n', ylabel: 'bits'});
    $('#golden-relation').textContent = system.relation; $('#golden-level-value').textContent = `0 to ${L}`;
    $('#golden-words').textContent = fmt(row.words); $('#golden-points').textContent = fmt(row.points); $('#golden-entropy').textContent = `${row.entropy.toFixed(3)} bits`;
    $('#golden-dim').textContent = system.reduce ? last.estimate.toFixed(4) : `min{1, ${(1 / bits).toFixed(3)}} = 1`;
    $('#golden-deep').textContent = system.reduce ? `level ${last.n}` : 'every level';
    pressed($$('[data-unit]'), b => b.dataset.unit === state.key);
  }
  $$('[data-unit]').forEach(b => b.addEventListener('click', () => { state.key = b.dataset.unit; state.hit = null; draw(); }));
  $('#golden-level').addEventListener('input', e => { state.level = Number(e.target.value); draw(); });
  const point = e => {
    const system = load(state.key), {L, px, py} = geometry(system), r = canvas.getBoundingClientRect(), x = (e.clientX - r.left) / r.width * W, y = (e.clientY - r.top) / r.height * H;
    let best = null, distance = 18;
    for (let k = 1; k <= L; k++) system.levels[k].forEach((p, i) => { const d = Math.hypot(px(p.x) - x, py(k) - y); if (d < distance) { distance = d; best = {k, i}; } });
    if (best && (best.k !== state.hit.k || best.i !== state.hit.i)) { state.hit = best; draw(); }
  };
  canvas.addEventListener('pointermove', point); canvas.addEventListener('pointerdown', point);
  canvas.addEventListener('keydown', e => {
    const step = {ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowUp: [-1, 0], ArrowDown: [1, 0]}[e.key]; if (!step) return;
    e.preventDefault(); const system = load(state.key), k = Math.max(1, Math.min(state.level, state.hit.k + step[0])), here = system.levels[state.hit.k][state.hit.i].x;
    let i = state.hit.i + step[1];
    // changing level keeps the place: go to the nearest point of the new row
    if (k !== state.hit.k) i = system.levels[k].reduce((best, p, j) => Math.abs(p.x - here) < Math.abs(system.levels[k][best].x - here) ? j : best, 0);
    state.hit = {k, i: Math.max(0, Math.min(system.levels[k].length - 1, i))}; draw();
  });
  draw();
});

// ---------- 3. Shadows of a gasket ----------
exhibit('#fig-gasket', () => {
  const canvas = $('#gasket-canvas'), ctx = canvas.getContext('2d'), W = canvas.width, ROWS = 7, tint = (c, a) => `rgba(${c.join(',')},${a})`;
  const fractions = [];
  for (let q = 1; q <= 6; q++) for (let p = 0; p <= 3 * q; p++) { const [a, b] = lowestTerms(p, q); if (a === p && b === q) fractions.push({p, q, u: p / q}); }
  fractions.sort((a, b) => a.u - b.u);
  const irrational = {sqrt2: {u: Math.SQRT2, name: '√2 = 1.4142…'}, phi: {u: 1 / GOLDEN, name: 'the golden ratio, 1.6180…'}, pi: {u: Math.PI / 2, name: 'π/2 = 1.5708…'}};
  const state = {index: fractions.findIndex(f => f.p === 1 && f.q === 1), key: null}, slider = $('#gasket-slider');
  slider.max = fractions.length - 1;
  // corners of the level-3 pieces of the gasket with corners (0,0), (1,0), (0,1): three maps x/3 + (2/3)·corner
  const corner = [[0, 0], [1, 0], [0, 1]], pieces = [];
  for (let w = 0; w < 27; w++) { let x = 0, y = 0, d = w, first = 0; for (let k = 0; k < 3; k++) { const digit = d % 3; d = Math.floor(d / 3); if (k === 0) first = digit; x += 2 / 3 * corner[digit][0] * 3 ** -k; y += 2 / 3 * corner[digit][1] * 3 ** -k; } pieces.push({x, y, first}); }
  function draw() {
    const fraction = state.key ? null : fractions[state.index], u = fraction ? fraction.u : irrational[state.key].u;
    const theta = Math.atan(u), c = Math.cos(theta), s = Math.sin(theta), S = 300, cx = W / 2, cy = 238, floor = 480;
    const X = (x, y) => cx + S * ((x - 1 / 3) * c + (y - 1 / 3) * s), Y = (x, y) => cy + S * ((x - 1 / 3) * s - (y - 1 / 3) * c);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, canvas.height);
    // each first-level piece casts a band straight down
    corner.forEach((v, i) => { const xs = [[0, 0], [1 / 3, 0], [0, 1 / 3]].map(([a, b]) => X(2 / 3 * v[0] + a, 2 / 3 * v[1] + b)); ctx.fillStyle = tint(hues[i], .09); ctx.fillRect(Math.min(...xs), 14, Math.max(...xs) - Math.min(...xs), floor - 14); });
    const triangle = (x, y, size) => { ctx.beginPath(); ctx.moveTo(X(x, y), Y(x, y)); ctx.lineTo(X(x + size, y), Y(x + size, y)); ctx.lineTo(X(x, y + size), Y(x, y + size)); ctx.closePath(); };
    // the three copies of the first level in outline, the 27 pieces of the third level filled
    corner.forEach((v, i) => { triangle(2 / 3 * v[0], 2 / 3 * v[1], 1 / 3); ctx.fillStyle = tint(hues[i], .1); ctx.fill(); ctx.strokeStyle = tint(hues[i], .55); ctx.lineWidth = 1.2; ctx.stroke(); });
    for (const piece of pieces) { triangle(piece.x, piece.y, 3 ** -3); ctx.fillStyle = rgb(hues[piece.first]); ctx.fill(); }
    ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(16, floor + .5); ctx.lineTo(W - 16, floor + .5); ctx.stroke();
    label(ctx, 'the shadow, level by level', W - 16, floor - 9, 'right');
    // rows of the shadow: a point t of the attractor of x/3, (x+1)/3, (x+u)/3 lies at 2·cos θ·t along the floor
    const along = t => cx + S * (2 * c * t - (c + s) / 3), levels = fraction ? shadowLevels(fraction.p, fraction.q, 12) : null;
    for (let k = 1; k <= ROWS; k++) {
      const y = floor + 10 + (k - 1) * 21, width = Math.max(1, S * 2 * c * shadowWidth(u) * 3 ** -k);
      label(ctx, String(k), 16, y + 13, 'left', MUTED, MONO);
      // level 1: the three pieces one above another, in the colours of the three copies, so that an overlap shows
      if (k === 1) { [0, 1, u].forEach((digit, i) => { ctx.fillStyle = rgb(hues[i]); ctx.fillRect(along(digit / 3), y + 5 * i, width, 4); }); continue; }
      if (levels) levels[k].values.forEach((value, i) => { const shared = levels[k].counts[i] > 1; ctx.fillStyle = shared ? 'rgba(161,76,35,.85)' : 'rgba(49,94,180,.55)'; ctx.fillRect(along(value / (fraction.q * 3 ** k)), y, width, 14); });
      else { ctx.fillStyle = 'rgba(49,94,180,.5)'; for (const t of shadowPieces(u, k)) ctx.fillRect(along(t), y, width, 14); }
    }
    const all = 3 ** 12;
    if (fraction) {
      const {p, q} = fraction, separated = kenyonSeparated(p, q), counts = levels.map(level => level.values.length);
      $('#gasket-u').textContent = q === 1 ? `u = ${p}` : `u = ${p}/${q} = ${u.toFixed(3)}`;
      $('#gasket-kind').textContent = `p = ${p}, q = ${q}`;
      $('#gasket-rule').textContent = `${separated ? 'yes' : 'no'}: p + q = ${p + q}`;
      $('#gasket-pieces').textContent = `${fmt(counts[12])} of ${fmt(all)}`;
      $('#gasket-dim').textContent = separated ? '1' : `about ${(Math.log(counts[12] / counts[11]) / Math.log(3)).toFixed(3)}`;
      $('#gasket-length').textContent = separated ? `positive, at most ${shadowCover(p, q, 12).toFixed(3)}` : 'zero';
      $('#gasket-note').textContent = separated ? `No two words give the same piece, and the count is the full 3¹². Kenyon proved that the shadow then has positive length. The pieces of level 12 cover the length shown, an upper bound. The exact length is 1/q = ${(1 / q).toFixed(3)} (Głąb and Kula, preprint 2025).` : 'Different words give the same piece. The dimension shown is estimated from the growth of the count between levels 11 and 12.';
    } else {
      $('#gasket-u').textContent = `u = ${irrational[state.key].name}`; $('#gasket-kind').textContent = 'not a fraction';
      $('#gasket-rule').textContent = 'u is not a fraction'; $('#gasket-pieces').textContent = `${fmt(all)} of ${fmt(all)}`;
      $('#gasket-dim').textContent = '1 (Hochman, 2014)'; $('#gasket-length').textContent = 'zero (Kenyon, 1997)';
      $('#gasket-note').textContent = 'Two words can never give the same piece here, because that would make u a fraction. The pieces still overlap so much that the shadow has length zero.';
    }
    slider.value = state.index; slider.classList.toggle('is-idle', Boolean(state.key)); pressed($$('[data-irrational]'), b => b.dataset.irrational === state.key);
  }
  slider.addEventListener('input', e => { state.index = Number(e.target.value); state.key = null; draw(); });
  $$('[data-irrational]').forEach(b => b.addEventListener('click', () => { state.key = b.dataset.irrational; draw(); }));
  draw();
});

// ---------- 4. How close two pieces come ----------
exhibit('#fig-separation', () => {
  const LEVELS = 20;
  const exact = {
    twothirds: {lambda: 2 / 3, name: 'λ = 2/3', run: () => minGapsRational(2, 3, LEVELS), note: 'Whole-number arithmetic. At every level the closest pieces are exactly 3⁻ⁿ apart, the smallest distance that a fraction with denominator 3ⁿ allows.'},
    seventenths: {lambda: .7, name: 'λ = 7/10', run: () => minGapsRational(7, 10, LEVELS), note: 'Whole-number arithmetic. It stops at level 15, where the whole numbers reach the limit of what double precision stores exactly.'},
    golden: {lambda: GOLDEN, name: 'λ = 0.6180…, λ + λ² = 1', run: () => minGapsExact(units.golden.reduce, LEVELS), note: 'Exact arithmetic. The words 100 and 011 meet at level 3, so Δ is zero from there on. The points that differ stay about λⁿ apart.'},
    plastic: {lambda: PLASTIC, name: 'λ = 0.7549…, λ² + λ³ = 1', run: () => minGapsExact(units.plastic.reduce, LEVELS), note: 'Exact arithmetic. The words 1000 and 0011 meet at level 4, so Δ is zero from there on. The points that differ stay about λⁿ apart.'}
  };
  const state = {key: 'twothirds', lambda: 2 / 3};
  function draw() {
    const preset = exact[state.key];
    // In double precision the series stops before rounding could decide which pieces are closest.
    let rows = preset ? preset.run() : minGaps(state.lambda, LEVELS);
    if (!preset) { const stop = rows.findIndex(g => g.gap < 1e-12); if (stop >= 0) rows = rows.slice(0, stop); }
    const bits = g => -Math.log2(g), positive = rows.filter(g => g.gap > 0), split = rows.filter(g => g.gap === 0), last = rows.at(-1);
    const points = [...positive.map(g => ({x: g.n, y: bits(g.gap)})), ...split.map(g => ({x: g.n, y: bits(g.distinct), colour: OCHRE}))];
    const top = Math.max(24, 4 * Math.ceil(Math.max(...points.map(p => p.y)) / 4 + .5));
    plot($('#gap-plot'), points, {
      fit: positive.length >= 3 ? fitLine(positive.map(g => ({x: g.n, y: bits(g.gap)}))) : null,
      curves: [{points: Array.from({length: LEVELS}, (_, k) => [k + 1, Math.log2(2 ** (k + 1) - 1)]), colour: MUTED, dash: true, width: 1.3}],
      xrange: [0, LEVELS + 1], yrange: [0, top], xticks: [5, 10, 15, 20].map(at => ({at, label: at})), yticks: [8, 16, 24, 32, 40].filter(t => t < top).map(at => ({at, label: at})), xlabel: 'level n', ylabel: '−log₂ Δ'
    });
    $('#gap-value').textContent = preset ? preset.name : `λ = ${state.lambda.toFixed(3)}`; $('#gap-name').textContent = preset ? 'exact arithmetic' : 'double precision';
    $('#gap-level').textContent = last.n;
    $('#gap-delta').innerHTML = last.gap > 0 ? power(last.gap) : `0 from level ${split[0].n} on`;
    $('#gap-rate').textContent = last.gap > 0 ? `${(bits(last.gap) / last.n).toFixed(3)} bits` : 'no finite value';
    $('#gap-distinct').innerHTML = split.length ? power(last.distinct) : 'the same as Δ';
    $('#gap-distinct-rate').textContent = split.length ? `${(bits(last.distinct) / last.n).toFixed(3)} bits` : 'the same';
    $('#gap-note').textContent = preset ? preset.note : `Double precision. The series stops before Δ falls below 10⁻¹², where rounding could decide the answer.${rows.length < LEVELS ? ` Here it stops at level ${last.n}.` : ''}`;
    $('#gap-lambda').value = state.lambda; pressed($$('[data-gap]'), b => b.dataset.gap === state.key);
  }
  $('#gap-lambda').addEventListener('input', e => { state.lambda = Number(e.target.value); state.key = null; draw(); });
  $$('[data-gap]').forEach(b => b.addEventListener('click', () => { state.key = b.dataset.gap; state.lambda = exact[state.key].lambda; draw(); }));
  draw();
});

// ---------- 5. A fat gasket ----------
exhibit('#fig-plane', () => {
  const canvas = $('#fat-canvas'), ctx = canvas.getContext('2d'), small = document.createElement('canvas'), LEVEL = 9, words = 3 ** LEVEL;
  const special = {
    half: {value: .5, name: 'the Sierpiński gasket'}, omega3: {value: rootOf(multinacci(3)), m: 3, name: 'λ + λ² + λ³ = 1'}, root3: {value: ZERO_AREA_BELOW, name: '3λ² = 1'},
    golden: {value: GOLDEN, m: 2, name: 'λ + λ² = 1, a golden gasket'}, interior: {value: INTERIOR_FROM, name: 'λ³ − λ² + λ = ½'}, twothirds: {value: 2 / 3, name: 'the whole triangle'}
  };
  const state = {lambda: GOLDEN, key: 'golden'}, counted = {};
  // What is proved for this one value of λ.
  function facts(lambda, preset) {
    const sim = similarityDimension(3, lambda);
    if (preset?.m) return {area: 'zero (proved here)', dimension: goldenGasketDimension(preset.m).dimension.toFixed(4)};
    if (lambda <= .5 + 1e-12) return {area: 'zero', dimension: `${sim.toFixed(4)} = log 3 / log 2`};
    if (lambda < ZERO_AREA_BELOW - 1e-12) return {area: 'zero (every λ < 0.577…)', dimension: `at most ${sim.toFixed(3)}`};
    if (lambda < INTERIOR_FROM - 1e-9) return {area: 'not decided here', dimension: 'at most 2'};
    return {area: lambda >= 2 / 3 - 1e-12 ? 'the whole triangle' : 'positive: contains a disc', dimension: '2'};
  }
  function draw() {
    const lambda = state.lambda, preset = special[state.key], density = fatGasketDensity(lambda, {size: 512, samples: 2e6}), {size, height, counts, max} = density;
    small.width = size; small.height = height;
    const sc = small.getContext('2d'), image = sc.createImageData(size, height), scale = 1 / Math.log(1 + max);
    for (let i = 0; i < counts.length; i++) {
      const t = counts[i] ? (.12 + .88 * Math.log(1 + counts[i]) * scale) : 0, k = 4 * i;
      image.data[k] = 255 - t * (255 - 24); image.data[k + 1] = 254 - t * (254 - 52); image.data[k + 2] = 250 - t * (250 - 120); image.data[k + 3] = 255;
    }
    sc.putImageData(image, 0, 0); ctx.fillStyle = PAPER; ctx.fillRect(0, 0, canvas.width, canvas.height); ctx.drawImage(small, 0, 0, canvas.width, canvas.height);
    ctx.strokeStyle = 'rgba(32,38,42,.35)'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(.5, canvas.height - .5); ctx.lineTo(canvas.width - .5, canvas.height - .5); ctx.lineTo(canvas.width / 2, .5); ctx.closePath(); ctx.stroke();
    const sim = similarityDimension(3, lambda), known = facts(lambda, preset);
    let pieces = 'not counted';
    if (preset?.m) pieces = fmt((counted[preset.m] ||= gasketPieceCounts(preset.m, LEVEL))[LEVEL]);
    else if (state.key === 'half') pieces = fmt(words);
    $('#fat-value').textContent = `λ = ${lambda.toFixed(4)}`; $('#fat-name').textContent = preset ? preset.name : '';
    $('#fat-sim').textContent = sim > 2 + 1e-9 ? `${sim.toFixed(3)} (> 2)` : sim.toFixed(3);
    $('#fat-area').textContent = known.area; $('#fat-dim').textContent = known.dimension; $('#fat-pieces').textContent = pieces;
    $('#fat-reached').textContent = `${(100 * density.reached).toFixed(0)}%`;
    $('#fat-lambda').value = lambda; pressed($$('[data-fat]'), b => b.dataset.fat === state.key);
  }
  $('#fat-lambda').addEventListener('input', e => { state.lambda = Number(e.target.value); state.key = Object.keys(special).find(k => Math.abs(special[k].value - state.lambda) < 1e-9) || null; draw(); });
  $$('[data-fat]').forEach(b => b.addEventListener('click', () => { state.key = b.dataset.fat; state.lambda = special[state.key].value; draw(); }));
  draw();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
document.documentElement.dataset.ready = 'true';
