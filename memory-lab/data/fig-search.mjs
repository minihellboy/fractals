// Exhibit 1 of "Fractals with data": the nearest point, found with a hierarchy of nets.
import {$, $$, fmt, PAPER, BLUE, OCHRE, RED, hues} from '../book.mjs';
import {pressed, plot, INK, MUTED} from '../exhibit.mjs';
import {SETS, sample, buildNetsSteps, nearest, sampleQueries, netDimension, netSize, netPoints} from './engine-search.mjs';

// n is the number of points; q is the query that the set starts with.
const SHOWN = {
  gasket: {n: 8000, q: [.625, .3125], exact: '≈ 1.585'},
  circle: {n: 8000, q: [.8125, .78125], exact: '1'},
  square: {n: 8000, q: [.625, .3125], exact: '2'},
  cube: {n: 4000, q: [.625, .3125], exact: '8'}
};
const SIZES = [125, 250, 500, 1000, 2000, 4000, 8000], QUERIES = 300, MARGIN = .06;
const rgba = (c, a) => `rgba(${c[0]},${c[1]},${c[2]},${a})`, blue = hues[0];
const fraction = level => level >= 0 ? fmt(2 ** level) : `1/${fmt(2 ** -level)}`;

export function build(el) {
  const canvas = $('#search-canvas', el), ctx = canvas.getContext('2d'), W = canvas.width, slider = $('#search-level', el), buttons = $$('[data-search-set]', el);
  const scale = W / (1 + 2 * MARGIN), X = x => (x + MARGIN) * scale, Y = y => W - (y + MARGIN) * scale;
  const sets = {}, jobs = []; let current, timer = 0;

  // A set is made when it is first needed. Its nets, its mean cost and its curve arrive later, from prepare().
  function setOf(kind) {
    if (sets[kind]) return sets[kind];
    const {n, q} = SHOWN[kind], {dim} = SETS[kind], points = sample(kind, n, 1), dots = document.createElement('canvas'), layer = document.createElement('canvas');
    dots.width = dots.height = layer.width = layer.height = W;
    const d = dots.getContext('2d'); d.fillStyle = rgba(INK, .2);
    for (let p = 0; p < n; p++) d.fillRect(X(points[p * dim]) - .8, Y(points[p * dim + 1]) - .8, 1.6, 1.6);
    return sets[kind] = {kind, n, dim, points, dots, layer, layerStep: -1, q: Array.from({length: dim}, (_, k) => k < 2 ? q[k] : .5), queries: sampleQueries(kind, QUERIES), nets: null, progress: 0, step: 0, fit: null, mean: null, curve: [], queued: false};
  }

  // The work for one set, in steps of a few milliseconds: the nets, then the mean cost for 300 queries,
  // then the same for the first 125, 250, … points, which gives the curve of the plot.
  function* prepare(set) {
    const steps = buildNetsSteps(set.points, set.dim); let step;
    while (!(step = steps.next()).done) { set.progress = step.value; if (set === current) status(set); yield; }
    set.nets = step.value; set.fit = netDimension(set.nets); set.step = set.nets.top - set.nets.bottom;
    if (set === current) { fresh(set); draw(); }
    yield;
    for (const m of [set.n, ...SIZES.filter(m => m < set.n)]) {
      let nets = set.nets, sum = 0;
      if (m < set.n) { const part = buildNetsSteps(set.points.subarray(0, m * set.dim), set.dim); while (!(step = part.next()).done) yield; nets = step.value; }
      for (let k = 0; k < QUERIES; k++) { sum += nearest(nets, set.queries[k]).computed; if (k % 20 === 19) yield; }
      set.curve.push({n: m, mean: sum / QUERIES}); if (m === set.n) set.mean = sum / QUERIES;
      if (set === current) report(set);
      yield;
    }
  }
  function pump() {
    if (timer) return;
    const run = () => {
      const end = performance.now() + 12; timer = 0;
      while (jobs.length && performance.now() < end) if (jobs[0].work.next().done) jobs.shift();
      if (jobs.length) timer = setTimeout(run, 0);
    };
    timer = setTimeout(run, 0);
  }
  // Puts the work for a set at the head of the queue, or at its end.
  function queue(set, first) {
    const at = jobs.findIndex(j => j.set === set);
    if (!set.queued) { set.queued = true; jobs[first ? 'unshift' : 'push']({set, work: prepare(set)}); }
    else if (first && at > 0) jobs.unshift(...jobs.splice(at, 1));
    pump();
  }

  function status(set) {
    $('#search-level-value', el).textContent = `building the nets · ${Math.round(100 * set.progress)}%`;
  }
  // The slider follows the number of levels of the set.
  function fresh(set) {
    const last = set.nets.top - set.nets.bottom;
    slider.disabled = false; slider.max = last; slider.value = set.step;
  }
  // The net of the level shown, as dark dots. It is drawn again only when the level changes.
  function netLayer(set, step) {
    if (set.layerStep === step) return set.layer;
    const c = set.layer.getContext('2d'), {points, dim, nets} = set; c.clearRect(0, 0, W, W); c.fillStyle = rgba(INK, .8);
    for (const p of netPoints(nets, nets.top - step)) c.fillRect(X(points[p * dim]) - 1.3, Y(points[p * dim + 1]) - 1.3, 2.6, 2.6);
    set.layerStep = step; return set.layer;
  }
  function report(set) {
    const {nets, n} = set;
    $('#search-full', el).textContent = fmt(n);
    $('#search-exact', el).textContent = SHOWN[set.kind].exact;
    $('#search-mean', el).textContent = set.mean === null ? '…' : set.mean < 1000 ? set.mean.toFixed(1) : fmt(Math.round(set.mean));
    $('#search-dim', el).textContent = !nets ? '…' : Number.isFinite(set.fit.dimension) ? set.fit.dimension.toFixed(2) : 'no fit';
    const dotsOf = set.curve.map(c => ({x: Math.log10(c.n), y: Math.log10(c.mean), colour: c.n === n ? OCHRE : BLUE}));
    plot($('#search-plot', el), dotsOf, {guide: {slope: 1, intercept: 0}, xrange: [2, 4], yrange: [1, 4], xlabel: 'points n', ylabel: 'distances',
      curves: dotsOf.length > 1 ? [{points: dotsOf.slice().sort((a, b) => a.x - b.x).map(p => [p.x, p.y]), width: 1.2}] : [{points: [[2, 1], [2, 1]], width: 0}],
      xticks: [125, 1000, 8000].map(v => ({at: Math.log10(v), label: fmt(v)})), yticks: [10, 100, 1000].map(v => ({at: Math.log10(v), label: fmt(v)}))});
  }

  function draw() {
    const set = current, {points, dim, nets} = set;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, W); ctx.drawImage(set.dots, 0, 0);
    const qx = X(set.q[0]), qy = Y(set.q[1]);
    const mark = () => { ctx.fillStyle = RED; ctx.beginPath(); ctx.arc(qx, qy, 5.5, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.stroke(); };
    pressed(buttons, b => b.dataset.searchSet === set.kind);
    if (!nets) {
      mark(); slider.disabled = true; status(set); report(set);
      for (const id of ['net', 'kept', 'so-far', 'cost']) $(`#search-${id}`, el).textContent = '…';
      return;
    }
    const found = nearest(nets, set.q, true), last = nets.top - nets.bottom, k = Math.max(0, Math.min(last, set.step)), now = found.steps[k];
    const radius = lv => 3 + 14 * (lv - nets.bottom) / Math.max(1, last), at = p => [X(points[p * dim]), Y(points[p * dim + 1])];
    ctx.drawImage(netLayer(set, k), 0, 0);
    // the limit for candidates: a circle around the query, where the points have two coordinates
    if (dim === 2) { ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2; ctx.setLineDash([6, 5]); ctx.beginPath(); ctx.arc(qx, qy, now.limit * scale, 0, 2 * Math.PI); ctx.stroke(); ctx.setLineDash([]); }
    // every net point whose distance was computed down to this level, larger for a coarser level
    ctx.strokeStyle = rgba(blue, dim === 2 ? .62 : .3); ctx.lineWidth = 1.4;
    for (let s = 0; s <= k; s++) { const r = radius(nets.top - s); ctx.beginPath(); for (const p of found.steps[s].examined) { const [x, y] = at(p); ctx.moveTo(x + r, y); ctx.arc(x, y, r, 0, 2 * Math.PI); } ctx.stroke(); }
    // the candidates kept at this level
    ctx.fillStyle = rgba(blue, dim === 2 ? .8 : .45);
    for (const p of now.kept) { const [x, y] = at(p); ctx.beginPath(); ctx.arc(x, y, radius(nets.level[p]), 0, 2 * Math.PI); ctx.fill(); }
    // the nearest point found so far, and the query
    const [bx, by] = at(now.bestIndex);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(qx, qy); ctx.lineTo(bx, by); ctx.stroke();
    ctx.lineWidth = 3; ctx.beginPath(); ctx.arc(bx, by, 9, 0, 2 * Math.PI); ctx.stroke();
    mark();
    const size = netSize(nets, now.level), above = k ? netSize(nets, now.level + 1) : 0;
    $('#search-level-value', el).textContent = `${k} of ${last} · radius ${fraction(now.level)}`;
    $('#search-net', el).textContent = k ? `${fmt(size)} points · × ${(size / above).toFixed(1)}` : '1 point';
    $('#search-kept', el).textContent = fmt(now.kept.length);
    $('#search-so-far', el).textContent = fmt(now.computed);
    $('#search-cost', el).textContent = fmt(found.computed);
    report(set);
  }

  function choose(kind) {
    slider.dispatchEvent(new Event('playstop'));
    current = setOf(kind);
    if (current.nets) fresh(current); else queue(current, true);
    draw();
  }
  function move(x, y) {
    const clamp = v => Math.max(-MARGIN, Math.min(1 + MARGIN, v));
    current.q[0] = clamp(x); current.q[1] = clamp(y); draw();
  }
  buttons.forEach(b => b.addEventListener('click', () => choose(b.dataset.searchSet)));
  slider.addEventListener('input', () => { current.step = Math.round(Number(slider.value)); draw(); });
  $('#search-centre', el).addEventListener('click', () => move(.5, .5));
  const place = e => { const b = canvas.getBoundingClientRect(); move((e.clientX - b.left) / b.width * (1 + 2 * MARGIN) - MARGIN, (1 - (e.clientY - b.top) / b.height) * (1 + 2 * MARGIN) - MARGIN); };
  canvas.addEventListener('pointermove', place); canvas.addEventListener('pointerdown', place);
  canvas.addEventListener('keydown', e => {
    const d = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1]}[e.key]; if (!d) return;
    const size = e.shiftKey ? 1 / 512 : 1 / 64; e.preventDefault(); move(current.q[0] + d[0] * size, current.q[1] + d[1] * size);
  });

  // The first set is built at once, so that the figure opens with a finished search. The others follow in the background.
  current = setOf('gasket'); current.queued = true;
  const first = prepare(current); while (!current.nets) first.next();
  jobs.push({set: current, work: first});
  for (const kind of Object.keys(SHOWN)) queue(setOf(kind), false);
}
