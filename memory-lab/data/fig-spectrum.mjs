// Exhibit 4 of "Fractals with data": the multifractal spectrum of a cascade, exact and measured.
import {$, $$, fmt, PAPER, BLUE, OCHRE, RED} from '../book.mjs';
import {plot, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {exactPoint, multiplierPoint, criticalOrders, generalisedDimension, alphaOfFraction, entropy, cascade, levelsOf, measuredPoint, measuredDimension, shares, exponents} from './engine-spectrum.mjs';

const STEPS = 12, ORDERS = Array.from({length: 21}, (_, i) => (i - 10) / 2);   // q = −5, −4.5, …, 5
// a number with a true minus sign; a value that rounds to zero is shown without a sign
const signed = (x, digits) => (Math.abs(x) < .5 * 10 ** -digits ? 0 : x).toFixed(digits).replace('-', '−');

export function build(el) {
  const massCanvas = $('#spectrum-mass', el), shareCanvas = $('#spectrum-share', el);
  const state = {kind: 'fixed', p: .7, n: 8, q: 2, scale: 'linear', seed: 1};
  // all: the masses of every step 0 … 12 of the current cascade. dots: the spectrum measured from the steps 0 … n.
  let all = null, allKey = '', dots = null, dotsKey = '';

  // The colour of an exponent: ochre below 1 (denser than an even spread), blue above 1 (thinner), grey at 1 itself.
  const colourOf = alpha => Math.abs(alpha - 1) < 1e-9 ? MUTED : alpha < 1 ? OCHRE : BLUE;
  const curveOf = q => state.kind === 'multiplier' ? multiplierPoint(q, state.p) : exactPoint(q, state.p);

  // Bars for one value per interval. Where an interval is narrower than a pixel, each pixel column shows the
  // interval with the largest mass in it and, on the logarithmic scale, also the one with the smallest.
  function bars(canvas, masses, alphas, heightOf, baseline) {
    const ctx = canvas.getContext('2d'), W = canvas.width, N = masses.length, columns = Math.min(N, W), each = N / columns, width = W / columns, gap = width >= 8 ? 2 : 0;
    for (let c = 0; c < columns; c++) {
      let high = c * each, low = high;
      for (let i = c * each; i < (c + 1) * each; i++) { if (masses[i] > masses[high]) high = i; if (masses[i] < masses[low]) low = i; }
      // the smaller one is drawn first and only where it hangs below the line, so the larger one stays visible
      for (const i of high === low ? [high] : [low, high]) {
        const y = heightOf(i); if (i === low && i !== high && y <= baseline) continue;
        ctx.fillStyle = colourOf(alphas[i]); ctx.fillRect(c * width + gap / 2, Math.min(y, baseline), width - gap, Math.abs(baseline - y));
      }
    }
  }
  const dashed = (ctx, y, W) => { ctx.strokeStyle = MUTED; ctx.lineWidth = 2.5; ctx.setLineDash([12, 9]); ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(W, y); ctx.stroke(); ctx.setLineDash([]); };

  function drawMass(masses, alphas) {
    const ctx = massCanvas.getContext('2d'), W = massCanvas.width, H = massCanvas.height, pad = 18, N = masses.length;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    let most = 0, least = Infinity; for (const m of masses) { most = Math.max(most, m); least = Math.min(least, m); }
    if (state.scale === 'linear') {
      // height = density = mass × number of intervals; the tallest bar reaches the top
      const y = density => H - pad - density / (most * N) * (H - 2 * pad);
      bars(massCanvas, masses, alphas, i => y(masses[i] * N), H - pad); dashed(ctx, y(1), W);
    } else {
      // height = log₂ of the density, measured from the line of density 1: up for dense, down for thin
      const top = Math.max(0, Math.log2(most * N)), bottom = Math.min(0, Math.log2(least * N)), span = top - bottom;
      const y = level => span < 1e-9 ? H / 2 : pad + (top - level) / span * (H - 2 * pad);
      bars(massCanvas, masses, alphas, i => y(Math.log2(masses[i] * N)), y(0)); dashed(ctx, y(0), W);
    }
  }

  function drawShares(masses, alphas, part) {
    const ctx = shareCanvas.getContext('2d'), W = shareCanvas.width, H = shareCanvas.height, pad = 14;
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    let most = 0; for (const s of part) most = Math.max(most, s);
    // for the choice of the bar in a pixel column the share itself decides, not the mass
    bars(shareCanvas, part, alphas, i => H - pad - part[i] / most * (H - 2 * pad), H - pad);
  }

  // The curve in two pieces that meet at the exponent 1: thin places in blue, dense places in ochre.
  // With p = 0.5 the spectrum is one point, and there is no curve.
  function curve() {
    if (state.p - .5 < 1e-9) return [];
    const pts = [], thin = [], dense = [];
    // both lists run from the thin end (large α) to the dense end (small α)
    if (state.kind === 'multiplier') for (let k = -120; k <= 120; k++) { const point = multiplierPoint(60 * Math.sinh(k / 30) / Math.sinh(4), state.p); if (point.f > -.6) pts.push([point.alpha, point.f]); }
    else for (let k = 0; k <= 120; k++) pts.push([alphaOfFraction(k / 120, state.p), entropy(k / 120)]);
    for (let k = 0; k < pts.length; k++) {
      const [a, f] = pts[k], before = pts[k - 1];
      if (before && before[0] > 1 && a <= 1) { const t = (before[0] - 1) / (before[0] - a), join = [1, before[1] + t * (f - before[1])]; thin.push(join); dense.push(join); }
      (a > 1 ? thin : dense).push(pts[k]);
    }
    return [{points: thin, colour: BLUE, width: 2.2}, {points: dense, colour: OCHRE, width: 2.2}];
  }

  function draw() {
    const {kind, p, n, q, seed} = state, key = [kind, p, kind === 'fixed' ? 0 : seed].join();
    if (key !== allKey) { all = levelsOf(cascade(kind, p, STEPS, seed)); allKey = key; dotsKey = ''; }
    const levels = all.slice(0, n + 1), masses = all[n], alphas = exponents(masses), part = shares(masses, q);
    if (dotsKey !== key + n) { dots = ORDERS.map(order => measuredPoint(levels, order)); dotsKey = key + n; }
    drawMass(masses, alphas); drawShares(masses, alphas, part);

    // the fewest intervals that together hold half of the sum Z(q)
    const sorted = Float64Array.from(part).sort().reverse(); let half = 0, sum = 0; while (sum < .5 - 1e-12 && half < sorted.length) sum += sorted[half++];
    const measured = measuredPoint(levels, q), exact = curveOf(q), random = kind === 'multiplier', word = random ? 'curve' : 'exact';
    const high = Math.max(2, -1.05 * Math.log2(1 - p)), ticks = []; for (let a = 0; a <= high; a++) ticks.push({at: a, label: String(a)});
    // a point of the curve that lies below the frame is not drawn; its tangent still is
    const frame = [-.3, 1.15], inFrame = point => point.y >= frame[0] && point.y <= frame[1] && point.x >= 0 && point.x <= high;
    plot($('#spectrum-plot', el), [
      ...dots.map(d => ({x: d.alpha, y: d.f, colour: `rgb(${INK.join(',')})`})),
      {x: exact.alpha, y: exact.f, colour: RED, used: false}, {x: measured.alpha, y: measured.f, colour: RED}
    ].filter(inFrame), {
      curves: [{points: [[0, 0], [high, 0]], colour: LINE, width: 1}, ...curve()], guide: {slope: q, intercept: -exact.tau},
      xrange: [0, high], yrange: frame, xticks: ticks, yticks: [{at: 0, label: '0'}, {at: .5, label: '0.5'}, {at: 1, label: '1'}], xlabel: 'exponent α'
    });

    const pair = (a, b) => `${signed(a, 3)} · ${word} ${signed(b, 3)}`, exactD = order => random ? (order === 1 ? multiplierPoint(1, p).alpha : multiplierPoint(order, p).tau / (order - 1)) : generalisedDimension(order, p);
    $('#spectrum-alpha', el).textContent = pair(measured.alpha, exact.alpha); $('#spectrum-f', el).textContent = pair(measured.f, exact.f);
    for (const order of [0, 1, 2]) $(`#spectrum-d${order}`, el).textContent = pair(measuredDimension(levels, order), exactD(order));
    $('#spectrum-half', el).textContent = `half of it comes from ${fmt(half)} of ${fmt(masses.length)}`;
    $('#spectrum-mass-title', el).textContent = `Density of the mass after ${n} step${n === 1 ? '' : 's'}`;
    $('#spectrum-p-value', el).textContent = random ? `W between ${(1 - p).toFixed(2)} and ${p.toFixed(2)}` : `p = ${p.toFixed(2)}`;
    $('#spectrum-n-value', el).textContent = `${fmt(masses.length)} interval${n ? 's' : ''}`; $('#spectrum-q-value', el).textContent = `q = ${signed(q, 2).replace(/\.?0+$/, '')}`;
    const critical = random ? criticalOrders(p) : null, bound = x => Number.isFinite(x) ? signed(x, 1) : 'any value';
    $('#spectrum-note', el).textContent = p === .5 ? 'With p = 0.5 each half gets half of the mass. The mass is spread evenly. Every point has the exponent 1, and the spectrum is the one point (1, 1).'
      : kind === 'fixed' ? 'Each sum Z(q) is an exact power here. So every fit is exact, and the measured points lie on the curve.'
      : kind === 'order' ? 'The masses are the same as with a fixed order. Only their places differ. So the sums and the measured points do not change.'
      : `One sample of a random cascade. The curve comes from the mean of the sums over all samples. It is above 0 only for q between ${bound(critical.minus)} and ${bound(critical.plus)}. ${exact.f < frame[0] ? 'For this q its point lies below the picture.' : 'One sample cannot follow it further.'}`;
    $('#spectrum-new', el).hidden = kind === 'fixed';
    pressed($$('[data-cascade]', el), b => b.dataset.cascade === kind); pressed($$('[data-bars]', el), b => b.dataset.bars === state.scale);
  }

  $$('[data-cascade]', el).forEach(b => b.addEventListener('click', () => { state.kind = b.dataset.cascade; draw(); }));
  $$('[data-bars]', el).forEach(b => b.addEventListener('click', () => { state.scale = b.dataset.bars; draw(); }));
  $('#spectrum-new', el).addEventListener('click', () => { state.seed++; draw(); });
  // the play button sets the slider many times in a second: draw only when the value has changed
  const slide = (id, name, read) => $(id, el).addEventListener('input', e => { const value = read(Number(e.target.value)); if (value !== state[name]) { state[name] = value; draw(); } });
  slide('#spectrum-p', 'p', v => Math.round(v * 100) / 100); slide('#spectrum-n', 'n', Math.round); slide('#spectrum-q', 'q', v => v);
  draw();
}
