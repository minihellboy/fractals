// Figure of the exhibit "finite": a computed orbit in b bits, its tail and its cycle, and their lengths for every b.
import {$, $$, fmt, BLUE, OCHRE, PAPER} from '../book.mjs';
import {plot, pressed, INK, MUTED, LINE} from '../exhibit.mjs';
import {B_MIN, B_MAX, step, states, startState, rotationIncrement, tailAndPeriod, lengthsByBits, cycleEntry, orbit, trailingZeros, randomMapEstimate} from './engine-finite.mjs';

const ALPHAS = {golden: (Math.sqrt(5) - 1) / 2, root2: Math.SQRT2 - 1, third: 1 / 3, eighths: 3 / 8};
const sup = n => String(n).replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const tint = (c, a) => `rgba(${c.join(',')},${a})`;
const GREY = '#a3a8ab';
// What each map does in b bits.
const WHAT = {
  rotation: 'Rotation of the circle: <i>k</i> ↦ <i>k</i> + <i>A</i> mod 2<sup><i>b</i></sup>, with <i>A</i> = round(α · 2<sup><i>b</i></sup>). See <a href="#rotation">Order without chaos</a>.',
  doubling: 'Doubling map: <i>k</i> ↦ 2<i>k</i> mod 2<sup><i>b</i></sup>, that is θ ↦ 2θ mod 1 in <i>b</i> bits.',
  logistic: 'Logistic map at <i>r</i> = 4: <i>x</i> ↦ 4<i>x</i>(1 − <i>x</i>), rounded to the nearest multiple of 2<sup>−<i>b</i></sup> after each step.',
  random: 'Random map: each of the 2<sup><i>b</i></sup> numbers goes to a number chosen by a fixed scrambling of its bits.'
};
// The name of a fixed point k / 2^b.
const pointName = (map, k, bits) => k === 0 ? '0' : map === 'logistic' && k === 3 * 2 ** (bits - 2) ? '¾' : `${fmt(k)}/2${sup(bits)}`;
const W = 640, X0 = 46, X1 = 622, TOP = 42, BOTTOM = 262, RHO_TOP = 336, RHO_BOTTOM = 640, CAP = 1500;

export function build(el) {
  const canvas = $('#finite-canvas', el), ctx = canvas.getContext('2d'), H = canvas.height;
  const state = {map: 'logistic', bits: 19, x0: .3, alpha: ALPHAS.golden};
  let byBits = null, key = '';

  function current() {
    const {map, bits, x0, alpha} = state, f = step(map, bits, alpha), k0 = startState(map, x0, bits);
    return {f, k0, N: 2 ** bits, ...tailAndPeriod(map, bits, x0, alpha)};
  }

  // Top: the values of the orbit against the step n.
  function drawSeries({f, k0, N, tail, period}) {
    const shown = Math.max(40, Math.min(CAP, tail + 2 * period)), ks = orbit(f, k0, shown);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(X0, TOP); ctx.lineTo(X0, BOTTOM); ctx.lineTo(X1, BOTTOM); ctx.stroke();
    const px = n => X0 + 6 + n / (shown - 1) * (X1 - X0 - 12), py = k => BOTTOM - 6 - k / N * (BOTTOM - TOP - 12);
    // the start of the cycle and the first repeat
    ctx.setLineDash([5, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1;
    for (const n of [tail, tail + period]) if (n > 0 && n < shown) { ctx.beginPath(); ctx.moveTo(px(n), TOP); ctx.lineTo(px(n), BOTTOM); ctx.stroke(); }
    ctx.setLineDash([]);
    const size = shown > 600 ? 2.4 : shown > 150 ? 3.2 : 5;
    for (let n = 0; n < shown; n++) {
      ctx.fillStyle = n < tail ? BLUE : n < tail + period ? OCHRE : GREY;
      if (size >= 5) { ctx.beginPath(); ctx.arc(px(n), py(ks[n]), size / 2, 0, 2 * Math.PI); ctx.fill(); } else ctx.fillRect(px(n) - size / 2, py(ks[n]) - size / 2, size, size);
    }
    ctx.font = '20px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.textAlign = 'left';
    const total = tail + period;
    ctx.fillText(total > shown ? `The first ${fmt(shown)} of the ${fmt(total)} steps before the first repeat` : `Steps 0 to ${fmt(shown - 1)}; the first repeat is at step ${fmt(total)}`, X0, 22);
    ctx.textAlign = 'right'; ctx.fillText('step n →', X1, BOTTOM + 26);
    ctx.textAlign = 'right'; ctx.fillText('1', X0 - 8, TOP + 12); ctx.fillText('0', X0 - 8, BOTTOM - 2);
  }

  // Bottom: the letter ρ to scale. The tail runs from the left into the circle of the cycle.
  function drawRho({f, k0, tail, period}) {
    ctx.font = '20px Geist, sans-serif'; ctx.fillStyle = MUTED; ctx.textAlign = 'left';
    ctx.fillText('The orbit as the letter ρ, to scale', X0, RHO_TOP - 16);
    const width = X1 - X0 - 20, height = RHO_BOTTOM - RHO_TOP - 90;
    const s = Math.min(40, width / (tail + period / Math.PI), height / (period / Math.PI)), R = Math.max(7, s * period / (2 * Math.PI));
    const total = s * tail + 2 * R, left = (X0 + X1) / 2 - total / 2, cy = (RHO_TOP + RHO_BOTTOM - 60) / 2, entryX = left + s * tail, cx = entryX + R;
    // the cycle
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 2.5; ctx.beginPath(); ctx.arc(cx, cy, R, 0, 2 * Math.PI); ctx.stroke();
    // the tail
    if (tail) { ctx.strokeStyle = BLUE; ctx.beginPath(); ctx.moveTo(left, cy); ctx.lineTo(entryX, cy); ctx.stroke(); }
    // one dot for each value when they are far enough apart
    if (s >= 5 && tail + period <= 400) {
      for (let n = 0; n < tail; n++) { ctx.fillStyle = BLUE; ctx.beginPath(); ctx.arc(left + s * n, cy, 3, 0, 2 * Math.PI); ctx.fill(); }
      if (period > 1) for (let j = 0; j < period; j++) { const a = Math.PI + 2 * Math.PI * j / period; ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(cx + R * Math.cos(a), cy + R * Math.sin(a), 3, 0, 2 * Math.PI); ctx.fill(); }
    }
    // direction: the tail runs to the right, the cycle turns clockwise
    const arrow = (x, y, angle, colour) => { ctx.save(); ctx.translate(x, y); ctx.rotate(angle); ctx.fillStyle = colour; ctx.beginPath(); ctx.moveTo(7, 0); ctx.lineTo(-5, -5); ctx.lineTo(-5, 5); ctx.closePath(); ctx.fill(); ctx.restore(); };
    if (s * tail > 30) arrow(left + s * tail / 2, cy, 0, BLUE);
    if (R > 20) arrow(cx, cy - R, 0, OCHRE);
    // the start (ring) and the first value that comes back (dot)
    ctx.lineWidth = 2; ctx.strokeStyle = tint(INK, .9); ctx.fillStyle = PAPER; ctx.beginPath(); ctx.arc(left, cy, 6, 0, 2 * Math.PI); ctx.fill(); ctx.stroke();
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(entryX, cy, tail ? 5 : 4, 0, 2 * Math.PI); ctx.fill();
    // the labels
    ctx.fillStyle = MUTED; ctx.textAlign = 'center'; ctx.font = '20px Geist, sans-serif';
    const entry = cycleEntry(f, k0, tail), base = cy + R + 34;
    ctx.fillText(tail ? `tail: ${fmt(tail)} ${tail === 1 ? 'step' : 'steps'}` : 'no tail: the orbit returns to its start', tail ? Math.max(X0 + 80, Math.min(X1 - 240, left + s * tail / 2)) : cx, tail ? Math.max(cy + 34, base) : base);
    ctx.fillText(period === 1 ? `cycle: the fixed point ${pointName(state.map, entry, state.bits)}` : `cycle: ${fmt(period)} values`, Math.min(X1 - 110, Math.max(X0 + 110, cx)), tail ? Math.max(cy + 34, base) + 24 : base + 24);
  }

  function paint(now) {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    drawSeries(now); drawRho(now);
  }

  function report(now) {
    const {map, bits, x0, alpha} = state, {N, tail, period, f, k0} = now;
    // the lengths for every b are computed again only when the map, the start or α changes
    const k = `${map} ${x0} ${alpha}`;
    if (k !== key) { key = k; byBits = lengthsByBits(map, x0, alpha); }
    const points = [];
    for (const r of byBits) {
      const chosen = r.bits === bits;
      if (r.tail > 0) points.push({x: r.bits, y: Math.log2(r.tail), used: false, colour: chosen ? OCHRE : 'var(--blue)', small: false});
      points.push({x: r.bits, y: Math.log2(r.period), colour: chosen ? OCHRE : 'var(--blue)', small: false});
    }
    const bs = Array.from({length: B_MAX - B_MIN + 1}, (_, i) => B_MIN + i);
    const guide = map === 'rotation' ? bs.map(b => [b, b]) : map === 'doubling' ? bs.map(b => [b, Math.log2(b)]) : bs.map(b => [b, Math.log2(randomMapEstimate(states(map, b)))]);
    plot($('#finite-plot', el), points, {
      curves: [{points: guide, colour: MUTED, dash: true, width: 1}], xrange: [B_MIN - .7, B_MAX + .7], yrange: [-1, 31],
      xlabel: 'bits b', ylabel: 'length', xticks: [8, 12, 16, 20, 24, 28].map(at => ({at, label: String(at)})),
      yticks: [0, 10, 20, 30].map(at => ({at, label: at ? `2${sup(at)}` : '1'}))
    });
    $('#finite-bits-value', el).textContent = `b = ${bits}`;
    $('#finite-x0-value', el).textContent = `x₀ = ${x0.toFixed(3)}`;
    $('#finite-alpha-value', el).textContent = `α = ${alpha.toFixed(6)}`;
    $('#finite-what', el).innerHTML = WHAT[map];
    $('#finite-states-label', el).innerHTML = map === 'logistic' ? 'How many numbers, 2<sup><i>b</i></sup> + 1' : 'How many numbers, 2<sup><i>b</i></sup>';
    $('#finite-states', el).textContent = fmt(states(map, bits));
    $('#finite-tail', el).textContent = fmt(tail);
    $('#finite-period', el).textContent = fmt(period);
    const entry = cycleEntry(f, k0, tail);
    $('#finite-end', el).textContent = period > 1 ? 'a cycle' : `fixed point ${pointName(map, entry, bits)}`;
    const label = $('#finite-compare-label', el), value = $('#finite-compare', el);
    if (map === 'rotation') {
      const A = rotationIncrement(alpha, bits);
      label.innerHTML = `Formula 2<sup><i>b</i></sup>/gcd(<i>A</i>, 2<sup><i>b</i></sup>), <i>A</i> = ${fmt(A)}`; value.textContent = fmt(N / 2 ** Math.min(bits, trailingZeros(A)));
    } else if (map === 'doubling') {
      label.innerHTML = 'Formula: <i>b</i> − zero bits at the end of <i>k</i>'; value.textContent = k0 === 0 ? '0' : fmt(bits - trailingZeros(k0));
    } else {
      label.innerHTML = 'Random-map estimate √(π<i>N</i>/8)'; value.textContent = fmt(Math.round(randomMapEstimate(states(map, bits))));
    }
    pressed($$('[data-map]', el), b => b.dataset.map === map);
    pressed($$('[data-alpha]', el), b => ALPHAS[b.dataset.alpha] === alpha);
    const rotation = map === 'rotation';
    $('#finite-alpha', el).disabled = !rotation; $$('[data-alpha]', el).forEach(b => { b.disabled = !rotation; });
    el.dataset.state = 'done';
  }

  function update() { const now = current(); paint(now); report(now); }

  $$('[data-map]', el).forEach(b => b.addEventListener('click', () => { if (state.map === b.dataset.map) return; state.map = b.dataset.map; update(); }));
  $$('[data-alpha]', el).forEach(b => b.addEventListener('click', () => { state.alpha = ALPHAS[b.dataset.alpha]; $('#finite-alpha', el).value = state.alpha.toFixed(3); update(); }));
  $('#finite-bits', el).addEventListener('input', e => { const b = Math.round(Number(e.target.value)); if (b === state.bits) return; state.bits = b; update(); });
  $('#finite-x0', el).addEventListener('input', e => { state.x0 = Number(e.target.value); update(); });
  $('#finite-alpha', el).addEventListener('input', e => { state.alpha = Number(e.target.value); update(); });
  update();
}
