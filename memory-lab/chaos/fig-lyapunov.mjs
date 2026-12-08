// Figure of the exhibit "lyapunov": two orbits that start close, their distance on a log scale,
// and the exponent λ against r under a strip of the bifurcation diagram.
import {$, $$, PAPER, BLUE, OCHRE, reducedMotion} from '../book.mjs';
import {pressed, visible, INK, MUTED, LINE} from '../exhibit.mjs';
import {SUPERSTABLE_2, settle, lyapunov, pair, firstAbove, predictedStep, stepsPerDigit, findCycle, cycleExponent, exactExponent, curveMaker} from './engine-lyapunov.mjs';

const W = 640, H = 944, X0 = 66, X1 = 626, STEPS = 100, LEVEL = .1;
const ORBIT = [44, 144], DIST = [196, 424], STRIP = [512, 618], CURVE = [672, 902];
const R0 = 2.8, R1 = 4, LMIN = -1.5, LMAX = 1, LOGMIN = -16;
const COLUMNS = 2 * (X1 - X0), ROWS = STRIP[1] - STRIP[0];
const STEP_N = 10000, SKIP = 1000;
const tint = (c, a) => `rgba(${c.join(',')},${a})`, minus = s => String(s).replace(/-/g, '−');
const SUP = {'-': '⁻', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
const power = k => `10${String(k).replace(/./g, c => SUP[c])}`;
const signed = (v, digits = 4) => v === -Infinity ? '−∞' : minus(v.toFixed(digits));
// The presets: a name for the button and the exact value of r.
const PRESETS = {'3.2': 3.2, '1+√5': SUPERSTABLE_2, '3.5': 3.5, '3.7': 3.7, '3.83': 3.83, '4': 4};

export function build(el) {
  const canvas = $('#lyapunov-canvas', el), ctx = canvas.getContext('2d');
  const state = {r: 3.7, k: 10};
  const curve = curveMaker(R0, R1, COLUMNS, {rows: ROWS});
  const layer = Object.assign(document.createElement('canvas'), {width: W, height: H}), lctx = layer.getContext('2d');
  let job = 0, current = null;

  const sx = n => X0 + n / STEPS * (X1 - X0);
  const rx = r => X0 + (r - R0) / (R1 - R0) * (X1 - X0);
  const xr = px => R0 + (px - X0) / (X1 - X0) * (R1 - R0);
  const ly = v => CURVE[1] - (Math.max(LMIN, Math.min(LMAX, v)) - LMIN) / (LMAX - LMIN) * (CURVE[1] - CURVE[0]);
  const dy = v => { const e = v > 0 ? Math.log10(v) : LOGMIN; return DIST[1] - (Math.max(LOGMIN, Math.min(0, e)) - LOGMIN) / -LOGMIN * (DIST[1] - DIST[0]); };

  function label(c, text, x, y, align = 'left', colour = MUTED) { c.fillStyle = colour; c.textAlign = align; c.fillText(text, x, y); }
  function frame(c, [top, bottom]) { c.strokeStyle = LINE; c.lineWidth = 1.2; c.beginPath(); c.moveTo(X0, top); c.lineTo(X0, bottom); c.lineTo(X1, bottom); c.stroke(); }

  // The part that depends only on the computed curve: the bifurcation strip and λ(r). It is kept in a second canvas.
  function paintLayer() {
    lctx.fillStyle = PAPER; lctx.fillRect(0, 0, W, H);
    lctx.font = '20px Geist, sans-serif';
    label(lctx, 'Long-run values of x, against r', X0, STRIP[0] - 14);
    const image = lctx.createImageData(X1 - X0, ROWS), data = image.data, done = curve.done;
    for (let px = 0; px < X1 - X0; px++) for (let row = 0; row < ROWS; row++) {
      // two columns of the computation make one pixel
      const hits = curve.strip[row * COLUMNS + 2 * px] + curve.strip[row * COLUMNS + 2 * px + 1], i = 4 * (row * (X1 - X0) + px);
      if (2 * px + 1 >= done || !hits) continue;
      const a = Math.min(1, .25 + hits / 40);
      data[i] = INK[0]; data[i + 1] = INK[1]; data[i + 2] = INK[2]; data[i + 3] = Math.round(255 * a);
    }
    const strip = document.createElement('canvas'); strip.width = X1 - X0; strip.height = ROWS; strip.getContext('2d').putImageData(image, 0, 0);
    lctx.drawImage(strip, X0, STRIP[0]);
    frame(lctx, STRIP);
    lctx.font = '18px Geist, sans-serif';
    for (const v of [0, 1]) { const y = STRIP[1] - v * ROWS; label(lctx, String(v), X0 - 8, y + 6, 'right'); }
    // λ against r
    frame(lctx, CURVE);
    lctx.font = '20px Geist, sans-serif';
    label(lctx, 'λ, measured, against r', X0, CURVE[0] - 14);
    lctx.font = '18px Geist, sans-serif';
    for (const v of [-1.5, -1, -.5, 0, .5, 1]) { const y = ly(v); lctx.strokeStyle = LINE; lctx.beginPath(); lctx.moveTo(X0 - 5, y); lctx.lineTo(X0, y); lctx.stroke(); label(lctx, minus(v), X0 - 8, y + 6, 'right'); }
    lctx.strokeStyle = MUTED; lctx.lineWidth = 1; lctx.setLineDash([5, 4]); lctx.beginPath(); lctx.moveTo(X0, ly(0)); lctx.lineTo(X1, ly(0)); lctx.stroke(); lctx.setLineDash([]);
    lctx.strokeStyle = LINE; lctx.beginPath(); lctx.moveTo(X0, ly(Math.LN2)); lctx.lineTo(X1, ly(Math.LN2)); lctx.stroke();
    label(lctx, 'ln 2', X0 + 6, ly(Math.LN2) + 20);
    for (const r of [2.8, 3, 3.2, 3.4, 3.6, 3.8, 4]) { const x = rx(r); lctx.strokeStyle = LINE; lctx.beginPath(); lctx.moveTo(x, CURVE[1]); lctx.lineTo(x, CURVE[1] + 5); lctx.stroke(); label(lctx, r.toFixed(1), x, CURVE[1] + 24, 'center'); }
    lctx.save(); lctx.beginPath(); lctx.rect(X0, CURVE[0] - 2, X1 - X0, CURVE[1] - CURVE[0] + 2); lctx.clip();
    lctx.strokeStyle = BLUE; lctx.lineWidth = 1.3; lctx.lineJoin = 'round'; lctx.beginPath();
    for (let i = 0; i < done; i++) { const x = X0 + (i + .5) / 2, y = ly(curve.lambda[i]); if (i) lctx.lineTo(x, y); else lctx.moveTo(x, y); }
    lctx.stroke(); lctx.restore();
  }

  function paint() {
    const {a, b, d, lambda} = current, r = state.r, gap = 10 ** -state.k;
    ctx.drawImage(layer, 0, 0);
    ctx.font = '20px Geist, sans-serif';
    // the two orbits
    label(ctx, 'Two orbits, xₙ against the step n', X0, ORBIT[0] - 14);
    ctx.font = '18px Geist, sans-serif';
    frame(ctx, ORBIT);
    for (const v of [0, 1]) label(ctx, String(v), X0 - 8, ORBIT[1] - v * (ORBIT[1] - ORBIT[0]) + 6, 'right');
    const oy = v => ORBIT[1] - v * (ORBIT[1] - ORBIT[0]);
    for (const [orbit, colour, width] of [[a, BLUE, 1.6], [b, OCHRE, 1.3]]) {
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round'; ctx.beginPath();
      for (let n = 0; n <= STEPS; n++) { if (n) ctx.lineTo(sx(n), oy(orbit[n])); else ctx.moveTo(sx(n), oy(orbit[n])); }
      ctx.stroke();
    }
    // the distance on a log scale, and the line of slope λ through the starting gap
    ctx.font = '20px Geist, sans-serif';
    label(ctx, 'Distance between them, against n', X0, DIST[0] - 14);
    frame(ctx, DIST);
    ctx.font = '18px Geist, sans-serif';
    for (let e = 0; e >= LOGMIN; e -= 4) { const y = dy(10 ** e); ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.moveTo(X0 - 5, y); ctx.lineTo(X0, y); ctx.stroke(); label(ctx, e ? power(e) : '1', X0 - 8, y + 6, 'right'); }
    for (let n = 0; n <= STEPS; n += 20) { ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(sx(n), DIST[1]); ctx.lineTo(sx(n), DIST[1] + 5); ctx.stroke(); label(ctx, String(n), sx(n), DIST[1] + 24, 'center'); }
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([2, 3]); ctx.beginPath(); ctx.moveTo(X0, dy(LEVEL)); ctx.lineTo(X1, dy(LEVEL)); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, '0.1', X0 + 6, dy(LEVEL) + 19);
    ctx.save(); ctx.beginPath(); ctx.rect(X0, DIST[0] - 4, X1 - X0, DIST[1] - DIST[0] + 8); ctx.clip();
    if (Number.isFinite(lambda)) {
      const slope = lambda / Math.LN10, e0 = Math.log10(gap);
      ctx.strokeStyle = MUTED; ctx.lineWidth = 1.3; ctx.setLineDash([6, 4]); ctx.beginPath();
      ctx.moveTo(sx(0), dy(10 ** e0)); ctx.lineTo(sx(STEPS), dy(10 ** (e0 + slope * STEPS))); ctx.stroke(); ctx.setLineDash([]);
    }
    ctx.strokeStyle = tint([49, 94, 180], .45); ctx.lineWidth = 1; ctx.beginPath();
    for (let n = 0; n <= STEPS; n++) { if (n) ctx.lineTo(sx(n), dy(d[n])); else ctx.moveTo(sx(n), dy(d[n])); }
    ctx.stroke();
    for (let n = 0; n <= STEPS; n++) { ctx.fillStyle = d[n] > 0 ? BLUE : PAPER; ctx.strokeStyle = BLUE; ctx.lineWidth = 1; ctx.beginPath(); ctx.arc(sx(n), dy(d[n]), 2.4, 0, 2 * Math.PI); ctx.fill(); ctx.stroke(); }
    ctx.restore();
    // the chosen r in the lower part
    const x = rx(r);
    ctx.strokeStyle = OCHRE; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(x, STRIP[0]); ctx.lineTo(x, CURVE[1]); ctx.stroke();
    const y = ly(lambda);
    ctx.fillStyle = OCHRE; ctx.beginPath(); ctx.arc(x, y, 4.5, 0, 2 * Math.PI); ctx.fill(); ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke();
  }

  function report() {
    const {d, lambda, cycle, exact} = current, r = state.r, gap = 10 ** -state.k;
    const name = Object.keys(PRESETS).find(key => Math.abs(PRESETS[key] - r) < 1e-12);
    $('#lyapunov-r-value', el).textContent = name === '1+√5' ? `r = 1 + √5 ≈ ${r.toFixed(4)}` : `r = ${r.toFixed(3)}`;
    $('#lyapunov-gap-value', el).textContent = power(-state.k);
    $('#lyapunov-measured', el).textContent = signed(lambda);
    $('#lyapunov-exact-label', el).textContent = exact ? 'λ from a formula' : cycle ? 'λ on the cycle, (1/p)·ln|multiplier|' : 'λ from a formula';
    $('#lyapunov-exact', el).textContent = exact ? `${exact.formula} = ${signed(exact.value)}` : cycle ? signed(cycleExponent(r, cycle.points)) : 'not given here';
    $('#lyapunov-orbit', el).textContent = cycle ? (cycle.period === 1 ? 'goes to a fixed point' : `goes to a cycle of period ${cycle.period}`) : 'no period up to 256';
    $('#lyapunov-digits', el).textContent = lambda > 0 ? stepsPerDigit(lambda).toFixed(2) : 'none: λ ≤ 0';
    const seen = firstAbove(d, LEVEL), line = predictedStep(lambda, gap, LEVEL);
    $('#lyapunov-cross', el).textContent = seen < 0 ? `not within ${STEPS}` : `${seen}; the line: ${Number.isFinite(line) ? line.toFixed(1) : 'never'}`;
    $('#lyapunov-gap', el).setAttribute('aria-valuetext', `10 to the power −${state.k}`);
    pressed($$('[data-r]', el), button => Math.abs(PRESETS[button.dataset.r] - r) < 1e-12);
  }

  function update() {
    const r = state.r, x0 = settle(r, {skip: SKIP});
    const {a, b, d} = pair(r, x0, 10 ** -state.k, STEPS);
    const lambda = lyapunov(r, {skip: SKIP, n: STEP_N}), cycle = findCycle(r), exact = exactExponent(r);
    current = {a, b, d, lambda, cycle, exact};
    paint(); report();
  }

  // The curve λ(r) is computed in slices, one for each animation frame. With reduced motion it is shown once, at the end.
  function compute() {
    const id = ++job; el.dataset.state = 'computing';
    paintLayer(); update();
    const slice = () => {
      if (id !== job) return;
      const finished = curve.advance(8) >= 1;
      if (finished || (visible.has(el) && !reducedMotion)) { paintLayer(); paint(); }
      if (finished) el.dataset.state = 'done'; else requestAnimationFrame(slice);
    };
    requestAnimationFrame(slice);
  }

  const setR = r => { state.r = Math.max(R0, Math.min(R1, r)); $('#lyapunov-r', el).value = state.r; update(); };
  $('#lyapunov-r', el).addEventListener('input', e => setR(Number(e.target.value)));
  $('#lyapunov-gap', el).addEventListener('input', e => { const k = Math.round(Number(e.target.value)); if (k === state.k) return; state.k = k; update(); });
  $$('[data-r]', el).forEach(button => button.addEventListener('click', () => { $('#lyapunov-r', el).dispatchEvent(new Event('playstop')); setR(PRESETS[button.dataset.r]); }));
  // Dragging across the lower part of the canvas chooses r there.
  let dragging = false;
  const pick = e => { const box = canvas.getBoundingClientRect(), x = (e.clientX - box.left) / box.width * W, y = (e.clientY - box.top) / box.height * H; return {r: xr(x), lower: y >= STRIP[0] - 20 && x >= X0 - 10 && x <= X1 + 10}; };
  canvas.addEventListener('pointerdown', e => { const p = pick(e); if (!p.lower) return; dragging = true; canvas.setPointerCapture(e.pointerId); $('#lyapunov-r', el).dispatchEvent(new Event('playstop')); setR(Math.round(p.r * 1000) / 1000); });
  canvas.addEventListener('pointermove', e => { if (dragging) setR(Math.round(pick(e).r * 1000) / 1000); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { dragging = false; });
  compute();
}
