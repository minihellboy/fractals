// The powers of 2 walk around the wheel. Each doubling adds log₁₀ 2 = 0.30103… to the logarithm, so 2ⁿ sits at
// u = n·log₁₀ 2 mod 1. Left: the wheel, one dot for each n (further out for larger n), the last step as a green arc.
// Right: the first digit of 2ⁿ (exact, from BigInt) in a grid with n = 10·column + row: blue 1, purple 9, grey 2 to 8.
// Point at a cell to read its power.
import {canvasIn, animate, readout, label, K, INK, PAPER, SERIF} from '../../article.mjs';
import {LOG2, frac, powerOf2, firstDigitsOfPowersOf2} from '../engine-benford.mjs';
import {angle, at, drawSectors, tint, pct} from './benford-wheel.mjs';

const N = 1000, ROWS = 10, COLS = N / ROWS;
const DIGITS = firstDigitsOfPowersOf2(N);
// blue for the digit 1, purple for 9, and greys from dark (2) to light (8) between them
const SHADE = Array.from({length: 10}, (_, d) => d === 1 ? K[0] : d === 9 ? K[3] : tint(INK, .5 - (d - 2) * .068));
// how many powers are shown after t seconds: twelve slowly, then faster
const shownAfter = t => t < 4.8 ? 1 + Math.floor(t * 2.5) : Math.min(N, 13 + Math.floor(((t - 4.8) / 6) ** 2 * (N - 13)));

export function build(el, {} = {}) {
  const state = {t: 0, shown: 1, hover: -1, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  let grid = null;                                    // where the grid of cells is, for pointing

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth >= 760 ? .34 : 1.5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const side = w / h > 1.6, k = state.shown;
    // the wheel
    const W = side ? h : w, R = W * .38, cx = W / 2, cy = side ? h / 2 : R + 30, r0 = R * .16;
    drawSectors(ctx, cx, cy, R, r0, {lit: state.lit, size: 13});
    const rad = n => r0 + 5 + (R - r0 - 10) * Math.log1p(n) / Math.log(N);       // early steps get room
    ctx.fillStyle = tint(K[0], state.lit === 'u' ? .95 : .6); ctx.beginPath();
    const dr = state.lit === 'u' ? 2.4 : 1.8;
    for (let n = 0; n < k; n++) { const [x, y] = at(cx, cy, frac(n * LOG2), rad(n)); ctx.moveTo(x + dr, y); ctx.arc(x, y, dr, 0, 7); }
    ctx.fill();
    const focus = state.hover >= 0 ? state.hover : k - 1;
    if (focus > 0) {                                // the last step, log₁₀ 2 of a turn
      const u0 = frac((focus - 1) * LOG2), r = rad(focus);
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'step' ? 4 : 2.4; ctx.beginPath(); ctx.arc(cx, cy, r, angle(u0), angle(u0 + LOG2)); ctx.stroke(); ctx.lineWidth = 1;
    }
    const uFocus = frac(focus * LOG2), [fx, fy] = at(cx, cy, uFocus, rad(focus));
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(fx, fy, 5, 0, 7); ctx.fill();
    const toLeft = fx > cx;
    label(ctx, `2${sup(focus)}`, toLeft ? fx - 8 : fx + 8, fy < cy ? fy + 14 : fy - 8, {align: toLeft ? 'right' : 'left', colour: K[0], font: SERIF, size: 14});

    // the grid of first digits
    const g = side ? {l: W + 46, r: w - 6, t: 24, b: h - 30} : {l: 34, r: w - 6, t: cy + R + 52, b: h - 30};
    const cw = (g.r - g.l) / COLS, ch = (g.b - g.t) / ROWS;
    grid = {...g, cw, ch};
    label(ctx, 'first digit of 2ⁿ,  n = 10 · column + row', g.l, g.t - 9, {size: 12});
    for (let n = 0; n < k; n++) {
      const c = Math.floor(n / ROWS), r = n % ROWS, d = DIGITS[n];
      ctx.fillStyle = SHADE[d]; if (state.lit === 'd' && d > 1 && d < 9) ctx.globalAlpha = .45; ctx.fillRect(g.l + c * cw, g.t + r * ch, cw - (cw > 5 ? .6 : 0), ch - 1); ctx.globalAlpha = 1;
      if (cw >= 11 && ch >= 12) label(ctx, String(d), g.l + (c + .5) * cw, g.t + (r + .5) * ch + 1, {align: 'center', base: 'middle', size: Math.min(11, cw - 2), colour: d === 1 || d === 9 || d <= 4 ? PAPER : INK});
    }
    if (focus >= 0) { const c = Math.floor(focus / ROWS), r = focus % ROWS; ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.strokeRect(g.l + c * cw - 1, g.t + r * ch - 1, cw + 1, ch + 1); ctx.lineWidth = 1; }
    for (let r = 0; r < ROWS; r++) label(ctx, String(r), g.l - 6, g.t + (r + .5) * ch + 4, {align: 'right', size: 11});
    for (let c = 0; c < COLS; c += 20) label(ctx, String(c), g.l + c * cw, g.b + 15, {align: c ? 'center' : 'left', size: 11});
    label(ctx, 'column →', g.r, g.b + 15, {align: 'right', size: 11});
  });

  const outs = readout(el, [['n', '<i>n</i>'], ['x', '2<sup><i>n</i></sup> exactly'], ['one', 'First digit 1 so far']]);
  const report = () => {
    const k = state.shown, focus = state.hover >= 0 ? state.hover : k - 1, s = powerOf2(focus);
    let ones = 0; for (let n = 0; n < k; n++) if (DIGITS[n] === 1) ones++;
    outs.n.textContent = String(focus);
    outs.x.textContent = s.length > 26 ? `${s.slice(0, 24)}… (${s.length} digits)` : s;
    outs.one.textContent = `${pct(ones / k)} of ${k}`;
    fig.redraw();
  };

  const run = animate(el, dt => {
    state.t += dt; const k = shownAfter(state.t);
    if (k !== state.shown) { state.shown = k; report(); }
    return k < N;
  });
  const restart = () => { state.t = 0; state.shown = 1; state.hover = -1; report(); run.start(); };
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); el.querySelector('.fig-controls').append(again);

  // pointing or tapping a cell of the grid shows that power
  const canvas = el.querySelector('canvas');
  const pickCell = e => {
    if (!grid) return;
    const b = canvas.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top;
    const c = Math.floor((x - grid.l) / grid.cw), r = Math.floor((y - grid.t) / grid.ch), n = c * ROWS + r;
    const hover = c >= 0 && c < COLS && r >= 0 && r < ROWS && n < state.shown ? n : -1;
    if (hover !== state.hover) { state.hover = hover; report(); }
  };
  canvas.addEventListener('pointermove', pickCell);
  canvas.addEventListener('pointerdown', pickCell);
  canvas.addEventListener('pointerleave', () => { if (state.hover >= 0) { state.hover = -1; report(); } });
  report();
  el.addEventListener('onscreen', () => { if (!state.t) run.start(); });

  return {
    set(o) { if (o.n !== undefined) { run.stop(); state.t = 1e6; state.shown = N; state.hover = o.n; report(); } else restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
const sup = n => String(n).replace(/[0-9]/g, c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]);
