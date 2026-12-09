// One bit per pass at r = 4. In the coordinate θ, with x = sin²(πθ/2), one pass of x ← 4x(1 − x) is one pass of
// the tent map: drop the first binary digit of θ, and flip the others if that digit was 1. The two runs of the
// chapter (0.3 and 0.3 + 10⁻¹⁰) as 52 binary digits each. Top: the digits of the current pass, and the decimals of
// x that they still fix. Bottom: one row per pass so far. Blue: digits both runs share. Ochre: digits from the
// first one that differs. Empty: digits the start never stored. The edges move left one digit per pass.
import {canvasIn, animate, readout, label, K, LINE, FAINT, MUTED} from '../../article.mjs';
import {toBits, tentBits, knownBits, commonBits, bitsInterval, bitsToX, h, hInverse} from '../engine-lyapunov.mjs';

const BITS = 52, RATE = 4, AUTO = 36;

export function build(el, {} = {}) {
  const starts = [toBits(hInverse(.3), BITS), toBits(hInverse(.3 + 1e-10), BITS)];
  const startCommon = commonBits(starts[0], starts[1]);
  const state = {n: 0, t: 0, goal: AUTO, lit: null, history: [starts]};
  const runs = () => state.history[state.n];
  el.insertAdjacentHTML('afterbegin', `<div class="lyapunov-bits">
      <div class="lyapunov-bits-head"><span>pass <b class="lyapunov-pass">0</b></span><span><i>θ</i> in binary, 0.<i>b</i>₁<i>b</i>₂<i>b</i>₃…</span><span>← each pass drops the first digit</span></div>
      <div class="lyapunov-bitrow" data-run="a"><span class="lyapunov-name k1">a</span><span class="lyapunov-digits"></span><span class="lyapunov-x"></span></div>
      <div class="lyapunov-bitrow" data-run="b"><span class="lyapunov-name k2">b</span><span class="lyapunov-digits"></span><span class="lyapunov-x"></span></div>
    </div>
    <div class="fig-canvas lyapunov-tape"></div>
    <div class="fig-controls"></div>`);
  const rows = [...el.querySelectorAll('.lyapunov-bitrow')], passOut = el.querySelector('.lyapunov-pass');

  // the tape: one row of cells per pass
  const fig = canvasIn(el.querySelector('.lyapunov-tape'), .36, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 52, r: w - 8, t: 8, b: h - 22}, cw = (box.r - box.l) / BITS, rh = (box.b - box.t) / (BITS + 1);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (let n = 0; n <= state.n; n++) {
      const [a] = state.history[n], inherited = Math.max(0, startCommon - n), known = knownBits(a), y = Math.round(box.t + n * rh), y2 = Math.round(box.t + (n + 1) * rh);
      ctx.fillStyle = K[0]; ctx.globalAlpha = state.lit === 'theta' ? .75 : .5; ctx.fillRect(box.l, y, inherited * cw, y2 - y);
      ctx.fillStyle = K[1]; ctx.globalAlpha = state.lit === 'e' ? .85 : .55; ctx.fillRect(box.l + inherited * cw, y, Math.max(0, known - inherited) * cw, y2 - y);
      ctx.globalAlpha = 1;
    }
    // the current pass
    const yc = box.t + (state.n + .5) * rh;
    ctx.fillStyle = MUTED; ctx.beginPath(); ctx.moveTo(box.l - 4, yc); ctx.lineTo(box.l - 10, yc - 4); ctx.lineTo(box.l - 10, yc + 4); ctx.fill();
    for (const n of [0, 20, 32, 52]) label(ctx, n ? String(n) : 'pass 0', box.l - 14, box.t + (n + .5) * rh + 4, {align: 'right', size: 11});
    label(ctx, 'digit 1', box.l, h - 6, {size: 11});
    for (const j of [32, 52]) label(ctx, String(j), box.l + (j - .5) * cw, h - 6, {align: 'center', size: 11});
  });

  const outs = readout(el, [['same', 'Digits shared from the start'], ['known', 'Digits of the start left']]);
  const show = () => {
    const [a] = runs(), same = Math.max(0, startCommon - state.n);
    rows.forEach((row, i) => {
      const bits = runs()[i], other = runs()[1 - i];
      row.querySelector('.lyapunov-digits').innerHTML = bits.map((v, j) => {
        const cls = v === null ? 'unknown' : j < same ? 'same' : v !== other[j] ? `differ k${i + 1}` : `after k${i + 1}`;
        return `<span class="${cls}${j === 0 ? ' first' : ''}">${v === null ? '·' : v}</span>`;
      }).join('');
      const x = bitsToX(bits), known = knownBits(bits);
      let xText;
      if (known === 0) xText = '<i>x</i> = not known';
      else if (x.includes('.')) xText = `<i>x</i> = ${x}`;
      else { const [lo, hi] = bitsInterval(bits); xText = `<i>x</i> ∈ [${h(lo).toFixed(2)}, ${h(Math.min(1, hi)).toFixed(2)}]`; }
      row.querySelector('.lyapunov-x').innerHTML = xText;
    });
    passOut.textContent = String(state.n);
    outs.same.textContent = String(same);
    outs.known.textContent = String(knownBits(a));
    fig.redraw();
  };

  const advance = () => {
    if (state.n >= BITS) return false;
    if (state.history.length <= state.n + 1) state.history.push(runs().map(tentBits));
    state.n++; return true;
  };
  const step = () => { if (!advance()) return false; show(); return true; };
  const tick = animate(el, dt => {
    state.t += dt * RATE;
    let moved = false;
    while (state.t >= 1 && state.n < state.goal) { state.t -= 1; moved = advance() || moved; }
    if (moved) show();
    return state.n < state.goal;
  });
  const reset = () => { state.n = 0; state.t = 0; state.goal = 0; show(); };
  const controls = el.querySelector('.fig-controls'), group = document.createElement('div');
  group.className = 'fig-buttons'; group.setAttribute('role', 'group'); group.setAttribute('aria-label', 'Run the passes');
  for (const [name, act] of [['One pass', () => { state.goal = state.n; step(); }], ['▷ Run to pass 52', () => { if (state.n >= BITS) state.n = 0; state.goal = BITS; state.t = 0; tick.start(); }], ['↺ Start again', reset]]) {
    const b = Object.assign(document.createElement('button'), {type: 'button', textContent: name}); b.addEventListener('click', act); group.append(b);
  }
  controls.append(group);
  show();
  el.addEventListener('onscreen', () => { if (!state.played) { state.played = true; state.goal = AUTO; tick.start(); } });

  return {
    // set({n}): show the two runs after n passes
    set(o) { if (o.n !== undefined) { state.played = true; state.n = 0; while (state.n < o.n) advance(); state.goal = state.n; show(); } },
    highlight(key) { state.lit = key; el.querySelector('.lyapunov-bits').dataset.lit = key || ''; fig.redraw(); }
  };
}
