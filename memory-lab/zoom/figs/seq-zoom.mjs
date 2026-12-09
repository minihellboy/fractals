// Chapter 2: Continuous zoom into 0, side by side: 1/n^p fills solid while 2^-n repeats every factor of 2.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {sequenceIndex, sequenceGap} from '../engine.mjs';

export function build(el, {p = 1, z = 0} = {}) {
  const state = {p, z, running: true, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .22, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 16, gap = 24, half = Math.floor((w - 2 * pad - gap) / 2);
    const R = 2 ** -state.z;
    const barY = 42, barH = Math.max(44, h - 92);

    const drawPanel = (ox, title, col, drawPts, relGap, dimText) => {
      label(ctx, title, ox, 20, {colour: col, size: 13.5, weight: 600});
      label(ctx, dimText, ox + half, 20, {align: 'right', colour: MUTED, size: 11.5});
      label(ctx, `Window [0, ${R >= .01 ? R.toFixed(3) : R.toExponential(1)}] enlarged to [0, 1]`, ox, 36, {colour: MUTED, size: 11});
      ctx.fillStyle = PAPER; ctx.fillRect(ox, barY, half, barH);
      drawPts(ox, barY, half, barH);
      ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.strokeRect(ox, barY, half, barH);

      // Relative gap meter underneath
      const mY = barY + barH + 22, mH = 12;
      label(ctx, `Largest gap / window = ${(100 * relGap).toFixed(relGap < .01 ? 2 : 1)}%`, ox, mY - 5, {colour: INK, size: 11.5});
      ctx.fillStyle = '#ecebe4'; ctx.fillRect(ox, mY, half, mH);
      ctx.fillStyle = col; ctx.fillRect(ox, mY, Math.min(half, relGap * half), mH);
      ctx.strokeStyle = LINE; ctx.strokeRect(ox, mY, half, mH);
    };

    // Left panel: 1/n^p
    const pGap = Math.min(1, sequenceGap(state.p, R) / R);
    drawPanel(pad, `1 / n^${state.p}`, K[0], (x, y, bw, bh) => {
      ctx.fillStyle = K[0];
      const n0 = sequenceIndex(state.p, R);
      for (let n = n0, drawn = 0; ; n++, drawn++) {
        const u = n ** -state.p / R * bw, next = (n + 1) ** -state.p / R * bw;
        if (u - next < 1.05 || drawn > 4000) { ctx.fillRect(x, y, Math.min(bw, u), bh); break; }
        ctx.fillRect(x + u - .75, y, 1.5, bh);
      }
    }, pGap, 'dim_A = 1');

    // Right panel: 2^-n (exact self-similarity modulo 1 in log2!)
    // Largest k with 2^-k <= R is ceil(z); rescaled points are 2^(z - k)
    const k0 = Math.ceil(state.z - 1e-12);
    const firstPos = 2 ** (state.z - k0); // in (0.5, 1]
    const expGapRatio = Math.max(1 - firstPos, firstPos / 2); // gap inside [0, R], always >= 0.5 of firstPos (~0.5)
    drawPanel(pad + half + gap, '2⁻ⁿ (geometric)', K[2], (x, y, bw, bh) => {
      ctx.fillStyle = K[2];
      for (let j = 0; j < 20; j++) {
        const u = firstPos * 2 ** -j * bw;
        if (u < .8) { ctx.fillRect(x, y, 2, bh); break; }
        ctx.fillRect(x + u - .9, y, 1.8, bh);
      }
    }, firstPos / 2, 'dim_A = 0');
  });

  const controls = el.querySelector('.fig-controls');
  const pauseBtn = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: 'Ⅱ Pause'});
  controls.append(pauseBtn);
  const pickP = choice(controls, [[.5, 'p = 0.5'], [1, 'p = 1'], [2, 'p = 2'], [4, 'p = 4']], state.p, v => {
    state.p = Number(v); fig.redraw(); report();
  }, 'Power p');
  const sZ = slider(controls, {label: 'Zoom depth <i>z</i> (window 2<sup>−<i>z</i></sup>)', min: 0, max: 14, step: .05, value: state.z,
    format: v => `× ${Math.round(2 ** v).toLocaleString('en')}`,
    oninput: v => { state.z = v; state.running = false; anim.stop(); pauseBtn.textContent = '▷ Play zoom'; fig.redraw(); report(); }});

  const outs = readout(el, [['poly', '1/<i>n<sup>p</sup></i> relative gap'], ['exp', '2<sup>−<i>n</i></sup> relative gap']]);
  const report = () => {
    const R = 2 ** -state.z;
    const rel = sequenceGap(state.p, R) / R;
    outs.poly.textContent = `${(100 * rel).toFixed(rel < .01 ? 2 : 1)}%`;
    outs.exp.textContent = '50.0% (every factor of 2)';
  };

  const anim = animate(el, dt => {
    if (!state.running) return false;
    state.z = dt > 100 ? 8 : (state.z + dt * 1.15) % 14;
    sZ.setValue(state.z);
    fig.redraw(); report();
    return dt <= 100;
  });
  pauseBtn.addEventListener('click', () => {
    state.running = !state.running;
    pauseBtn.textContent = state.running ? 'Ⅱ Pause' : '▷ Play zoom';
    if (state.running) anim.start(); else anim.stop();
  });
  report();
  el.addEventListener('onscreen', () => { if (state.running) anim.start(); });

  return {
    set(o) {
      if (o.p !== undefined) { state.p = o.p; pickP.select(o.p); }
      if (o.z !== undefined) { state.z = o.z; sZ.setValue(o.z); state.running = false; anim.stop(); pauseBtn.textContent = '▷ Play zoom'; }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
