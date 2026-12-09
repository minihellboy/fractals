// "The colours of noise": the opening figure, and the drawing helpers the other figures of the chapter share.
// Left: the program, with the seed and β written into it. Right: the signal it makes. A colour button moves β
// smoothly to its value, so the reader sees the same signal change colour: the phases stay, only the gains change.
// "♪ Listen" plays about 3 s of the same noise (bins below 30 Hz removed), with a fade in and out and a stop.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {N, COLOURS, colourOf, signal, spectralSlope, shapedNoise} from '../engine-colors.mjs';
import {powerSpectrum} from '../engine.mjs';

export const fmt = (v, d = 2) => (Math.abs(v) < .5 * 10 ** -d ? 0 : v).toFixed(d).replace('-', '−');
export const colourLabel = beta => colourOf(beta) ?? 'coloured';
export const BUTTONS = COLOURS.map(([name, b]) => [b, `${name} · β = ${b}`]);

// Stroke ys[from … to] with x = X(i), y = Y(ys[i]). With more points than pixels, each pixel column gets one stroke
// from its smallest to its largest value, so that no peak is lost.
export function drawPath(ctx, ys, X, Y, {from = 0, to = ys.length - 1, colour = K[0], width = 1.2} = {}) {
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.lineJoin = 'round'; ctx.beginPath();
  const per = (to - from) / Math.max(1, Math.abs(X(to) - X(from)));
  if (per <= 2) { for (let i = from; i <= to; i++) i === from ? ctx.moveTo(X(i), Y(ys[i])) : ctx.lineTo(X(i), Y(ys[i])); }
  else {
    let i = from, first = true;
    while (i <= to) {
      const px = Math.floor(X(i)); let lo = Infinity, hi = -Infinity, j = i;
      for (; j <= to && Math.floor(X(j)) === px; j++) { lo = Math.min(lo, ys[j]); hi = Math.max(hi, ys[j]); }
      if (first) { ctx.moveTo(px + .5, Y(ys[i])); first = false; }
      ctx.lineTo(px + .5, Y(lo)); ctx.lineTo(px + .5, Y(hi)); ctx.lineTo(px + .5, Y(ys[j - 1]));
      i = j;
    }
  }
  ctx.stroke();
}
export function frameBox(ctx, b) { ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(Math.round(b.l) + .5, Math.round(b.t) + .5, Math.round(b.r - b.l), Math.round(b.b - b.t)); }
export function button(parent, text, onclick, className = 'fig-step') {
  const b = Object.assign(document.createElement('button'), {type: 'button', className, textContent: text});
  b.addEventListener('click', onclick); parent.append(b); return b;
}
const SUP = {'-': '⁻', '.': '·', 0: '⁰', 1: '¹', 2: '²', 3: '³', 4: '⁴', 5: '⁵', 6: '⁶', 7: '⁷', 8: '⁸', 9: '⁹'};
export const pow10 = k => k === 0 ? '1' : k === 1 ? '10' : '10' + [...String(k)].map(c => SUP[c] ?? c).join('');

// ——— Sound ———
// One player per figure. The AudioContext is made on the first press. The periodic FFT clip loops smoothly up to 20 s
// so the reader can switch colours while listening, with a clean fade in and out and an automatic offscreen stop.
const GAIN = .15, LEVEL = .03, FADE = .06, CLIP = 1 << 17, LOW_HZ = 30, MAX_DUR = 20;
export function player(el, onchange) {
  let context = null, playing = null;
  const stop = () => {
    if (!playing) return;
    const {src, gain} = playing, t = context.currentTime;
    gain.gain.cancelScheduledValues(t); gain.gain.setValueAtTime(gain.gain.value, t); gain.gain.linearRampToValueAtTime(0, t + .04);
    try { src.stop(t + .05); } catch { /* already stopped */ }
    playing = null; onchange(false);
  };
  const play = (beta, seed) => {
    stop();
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return;
    context ??= new Ctx();
    context.resume?.();
    const rate = context.sampleRate, n = CLIP, y = shapedNoise(n, beta, seed, Math.ceil(LOW_HZ * n / rate));
    let s = 0; for (const v of y) s += v * v;
    const level = Math.min(GAIN, LEVEL / Math.sqrt(s / n)), dur = MAX_DUR;
    const buffer = context.createBuffer(1, n, rate); buffer.copyToChannel(Float32Array.from(y), 0);
    const src = context.createBufferSource(), gain = context.createGain(), t = context.currentTime + .02;
    src.buffer = buffer; src.loop = true;
    gain.gain.value = 0;
    gain.gain.setValueAtTime(0, t); gain.gain.linearRampToValueAtTime(level, t + FADE);
    gain.gain.setValueAtTime(level, t + dur - FADE); gain.gain.linearRampToValueAtTime(0, t + dur);
    src.connect(gain).connect(context.destination);
    src.start(t); src.stop(t + dur);
    playing = {src, gain};
    src.onended = () => { if (playing?.src === src) { playing = null; onchange(false); } };
    onchange(true);
  };
  // stop when the figure leaves the screen
  el.addEventListener('offscreen', stop);
  new IntersectionObserver(entries => { if (!entries.at(-1).isIntersecting) stop(); }).observe(el);
  return {play, stop, get playing() { return playing !== null; }};
}

const TWEEN = .7;   // seconds for β to move to a new value

export function build(el, {beta = 1, seed = 1} = {}) {
  const state = {beta, from: beta, to: beta, t: 1, seed, lit: null, x: signal(beta, seed)};
  el.innerHTML = `<div class="colors-figure">
      <pre class="colors-code" aria-label="The program"></pre>
      <div class="fig-canvas"></div>
    </div>
    <div class="fig-controls"></div>
    <figcaption>Left: the program, with the current <i class="k2">β</i>. Right: the <b class="k1">signal</b> <i class="k1">y</i> it returns, 4,096 numbers. The phases come from the seed and stay the same for every <i class="k2">β</i>.</figcaption>`;
  const code = el.querySelector('.colors-code'), controls = el.querySelector('.fig-controls');

  const writeCode = () => {
    const B = `<span class="k2${state.lit === 'beta' ? ' lit' : ''}">${state.beta.toFixed(2)}</span>`, half = `<span class="k2">${fmt(-state.beta / 2)}</span>`;
    const name = colourOf(Math.round(state.beta * 100) / 100);
    code.innerHTML = `seed = ${state.seed};  β = ${B}
<span class="k1${state.lit === 'x' ? ' lit' : ''}">x</span> = whiteNoise(${N}, seed)
X = fft(x)
<b>for</b> f <b>in</b> 1 … ${N / 2}:
    X[±f] = X[±f] · f<sup>${half}</sup>
<span class="k1${state.lit === 'y' ? ' lit' : ''}">y</span> = ifft(X)   <span class="colors-note">${name ? `# ${name} noise` : '# between two colours'}</span>`;
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const b = {l: 26, r: w - 10, t: 24, b: h - 22};
    const X = i => b.l + i / (N - 1) * (b.r - b.l), Y = v => (b.t + b.b) / 2 - v / 4.2 * (b.b - b.t) / 2;
    frameBox(ctx, b);
    ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(b.l, Y(0)); ctx.lineTo(b.r, Y(0)); ctx.stroke();
    for (const v of [-3, 0, 3]) label(ctx, fmt(v, 0), b.l - 5, Y(v) + 4, {align: 'right', size: 11});
    drawPath(ctx, state.x, X, Y, {width: state.lit === 'x' || state.lit === 'y' ? 1.8 : 1.1});
    const name = colourOf(Math.round(state.beta * 100) / 100);
    label(ctx, 'y', b.l + 6, b.t - 8, {font: SERIF, size: 15, colour: K[0]});
    label(ctx, `${name ? name + ' noise, ' : ''}β = ${state.beta.toFixed(2)}`, b.r, b.t - 8, {align: 'right', colour: K[1], weight: 500});
    label(ctx, 'sample t →', b.r, b.b + 16, {align: 'right', size: 11});
  });

  const outs = readout(el, [['beta', '<i class="k2">β</i> ='], ['slope', 'Fitted spectral slope <i class="k3">−β̂</i> =']]);
  const report = () => {
    outs.beta.textContent = state.beta.toFixed(2);
    outs.slope.textContent = fmt(spectralSlope(powerSpectrum(state.x)));
  };
  const show = () => { state.x = signal(state.beta, state.seed); writeCode(); report(); fig.redraw(); };

  const run = animate(el, dt => {
    state.t = Math.min(1, state.t + dt / TWEEN);
    const e = state.t < 1 ? .5 - .5 * Math.cos(Math.PI * state.t) : 1;
    state.beta = state.from + (state.to - state.from) * e;
    show();
    return state.t < 1;
  });
  const moveTo = target => {
    if (Math.abs(target - state.beta) < 1e-9) { state.from = state.to = target; state.t = 1; show(); return; }
    state.from = state.beta; state.to = target; state.t = 0; run.start();
  };

  const picks = choice(controls, BUTTONS, state.beta, v => { betaSlider.setValue(Number(v)); moveTo(Number(v)); if (sound.playing) sound.play(Number(v), state.seed); }, 'Colour of the noise');
  const betaSlider = slider(controls, {label: '<i class="k2">β</i>', min: 0, max: 3, step: .05, value: state.beta, format: v => v.toFixed(2),
    oninput: v => { sound.stop(); picks.select(v); state.t = 1; state.beta = state.from = state.to = v; show(); }});
  button(controls, '↻ New sample', () => { sound.stop(); state.seed += 1; state.beta = state.to; state.t = 1; show(); });
  const listen = button(controls, '♪ Listen', () => sound.playing ? sound.stop() : sound.play(state.to, state.seed), 'fig-step colors-listen');
  listen.setAttribute('aria-pressed', 'false');
  const sound = player(el, on => { listen.textContent = on ? '■ Stop' : '♪ Listen'; listen.setAttribute('aria-pressed', String(on)); });
  show();

  return {
    set(o) {
      if (o.seed !== undefined) { state.seed = o.seed; state.x = signal(state.beta, state.seed); }
      if (o.beta !== undefined) { picks.select(o.beta); betaSlider.setValue(o.beta); moveTo(o.beta); if (sound.playing) sound.play(o.beta, state.seed); }
      else show();
    },
    highlight(key) { state.lit = key; writeCode(); fig.redraw(); }
  };
}
