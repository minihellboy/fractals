// "Pink noise from many clocks", figure 4: the dice program. Left: the program, and the last steps of its table of
// K dice; a purple cell was rerolled at that step, so row k changes once every 2^k steps. Right: the spectrum of the
// sum, measured from 131,072 steps (blue), the exact time-averaged spectrum (grey) and a line of slope −1 (green).
// ♪ Listen plays 4 s of the same program at the sample rate of the sound card.
import {canvasIn, animate, slider, readout, label, K as KC, INK, MUTED, LINE, MONO} from '../../article.mjs';
import {createDice, diceProgram, diceSignal, diceSpectrum, diceBand, changedRows, ctz, measureProgram, bandSlope, DICE, DIE_MEAN} from '../engine-clocks.mjs';
import {logPlot, curve, measured, band, runner, stepButton, fmt, groupDigits} from './clocks.mjs';

const RATE = 4, MAX_K = 12, SECONDS = 4, GAIN = .12;

export function build(el, {K = 8, seed = 1, columns = 24} = {}) {
  const state = {K, seed, lit: null, m: null, pieces: 0, history: [], t: 0, paused: false};
  let dice = null;
  el.insertAdjacentHTML('afterbegin', `<div class="clocks-dice">
      <div class="clocks-dice-left">
        <pre class="clocks-code" aria-label="The dice program"></pre>
        <div class="fig-canvas clocks-table"></div>
      </div>
      <div class="fig-canvas clocks-spec"></div>
    </div>
    <div class="fig-controls"></div>`);
  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);
  const code = el.querySelector('.clocks-code');
  const cols = () => el.clientWidth < 560 ? 12 : columns;

  // ---- the program and its table ----
  const writeCode = () => {
    const last = state.history.at(-1), n = last.n, k = 1 + ctz(n), Ks = `<span class="k2">${state.K}</span>`;
    const lit = key => state.lit === key ? ' lit' : '';
    code.innerHTML = `<span class="k2${lit('K')}">K</span> = ${Ks}
<span class="k1">dice</span> = [roll() for each of K rows]
<b>for</b> n = 1, 2, 3, …:
    <span class="k1">dice</span>[0] = roll()
    <span class="k4${lit('ctz')}">k = 1 + ctz(n)</span>
    <b>if</b> k &lt; <span class="k2">K</span>: <span class="k1">dice</span>[k] = roll()
    <b>output</b> sum(<span class="k1">dice</span>)
<span class="clocks-trace">n = ${n} = ${n.toString(2)} in binary
ctz(n) = ${ctz(n)}, so k = ${k}${k < state.K ? '' : ' (no such row)'}
output <span class="k1">${last.sum}</span></span>`;
  };

  const drawTable = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const C = cols(), hist = state.history.slice(-C), rows = state.K;
    const left = 46, top = 22, cw = (w - left - 8) / C, rh = (h - top - 12) / (rows + 1);
    label(ctx, 'step n', left - 6, top - 6, {align: 'right', size: 10.5, colour: MUTED});
    hist.forEach((s, c) => { if (s.n % 4 === 0) label(ctx, String(s.n), left + (c + .5) * cw, top - 6, {align: 'center', size: 10, font: MONO}); });
    for (let k = 0; k < rows; k++) {
      const y = top + k * rh;
      label(ctx, `row ${k}`, left - 6, y + rh / 2 + 4, {align: 'right', size: 10.5, colour: MUTED});
      hist.forEach((s, c) => {
        const x = left + c * cw, hit = s.changed.includes(k);
        if (hit) { ctx.fillStyle = KC[3]; ctx.globalAlpha = state.lit === 'ctz' ? .45 : .22; ctx.fillRect(x + 1, y + 1, cw - 2, rh - 2); ctx.globalAlpha = 1; }
        label(ctx, String(s.values[k]), x + cw / 2, y + rh / 2 + 4, {align: 'center', size: Math.min(12, cw * .7), font: MONO, colour: hit ? KC[3] : INK, weight: hit ? 600 : ''});
      });
    }
    const ys = top + rows * rh + 4;
    ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(left, ys - 2); ctx.lineTo(w - 8, ys - 2); ctx.stroke();
    label(ctx, 'sum', left - 6, ys + rh / 2 + 4, {align: 'right', size: 10.5, colour: KC[0]});
    hist.forEach((s, c) => label(ctx, String(s.sum), left + (c + .5) * cw, ys + rh / 2 + 4, {align: 'center', size: Math.min(11, cw * .62), font: MONO, colour: KC[0]}));
    // the newest column
    if (hist.length) { ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.strokeRect(left + (hist.length - 1) * cw + .5, top - 1.5, cw - 1, rows * rh + rh + 6); }
  };
  // The table has one line per row, so its height follows K: a new canvas whenever K changes.
  const tableBox = el.querySelector('.clocks-table');
  let table = null, tableRows = 0;
  const fitTable = () => {
    if (table && tableRows === state.K) return;
    table?.destroy?.();
    tableBox.replaceChildren(); tableRows = state.K;
    const w = Math.max(160, tableBox.clientWidth || 420);
    table = canvasIn(tableBox, (22 + 12 + (state.K + 1) * 21) / w, drawTable);
  };

  // ---- the spectrum ----
  const spec = canvasIn(el.querySelector('.clocks-spec'), .72, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 44, r: w - 10, t: 10, b: h - 34}, f0 = 1 / DICE.segment, Kn = state.K;
    const {X, Y} = logPlot(ctx, box, {f0, f1: .5, s0: 1, s1: 3e4, ylabel: 'S(f)', xlabel: 'f, cycles per step'});
    const mid = diceBand(Kn);
    if (mid) band(ctx, box, X, mid);
    curve(ctx, box, X, Y, f => diceSpectrum(Kn, f), f0, .5, {colour: MUTED, width: 1});
    measured(ctx, box, X, Y, state.m);
    if (mid) {
      const fm = Math.sqrt(mid[0] * mid[1]), c = fm * diceSpectrum(Kn, fm);
      curve(ctx, box, X, Y, f => c / f, f0, .5, {width: 1.2, dash: [5, 5]});
      curve(ctx, box, X, Y, f => c / f, mid[0], mid[1], {width: state.lit === 'slope' ? 3.6 : 2.4});
      const sx = X(mid[1]), flipS = sx + 56 > box.r;
      label(ctx, 'slope −1', flipS ? sx - 6 : sx + 4, Y(c / mid[1]) - 8, {align: flipS ? 'right' : 'left', colour: KC[2], size: 11.5});
    } else label(ctx, 'too few rows for a 1/f band', box.r - 8, box.t + 16, {align: 'right', colour: MUTED, size: 11.5});
    if (state.pieces < DICE.count) label(ctx, `measuring … ${state.pieces} of ${DICE.count} pieces`, box.r - 8, box.t + 33, {align: 'right', colour: MUTED, size: 11.5});
  });

  const outs = readout(el, [['n', 'Step <i>n</i>'], ['rows', 'Rerolled rows'], ['slope', 'Fitted slope, measured']]);
  const reportStep = () => {
    const last = state.history.at(-1);
    outs.n.textContent = `${groupDigits(last.n)} = ${last.n.toString(2)}₂`;
    outs.rows.textContent = last.changed.join(' and ');
  };
  const reportSlope = () => {
    const mid = diceBand(state.K);
    outs.slope.textContent = !mid ? 'no band: K ≥ 6' : state.pieces < DICE.count ? '…' : fmt(bandSlope(state.m, ...mid));
  };

  // one step of the program on the screen
  const step = () => {
    dice.step();
    state.history.push({n: dice.n, values: Int8Array.from(dice.rows), changed: changedRows(dice.n, state.K), sum: dice.sum});
    if (state.history.length > 48) state.history.shift();
  };
  const ticker = animate(el, dt => {
    if (dt > 1 || state.paused) return false;        // reduced motion or paused: keep current steps
    state.t += dt * RATE;
    if (state.t >= 1) { state.t -= 1; step(); writeCode(); reportStep(); table.redraw(); }
    return true;
  });

  const work = runner(el, () => { reportSlope(); spec.redraw(); });
  const restart = () => {
    fitTable();
    dice = createDice(state.K, state.seed); state.history = []; state.t = 0;
    for (let i = 0; i < cols(); i++) step();
    writeCode(); reportStep(); table.redraw();
    state.m = null; state.pieces = 0; delete el.dataset.measured;
    const gen = (function* () {
      const g = measureProgram(diceProgram(state.K, state.seed).fill, DICE.segment, DICE.count);
      let r;
      while (!(r = g.next()).done) { if (r.value.done) { state.pieces = r.value.avg.count; state.m = r.value.avg.result(); } yield; }
      return r.value;
    })();
    reportSlope(); spec.redraw();
    el.dataset.state = `${state.K},${state.seed}`;
    work.run(gen, m => { state.m = m; reportSlope(); el.dataset.measured = `${state.K},${state.seed}`; });
    if (!state.paused) ticker.start();
  };

  // ---- sound: made on the first press, never on its own ----
  let audio = null, source = null, gain = null;
  const controls = el.querySelector('.fig-controls');
  const ks = slider(controls, {label: 'Rows <i class="k2">K</i>', min: 2, max: MAX_K, step: 1, value: state.K, oninput: v => { stop(); state.K = v; restart(); }});
  const pauseBtn = stepButton(controls, '❚❚ Pause', () => {
    state.paused = !state.paused;
    pauseBtn.textContent = state.paused ? '▷ Run' : '❚❚ Pause';
    pauseBtn.setAttribute('aria-pressed', String(state.paused));
    if (state.paused) ticker.stop(); else ticker.start();
  });
  pauseBtn.setAttribute('aria-pressed', 'false');
  stepButton(controls, '+1 step', () => {
    state.paused = true; pauseBtn.textContent = '▷ Run'; pauseBtn.setAttribute('aria-pressed', 'true'); ticker.stop();
    step(); writeCode(); reportStep(); table.redraw();
  });
  stepButton(controls, '↻ New sample', () => { stop(); state.seed++; restart(); });
  const listen = stepButton(controls, '♪ Listen', () => source ? stop() : play());
  listen.classList.add('clocks-listen'); listen.dataset.playing = 'false';
  const shown = playing => { listen.textContent = playing ? '■ Stop' : '♪ Listen'; listen.dataset.playing = String(playing); listen.setAttribute('aria-pressed', String(playing)); };
  function play() {
    const Ctx = window.AudioContext || window.webkitAudioContext; if (!Ctx) return;
    audio ??= new Ctx();
    audio.resume?.();
    const rate = audio.sampleRate, n = Math.round(rate * SECONDS), x = diceSignal(n, state.K, state.seed);
    const centre = DIE_MEAN * state.K; let peak = 1e-9;
    for (let i = 0; i < n; i++) { x[i] -= centre; peak = Math.max(peak, Math.abs(x[i])); }
    const buffer = audio.createBuffer(1, n, rate), data = buffer.getChannelData(0);
    for (let i = 0; i < n; i++) data[i] = x[i] / peak;
    source = audio.createBufferSource(); source.buffer = buffer;
    gain = audio.createGain(); gain.gain.value = 0; const t = audio.currentTime;
    gain.gain.setValueAtTime(0, t); gain.gain.linearRampToValueAtTime(GAIN, t + .08);
    gain.gain.setValueAtTime(GAIN, t + SECONDS - .3); gain.gain.linearRampToValueAtTime(0, t + SECONDS);
    source.connect(gain).connect(audio.destination);
    const mine = source; source.onended = () => { if (source === mine) { source = null; shown(false); } };
    source.start(t); source.stop(t + SECONDS);
    shown(true);
  }
  function stop() {
    if (!source) return;
    const t = audio.currentTime, s = source;
    gain.gain.cancelScheduledValues(t); gain.gain.setValueAtTime(gain.gain.value, t); gain.gain.linearRampToValueAtTime(0, t + .06);
    try { s.stop(t + .07); } catch {}
    source = null; shown(false);
  }
  el.addEventListener('offscreen', stop);
  new IntersectionObserver(entries => { if (!entries.at(-1).isIntersecting) stop(); }).observe(el);

  restart();
  return {
    set(o) {
      if (o.K !== undefined) { state.K = o.K; ks.setValue(o.K); }
      if (o.seed !== undefined) state.seed = o.seed;
      stop(); restart();
    },
    highlight(key) { state.lit = key; writeCode(); table.redraw(); spec.redraw(); }
  };
}
