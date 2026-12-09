// Power per octave: one bar for the octave of bins k … 2k − 1, on a log scale. The green line rises or falls by the
// factor 2^(1 − β) per octave. White noise doubles per octave, pink noise is level, brown noise halves.
import {canvasIn, choice, readout, label, K, FAINT, SERIF} from '../../article.mjs';
import {signal, spectrumOf, octavePowers, octaveRatio, theoryRatio} from '../engine-colors.mjs';
import {fmt, BUTTONS, frameBox, button, pow10, colourLabel} from './colors.mjs';

const FROM = 3;   // the fit uses the octaves from bin 8 on; the lower ones hold 1, 2 and 4 bins

export function build(el, {beta = 1, seed = 1} = {}) {
  const state = {beta, seed, lit: null, oct: null};
  const compute = () => { state.oct = octavePowers(spectrumOf(signal(state.beta, state.seed)).p); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .54, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const oct = state.oct, m = oct.length, b = {l: 46, r: w - 12, t: 26, b: h - 38};
    const logs = oct.map(o => Math.log10(o.power));
    // the theory line, through the mean of the fitted octaves
    let mj = 0, ml = 0, c = 0; for (let j = FROM; j < m; j++) { mj += j; ml += logs[j]; c++; } mj /= c; ml /= c;
    const slope10 = (1 - state.beta) * Math.log10(2), line = j => ml + slope10 * (j - mj);
    const all = [...logs, line(-.5), line(m - .5)];
    const y0 = Math.floor(Math.min(...all) - .6), y1 = Math.ceil(Math.max(...all) + .3);
    const slot = (b.r - b.l) / m, X = j => b.l + (j + .5) * slot, Y = v => b.b - (v - y0) / (y1 - y0) * (b.b - b.t);
    const step = y1 - y0 > 7 ? 2 : 1;
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    for (let k = y0; k <= y1; k += step) { ctx.beginPath(); ctx.moveTo(b.l, Y(k)); ctx.lineTo(b.r, Y(k)); ctx.stroke(); label(ctx, pow10(k), b.l - 5, Y(k) + 4, {align: 'right', size: 11}); }
    // the bars; the octaves left out of the fit are lighter
    for (let j = 0; j < m; j++) {
      ctx.fillStyle = K[0]; ctx.globalAlpha = j < FROM ? .35 : state.lit === 'P' || state.lit === 'x' ? 1 : .8;
      ctx.fillRect(X(j) - slot * .36, Y(logs[j]), slot * .72, b.b - Y(logs[j]));
    }
    ctx.globalAlpha = 1;
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'ratio' || state.lit === 'slope' ? 3.6 : 2.2;
    ctx.beginPath(); ctx.moveTo(X(-.5), Y(line(-.5))); ctx.lineTo(X(m - .5), Y(line(m - .5))); ctx.stroke();
    frameBox(ctx, b);
    for (let j = 0; j < m; j++) if (m < 12 || j % 2 === 0) label(ctx, String(oct[j].lo), X(j), b.b + 14, {align: 'center', size: 10.5});
    label(ctx, 'octave from bin k to 2k − 1', b.r, b.b + 30, {align: 'right', size: 11.5, font: SERIF});
    label(ctx, 'power in the octave', b.l + 6, b.t - 9, {font: SERIF, size: 14, colour: K[0]});
    label(ctx, `× ${fmt(theoryRatio(state.beta), state.beta > 2 ? 2 : state.beta === 2 ? 1 : 0)} per octave`, b.r - 4, b.t + 16, {align: 'right', colour: state.lit === 'beta' ? K[1] : K[2], weight: state.lit === 'beta' ? 600 : 500});
    label(ctx, `${colourLabel(state.beta)} noise`, b.r, b.t - 9, {align: 'right', colour: K[1], weight: state.lit === 'beta' ? 600 : 500});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['ratio', 'Measured ratio, one octave to the one below ='], ['theory', 'Theory 2<sup>1 − <i class="k2">β</i></sup> =']]);
  const update = () => {
    compute();
    outs.ratio.textContent = octaveRatio(state.oct, FROM).toFixed(2); outs.theory.textContent = String(theoryRatio(state.beta));
    fig.redraw();
  };
  const picks = choice(controls, BUTTONS, state.beta, v => { state.beta = Number(v); update(); }, 'Colour of the noise');
  button(controls, '↻ New sample', () => { state.seed += 1; update(); });
  update();

  return {
    set(o) { if (o.beta !== undefined) { state.beta = o.beta; picks.select(o.beta); } if (o.seed !== undefined) state.seed = o.seed; update(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
