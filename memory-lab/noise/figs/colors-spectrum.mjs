// The spectrum on log–log axes: the power of every bin (faint), the averages over bins of equal width on the log
// scale (blue), and the line of slope −β (green) through their centre. The reading is the slope fitted to the bins.
import {canvasIn, choice, readout, label, K, FAINT, SERIF} from '../../article.mjs';
import {N, signal, spectrumOf} from '../engine-colors.mjs';
import {fmt, BUTTONS, frameBox, button, pow10, colourLabel} from './colors.mjs';

export function build(el, {beta = 1, seed = 1} = {}) {
  const state = {beta, seed, lit: null, s: null};
  const compute = () => { state.s = spectrumOf(signal(state.beta, state.seed)); };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {p, f, ps} = state.s, b = {l: 46, r: w - 12, t: 26, b: h - 36};
    // the vertical range: the averages (excluding the 1-bin Nyquist point), with room; whole decades
    const bins = []; for (let i = 0; i < f.length; i++) if (f[i] < .5 - 1e-9) bins.push(i);
    let lo = Infinity, hi = -Infinity; for (const i of bins) { lo = Math.min(lo, Math.log10(ps[i])); hi = Math.max(hi, Math.log10(ps[i])); }
    const y0 = Math.floor(lo - .8), y1 = Math.ceil(hi + .5), x0 = Math.log10(1 / N), x1 = Math.log10(.5);
    const X = v => b.l + (Math.log10(v) - x0) / (x1 - x0) * (b.r - b.l), Y = v => b.b - (Math.log10(v) - y0) / (y1 - y0) * (b.b - b.t);
    ctx.save(); ctx.beginPath(); ctx.rect(b.l, b.t, b.r - b.l, b.b - b.t); ctx.clip();
    ctx.strokeStyle = FAINT; ctx.lineWidth = 1;
    const step = y1 - y0 > 8 ? 2 : 1;
    for (let k = y0; k <= y1; k += step) { ctx.beginPath(); ctx.moveTo(b.l, Y(10 ** k)); ctx.lineTo(b.r, Y(10 ** k)); ctx.stroke(); }
    for (let k = -3; k <= -1; k++) { ctx.beginPath(); ctx.moveTo(X(10 ** k), b.t); ctx.lineTo(X(10 ** k), b.b); ctx.stroke(); }
    // every bin, faint
    ctx.fillStyle = '#b9c6e2';
    for (let k = 1; k < p.length - 1; k++) if (p[k] > 0) ctx.fillRect(X(k / N) - .9, Y(p[k]) - .9, 1.8, 1.8);
    // the line of slope −β through the centre of the averages (on log scales)
    let mx = 0, my = 0; for (const i of bins) { mx += Math.log10(f[i]); my += Math.log10(ps[i]); } mx /= bins.length; my /= bins.length;
    const line = v => 10 ** (my - state.beta * (Math.log10(v) - mx));
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'slope' ? 3.6 : 2.2;
    ctx.beginPath(); ctx.moveTo(X(1 / N), Y(line(1 / N))); ctx.lineTo(X(.5), Y(line(.5))); ctx.stroke();
    // the averages
    const big = state.lit === 'x' || state.lit === 'P';
    ctx.fillStyle = K[0];
    for (const i of bins) { ctx.beginPath(); ctx.arc(X(f[i]), Y(ps[i]), big ? 4.2 : 3.2, 0, 7); ctx.fill(); }
    ctx.restore();
    frameBox(ctx, b);
    for (let k = y0; k <= y1; k += step) label(ctx, pow10(k), b.l - 5, Y(10 ** k) + 4, {align: 'right', size: 11});
    for (const [v, t] of [[1 / N, `1/${N}`], [.001, '0.001'], [.01, '0.01'], [.1, '0.1'], [.5, '0.5']]) {
      if (v === .001 && X(.001) - X(1 / N) < 46) continue;
      label(ctx, t, X(v), b.b + 15, {align: v === .5 ? 'right' : v === 1 / N ? 'left' : 'center', size: 11});
    }
    label(ctx, 'frequency f  (cycles per sample)', b.r, b.b + 30, {align: 'right', size: 11.5, font: SERIF});
    label(ctx, 'power P(f)', b.l + 6, b.t - 9, {font: SERIF, size: 14, colour: K[0]});
    label(ctx, `slope −β = ${fmt(-state.beta, 0)}`, b.r - 4, b.t + 16, {align: 'right', colour: state.lit === 'beta' ? K[1] : K[2], weight: state.lit === 'beta' ? 600 : 500});
    label(ctx, `${colourLabel(state.beta)} noise`, b.r, b.t - 9, {align: 'right', colour: K[1], weight: state.lit === 'beta' ? 600 : 500});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['beta', '<i class="k2">β</i> ='], ['slope', 'Slope fitted to the bins ='], ['seed', 'Seed']]);
  const update = () => {
    compute();
    outs.beta.textContent = String(state.beta); outs.slope.textContent = fmt(state.s.slope); outs.seed.textContent = String(state.seed);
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
