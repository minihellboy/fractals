// Measure the exponent. The program runs nine circular orbits, radius 1/4 to 4, and measures each period by counting
// steps of one fixed size until the body has turned once. The dots are these measurements on log–log axes. The green
// line has the slope 1 − k/2 of the law; the grey lines are the laws of k = −1, 1 and 2 for comparison. The reading
// is the least-squares slope of the dots. One radius is measured per frame, so the dots appear one by one.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {RADII, measuredPeriod, logSlope, exponent, TAU} from '../engine-kepler.mjs';

const minus = v => String(v).replace('-', '−');
const frac = p => ({1.5: '3/2', .5: '1/2', 0: '0', 1: '1', 2: '2', '-0.5': '−1/2', 1.75: '7/4', 1.25: '5/4', .75: '3/4', .25: '1/4', '-0.25': '−1/4'})[p] ?? minus(+p.toFixed(2));

export function build(el, {k = -1} = {}) {
  const state = {k, dots: [], steps: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .6, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const lit = state.lit, box = {l: 46, r: w - 60, t: 14, b: h - 36};
    const A = axes(ctx, box, {x0: Math.log(.2), x1: Math.log(5), y0: Math.log(.4), y1: Math.log(120)});
    const X = r => A.X(Math.log(r)), Y = T => A.Y(Math.log(T));
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (const [r, text] of [[.25, '1/4'], [.5, '1/2'], [1, '1'], [2, '2'], [4, '4']]) {
      ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(X(r), box.t); ctx.lineTo(X(r), box.b); ctx.stroke();
      label(ctx, text, X(r), box.b + 15, {align: 'center', size: 11});
    }
    for (const T of [1, 10, 100]) {
      ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(box.l, Y(T)); ctx.lineTo(box.r, Y(T)); ctx.stroke();
      label(ctx, String(T), box.l - 6, Y(T) + 4, {align: 'right', size: 11});
    }
    label(ctx, 'radius r →', box.r, h - 6, {align: 'right', size: 11.5});
    label(ctx, 'period T', box.l + 6, box.t + 14, {size: 11.5});
    // the laws, as lines through (1, 2π)
    const line = (p, colour, width) => {
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.beginPath();
      ctx.moveTo(X(.2), Y(TAU * .2 ** p)); ctx.lineTo(X(5), Y(TAU * 5 ** p)); ctx.stroke();
    };
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    for (const kk of [-1, 1, 2]) if (kk !== state.k) line(exponent(kk), LINE, 1.2);
    line(exponent(state.k), K[2], lit === 'p' ? 3.6 : 2.2);
    ctx.restore();
    for (const kk of [-1, 1, 2]) {
      const end = Math.min(Math.max(Y(TAU * 5 ** exponent(kk)), box.t + 8), box.b - 4);
      label(ctx, `k = ${minus(kk)}`, box.r + 6, end + 4, {colour: kk === state.k ? (lit === 'k' ? K[1] : K[2]) : MUTED, size: 11.5, font: SERIF, weight: lit === 'k' && kk === state.k ? 700 : ''});
    }
    // the measurements
    ctx.fillStyle = K[0];
    for (const [r, T] of state.dots) { ctx.beginPath(); ctx.arc(X(r), Y(T), lit === 'T' ? 6.5 : 5, 0, TAU); ctx.fill(); }
    label(ctx, `slope 1 − k/2 = ${frac(exponent(state.k))}`, box.l + 10, box.t + 34, {colour: lit === 'k' ? K[1] : K[2], size: 12.5, weight: lit === 'k' ? 700 : 500});
  });

  const outs = readout(el, [['fit', 'Slope fitted to the dots'], ['law', 'Law: <i class="k3">p</i> = 1 − <i class="k2">k</i>/2'], ['steps', 'Passes of the loop']]);
  const report = () => {
    outs.law.textContent = minus(exponent(state.k).toFixed(4));
    outs.fit.textContent = state.dots.length === RADII.length ? minus(logSlope(state.dots.map(d => d[0]), state.dots.map(d => d[1])).toFixed(4)) : `measuring… ${state.dots.length}/${RADII.length}`;
    outs.steps.textContent = state.steps.toLocaleString('en-US');
  };
  const measureNext = () => { const r = RADII[state.dots.length], m = measuredPeriod(state.k, r); state.dots.push([r, m.period]); state.steps += m.steps; };
  const run = animate(el, dt => {
    if (dt > 100) { while (state.dots.length < RADII.length) measureNext(); }
    else if (state.dots.length < RADII.length) measureNext();
    report(); fig.redraw();
    return state.dots.length < RADII.length;
  });
  const restart = () => { state.dots = []; state.steps = 0; report(); fig.redraw(); run.start(); };
  el.addEventListener('onscreen', () => { if (state.dots.length < RADII.length) run.start(); });

  const controls = el.querySelector('.fig-controls');
  const ks = slider(controls, {label: 'Exponent <i class="k2">k</i> of the potential', min: -1.5, max: 3, step: .1, value: state.k, format: v => minus(v.toFixed(1)),
    oninput: v => { state.k = Math.round(v * 10) / 10; picks.select(state.k); restart(); }});
  const picks = choice(controls, [[-1, 'k = −1'], [1, '1'], [2, '2']], state.k, v => { state.k = Number(v); ks.setValue(state.k); restart(); }, 'Exponent k');
  report();

  return {
    set(o) { if (o.k !== undefined) { state.k = o.k; ks.setValue(o.k); picks.select(o.k); restart(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
