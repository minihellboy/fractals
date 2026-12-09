// "Chaos on a computer": the rotation x ← x + α mod 1 with b bits, that is k ← k + A mod 2^b with A = round(α · 2^b).
// The circle carries the 2^b states (ticks while they fit); the run from 0 is drawn as a chord for each pass and
// a purple dot for each state of the loop. The run closes after exactly 2^b / gcd(A, 2^b) passes. Controls: the
// bits b and the angle α. Readings: A in binary, the gcd, and the loop length.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER, SERIF, SANS} from '../../article.mjs';
import {rotationIncrement, rotationPeriod, gcd} from '../engine-finite.mjs';

export const ALPHAS = {golden: [(Math.sqrt(5) - 1) / 2, '(√5 − 1)/2'], root2: [Math.SQRT2 - 1, '√2 − 1'], third: [1 / 3, '1/3'], eighths: [3 / 8, '3/8']};
const fmt = n => n.toLocaleString('en-US');
const sub2 = '₂';

export function build(el, {alpha = 'golden', bits = 6} = {}) {
  const state = {alpha, bits, t: 0, lit: null};
  let run = null;
  const compute = () => { const N = 2 ** state.bits, A = rotationIncrement(ALPHAS[state.alpha][0], state.bits); run = {N, A, g: gcd(A, N), p: rotationPeriod(A, state.bits)}; };
  compute();
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .78, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {N, A, p} = run, cx = w / 2, cy = h / 2 + 4, R = Math.min(w, h) / 2 - 34, now = Math.min(p, Math.floor(state.t));
    const at = k => { const a = -Math.PI / 2 + 2 * Math.PI * k / N; return [cx + R * Math.cos(a), cy + R * Math.sin(a)]; };
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.arc(cx, cy, R, 0, 7); ctx.stroke();
    if (N <= 512) { ctx.strokeStyle = MUTED; ctx.lineWidth = 1; for (let k = 0; k < N; k++) { const a = -Math.PI / 2 + 2 * Math.PI * k / N, c = Math.cos(a), s = Math.sin(a); ctx.beginPath(); ctx.moveTo(cx + (R - 3) * c, cy + (R - 3) * s); ctx.lineTo(cx + (R + 3) * c, cy + (R + 3) * s); ctx.stroke(); } }
    // the chords of the run: one for each pass
    ctx.strokeStyle = K[0]; ctx.lineWidth = p > 256 ? .6 : 1.2; ctx.globalAlpha = p > 1024 ? .35 : .7; ctx.beginPath();
    let k = 0; ctx.moveTo(...at(0));
    for (let n = 1; n <= now; n++) { k = (k + A) % N; ctx.lineTo(...at(k)); }
    ctx.stroke(); ctx.globalAlpha = 1;
    // first step arc 0 → A: emphasised when A is highlighted in the text
    if (A > 0) {
      ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'A' ? 4.5 : 2; ctx.globalAlpha = state.lit === 'A' ? 1 : .4;
      ctx.beginPath(); ctx.arc(cx, cy, R + 8, -Math.PI / 2, -Math.PI / 2 + 2 * Math.PI * A / N); ctx.stroke();
      ctx.globalAlpha = 1;
      if (state.lit === 'A') { const [ax, ay] = at(A); ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(ax, ay, 5.5, 0, 7); ctx.fill(); }
    }
    // the states of the loop that the run has visited
    if (p <= 512) { let j = 0; for (let n = 0; n < Math.min(now + 1, p); n++) { const [x, y] = at(j); ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(x, y, state.lit === 'p' ? 5 : 3.6, 0, 7); ctx.fill(); j = (j + A) % N; } }
    else if (state.lit === 'p') { ctx.strokeStyle = K[3]; ctx.lineWidth = 3; ctx.beginPath(); ctx.arc(cx, cy, R, 0, 7); ctx.stroke(); }
    // where the run is now
    const [mx, my] = at((now * A) % N); ctx.fillStyle = K[0]; ctx.strokeStyle = PAPER; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(mx, my, 6, 0, 7); ctx.fill(); ctx.stroke();
    label(ctx, '0', cx, cy - R - 10, {align: 'center'});
    const msg = now >= p ? `back at 0 after ${fmt(p)} passes` : `pass ${fmt(now)}`; ctx.font = `500 13px ${SANS}`; const mw = ctx.measureText(msg).width; ctx.fillStyle = PAPER; ctx.globalAlpha = .88; ctx.fillRect(cx - mw / 2 - 6, cy - 11, mw + 12, 22); ctx.globalAlpha = 1;
    label(ctx, now >= p ? `back at 0 after ${fmt(p)} passes` : `pass ${fmt(now)}`, cx, cy + 5, {align: 'center', colour: now >= p ? K[3] : INK, size: 13, weight: 500});
    label(ctx, `${fmt(N)} states`, 8, 16, {colour: K[1]});
  });

  const outs = readout(el, [['A', '<i class="k2">A</i> = round(α · 2<sup><i>b</i></sup>)'], ['g', 'gcd(<i class="k2">A</i>, 2<sup><i>b</i></sup>)'], ['p', 'Loop <i class="k4">p</i>']]);
  const report = () => {
    const bin = run.A.toString(2), m = bin.match(/^(.*?)(0*)$/);
    outs.A.innerHTML = `${fmt(run.A)} = ${m[1]}<span class="k4">${m[2]}</span>${sub2}`;
    outs.g.textContent = fmt(run.g); outs.p.textContent = fmt(run.p);
  };
  const anim = animate(el, dt => { state.t += dt * Math.max(4, run.p / 3); fig.redraw(); return state.t < run.p; });
  const restart = () => { compute(); report(); state.t = 0; fig.redraw(); anim.start(); };
  const controls = el.querySelector('.fig-controls');
  const bs = slider(controls, {label: 'Bits <i class="k2">b</i>', min: 3, max: 12, step: 1, value: state.bits, format: v => `b = ${v}`, play: 4, oninput: v => { state.bits = v; restart(); }});
  const picks = choice(controls, Object.entries(ALPHAS).map(([key, [, name]]) => [key, key === 'golden' ? `α = ${name}` : name]), state.alpha, v => { state.alpha = v; restart(); }, 'Angle α');
  report();
  el.addEventListener('onscreen', () => { if (!state.t) anim.start(); });
  return {
    set(o) { if (o.alpha) { state.alpha = o.alpha; picks.select(o.alpha); } if (o.bits !== undefined) { state.bits = o.bits; bs.setValue(o.bits); } restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
