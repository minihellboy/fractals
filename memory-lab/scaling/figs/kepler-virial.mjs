// The virial theorem as two running means. One orbit that is not a circle: it starts at (1, 0), straight up, with
// s times the circular speed. Left: the path up to now. Right: 2K (blue) and kV (green) at each moment, pale, and
// their running means from the start, thick; the purple dashed line is the limit 2kE/(k + 2) of both means.
// Controls: the exponent k, the start speed s, and a rerun. The orbit is integrated by the engine (velocity Verlet,
// one fixed step, trapezoid rule for the running sums).
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {virialOrbit, averages, sampleAt, virialLimit, ORBIT, TAU} from '../engine-kepler.mjs';

const PLAY = 10;                               // seconds for the ten laps
const minus = v => String(v).replace('-', '−');
const PALE = ['#a9bde3', '#9cc7bd'];

export function build(el, {k = -1, speed = .7} = {}) {
  const state = {k, speed, t: 0, lit: null};
  let orbit = virialOrbit(k, speed);
  el.insertAdjacentHTML('afterbegin', `<div class="kepler-two wide-right"><div class="fig-canvas"></div><div class="fig-canvas"></div></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const [boxA, boxB] = el.querySelectorAll('.fig-canvas');
  const limit = () => virialLimit(state.k, orbit.energy);

  const plane = canvasIn(boxA, 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const c = w / 2, s = (w / 2 - 14) / Math.max(1, orbit.rMax), P = i => [c + orbit.x[i] * s, c - orbit.y[i] * s];
    ctx.setLineDash([4, 4]); ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.arc(c, c, s, 0, TAU); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(c, c, 3, 0, TAU); ctx.fill();
    const n = sampleAt(orbit, state.t);
    ctx.strokeStyle = K[0]; ctx.globalAlpha = .7; ctx.lineWidth = 1.2; ctx.beginPath();
    for (let i = 0; i <= n; i++) i ? ctx.lineTo(...P(i)) : ctx.moveTo(...P(i));
    ctx.stroke(); ctx.globalAlpha = 1;
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(...P(n), 6, 0, TAU); ctx.fill();
    label(ctx, `k = ${minus(state.k)},  s = ${state.speed.toFixed(2)}`, 8, 18, {colour: K[1], font: SERIF, size: 14});
    label(ctx, 'dashed: r = 1', 8, h - 8, {size: 11});
  });

  // the lowest value of the remainder over the whole orbit, so that the frame holds it and stays still during a run
  const lowest = new WeakMap();
  const lowestRemainder = o => {
    if (!lowest.has(o)) { let m = 0; for (let i = 1; i < o.t.length; i++) { const r = averages(o, i).remainder; if (r < m) m = r; } lowest.set(o, m); }
    return lowest.get(o);
  };

  const graph = canvasIn(boxB, boxB.clientWidth < 520 ? .62 : .4, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const lit = state.lit, L = limit(), y0 = Math.min(-.42 * L, 1.05 * lowestRemainder(orbit)), top = 2.4 * L, box = {l: 44, r: w - 12, t: 26, b: h - 30};
    const {X, Y} = axes(ctx, box, {x0: 0, x1: ORBIT.tMax, y0, y1: top});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    ctx.beginPath(); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke();
    for (let n = 0; n <= 10; n += 2) label(ctx, String(n), X(n * TAU), box.b + 15, {align: 'center', size: 11});
    label(ctx, 'time, in laps of the circle r = 1 →', box.r, h - 2, {align: 'right', size: 11.5});
    for (const v of [0, L, 2 * L]) label(ctx, v.toFixed(2), box.l - 6, Y(v) + 4, {align: 'right', size: 11});
    const n = sampleAt(orbit, state.t), every = Math.max(1, Math.floor(n / 1500));
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // values at each moment, pale
    for (const [arr, colour, key] of [[orbit.twoK, PALE[0], 'K'], [orbit.kV, PALE[1], 'V']]) {
      ctx.strokeStyle = colour; ctx.lineWidth = lit === key ? 2 : 1; ctx.beginPath();
      for (let i = 0; i <= n; i += every) i ? ctx.lineTo(X(orbit.t[i]), Y(arr[i])) : ctx.moveTo(X(0), Y(arr[0]));
      ctx.stroke();
    }
    // the virial remainder (r · p) / t = ⟨2K⟩ − ⟨kV⟩, decaying to 0 like 1/t
    ctx.strokeStyle = K[1]; ctx.lineWidth = lit === 'rem' ? 2.8 : 1.5; ctx.globalAlpha = lit === 'rem' ? 1 : .75; ctx.beginPath();
    let firstRem = true;
    for (let i = 1; i <= n; i += every) { const r = averages(orbit, i).remainder; if (firstRem) { ctx.moveTo(X(orbit.t[i]), Y(r)); firstRem = false; } else ctx.lineTo(X(orbit.t[i]), Y(r)); }
    ctx.stroke(); ctx.globalAlpha = 1;
    // the limit
    ctx.strokeStyle = K[3]; ctx.lineWidth = lit === 'lim' ? 3 : 1.6; ctx.setLineDash([6, 5]);
    ctx.beginPath(); ctx.moveTo(box.l, Y(L)); ctx.lineTo(box.r, Y(L)); ctx.stroke(); ctx.setLineDash([]);
    // running means, thick
    for (const [key, colour, dash] of [['twoK', K[0], []], ['kV', K[2], [7, 4]]]) {
      ctx.strokeStyle = colour; ctx.lineWidth = lit === (key === 'twoK' ? 'K' : 'V') ? 4.2 : 2.8; ctx.setLineDash(dash); ctx.beginPath();
      let first = true;
      for (let i = 1; i <= n; i += every) { const a = averages(orbit, i)[key]; if (first) { ctx.moveTo(X(orbit.t[i]), Y(a)); first = false; } else ctx.lineTo(X(orbit.t[i]), Y(a)); }
      ctx.stroke(); ctx.setLineDash([]);
    }
    ctx.restore();
    const tight = w < 390, sz = tight ? 10.5 : 12;
    label(ctx, '— mean of 2K', box.l, 16, {colour: K[0], size: sz, weight: 500});
    label(ctx, '- - mean of kV', tight ? (box.l + box.r) / 2 - 4 : box.l + 100, 16, {align: tight ? 'center' : 'left', colour: K[2], size: sz, weight: 500});
    label(ctx, tight ? '- - limit' : '- - limit 2kE/(k + 2)', tight ? box.r : box.l + 200, 16, {align: tight ? 'right' : 'left', colour: K[3], size: sz, weight: 500});
    if (w >= 490) label(ctx, '— (r·p)/t', box.r, 16, {align: 'right', colour: K[1], size: sz, weight: lit === 'rem' ? 700 : 500});
    else label(ctx, '— (r·p)/t', box.r - 6, box.b - 5, {align: 'right', colour: K[1], size: 10.5, weight: lit === 'rem' ? 700 : 500});
  });
  const redraw = () => { plane.redraw(); graph.redraw(); };

  const outs = readout(el, [['K', 'Mean of 2<i class="k1">K</i>'], ['V', 'Mean of <i class="k2">k</i><i class="k3">V</i>'], ['lim', 'Limit 2<i class="k2">k</i><i>E</i>/(<i class="k2">k</i> + 2)'], ['rem', 'Remainder (<b class="k2">r</b>·<b class="k2">p</b>)/<i>t</i>']]);
  const report = () => {
    const a = averages(orbit, sampleAt(orbit, state.t));
    outs.K.textContent = Number.isNaN(a.twoK) ? '—' : a.twoK.toFixed(3);
    outs.V.textContent = Number.isNaN(a.kV) ? '—' : a.kV.toFixed(3);
    outs.lim.textContent = limit().toFixed(3);
    outs.rem.textContent = Number.isNaN(a.remainder) ? '—' : minus(a.remainder.toFixed(3));
  };
  const run = animate(el, dt => {
    state.t = dt > 100 ? ORBIT.tMax : Math.min(ORBIT.tMax, state.t + dt * ORBIT.tMax / PLAY);
    report(); redraw();
    return state.t < ORBIT.tMax;
  });
  const restart = () => { orbit = virialOrbit(state.k, state.speed); state.t = 0; report(); redraw(); run.start(); };
  el.addEventListener('onscreen', () => { if (state.t < ORBIT.tMax) run.start(); });

  const controls = el.querySelector('.fig-controls');
  const picks = choice(controls, [[-1, 'k = −1, gravity'], [1, '1'], [2, '2, spring']], state.k, v => { state.k = Number(v); restart(); }, 'Exponent k of the potential');
  const ss = slider(controls, {label: 'Start speed <i class="k2">s</i>, × circular speed', min: .5, max: 1.2, step: .05, value: state.speed, format: v => v.toFixed(2),
    oninput: v => { state.speed = v; orbit = virialOrbit(state.k, state.speed); state.t = ORBIT.tMax; report(); redraw(); }});
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ Run again'});
  again.addEventListener('click', restart); controls.append(again);
  report();

  return {
    set(o) {
      if (o.k !== undefined) { state.k = o.k; picks.select(o.k); }
      if (o.speed !== undefined) { state.speed = o.speed; ss.setValue(o.speed); }
      restart();
    },
    highlight(key) { state.lit = key; redraw(); }
  };
}
