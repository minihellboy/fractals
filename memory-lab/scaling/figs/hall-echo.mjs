// "Shrink a concert hall": the echograms of the hall and of the model on one time axis. Each bar is one echo:
// its position is its arrival time, its height its level in decibels. The model's bars are drawn at k times their
// own time t′. At k = 1/s they stand under the hall's bars.
//   mode 'time': sliders for the scale and for the stretch k; the model's air absorbs exactly what it should.
//   mode 'air':  the stretch is 1/s; buttons choose the air of the model; a slider for the scale.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, RED, SERIF} from '../../article.mjs';
import {compare, T_MAX} from '../engine-hall.mjs';

const DB_MIN = -40, F = 2000;
const minus = s => String(s).replace(/-/g, '−');
const msT = (t, d = 1) => `${(t * 1000).toFixed(d)} ms`;

export function build(el, {mode = 'time', n = 10, air = 'room'} = {}) {
  const timeMode = mode === 'time';
  const state = {n, air: timeMode ? 'ideal' : air, u: timeMode ? 0 : 1, lit: null};     // stretch k = n^u
  let result = compare({n: state.n, f: F, air: state.air});
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const stretch = () => state.n ** state.u;
  const narrow = el.clientWidth < 560;

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const L = 44, R = 14, rowH = (h - 96) / 2, top1 = 22, top2 = top1 + rowH + 52;
    const X = t => L + t / T_MAX * (w - L - R), k = stretch(), {hall, model} = result;
    const Y = (top, db) => top + Math.max(DB_MIN, Math.min(0, db)) / DB_MIN * rowH;
    const frame = (top, title, colour) => {
      label(ctx, title, L, top - 8, {colour, weight: 500, size: 12.5});
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(L, top); ctx.lineTo(L, top + rowH); ctx.lineTo(w - R, top + rowH); ctx.stroke();
      for (const db of [0, -20, -40]) label(ctx, `${minus(db)} dB`, L - 5, Y(top, db) + 4, {align: 'right', size: 10.5});
    };
    // the hall
    frame(top1, narrow ? 'Hall: level against time t' : 'Hall: level of each echo against its time t', INK);
    for (let q = 0; q <= 4; q++) label(ctx, q ? `${q * 100} ms` : '0', X(q * .1), top1 + rowH + 15, {align: q === 4 ? 'right' : 'center', colour: state.lit === 't' ? K[0] : MUTED});
    ctx.strokeStyle = K[0]; ctx.lineWidth = 1.8;
    for (const a of hall.arrivals) { ctx.beginPath(); ctx.moveTo(X(a.t), top1 + rowH); ctx.lineTo(X(a.t), Y(top1, a.level)); ctx.stroke(); }
    // the model, at k times its own time
    frame(top2, narrow ? `Model 1 : ${state.n}: t′ × ${k.toFixed(k < 10 ? 2 : 1)}` : `Model 1 : ${state.n}: its time t′, stretched × ${k.toFixed(k < 10 ? 2 : 1)}`, K[1]);
    const aligned = Math.abs(k * result.s - 1) < 1e-6;
    // its own time on the axis: ticks at round values of t′
    const step = [.001, .002, .005, .01, .02, .05, .1].find(v => v * k / T_MAX * (w - L - R) > 70) || .1;
    for (let v = 0; v * k <= T_MAX + 1e-9; v += step) label(ctx, v ? `${+(v * 1000).toFixed(1)} ms` : '0', X(v * k), top2 + rowH + 15, {align: (v + step) * k > T_MAX + 1e-9 && X(v * k) > w - R - 30 ? 'right' : 'center', colour: state.lit === 'k' || state.lit === 's' ? K[1] : MUTED});
    model.arrivals.forEach((a, i) => {
      const x = X(a.t * k);
      if (x > w - R + 1) return;
      if (aligned) {                                     // the hall's level as the target, and the gap in red
        const target = hall.arrivals[i].level;
        if (Math.abs(target - a.level) > .3) { ctx.strokeStyle = RED; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(x, Y(top2, target)); ctx.lineTo(x, Y(top2, a.level)); ctx.stroke(); }
        ctx.strokeStyle = K[3]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(x - 4, Y(top2, target)); ctx.lineTo(x + 4, Y(top2, target)); ctx.stroke();
      }
      ctx.strokeStyle = K[0]; ctx.lineWidth = 1.8; ctx.beginPath(); ctx.moveTo(x, top2 + rowH); ctx.lineTo(x, Y(top2, a.level)); ctx.stroke();
    });
    if (aligned) label(ctx, narrow ? 'k = 1/s' : `k = 1/s = ${state.n}: same times`, w - R, top2 - 8, {align: 'right', colour: K[1], font: SERIF, size: 14});
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), narrow ? .95 : .52, draw);
  fig.canvas.setAttribute('role', 'img');
  fig.canvas.setAttribute('aria-label', 'Two echograms on one time axis: the hall above, the model below.');

  const controls = el.querySelector('.fig-controls');
  let outs, us = null, picks = null;
  const report = () => {
    const {hall, model} = result, last = hall.arrivals.length - 1;
    if (timeMode) {
      outs.model.textContent = `${msT(model.arrivals[last].t, 1)} × ${stretch().toFixed(stretch() < 10 ? 2 : 1)} = ${msT(model.arrivals[last].t * stretch(), 0)}`;
      outs.hall.textContent = msT(hall.arrivals[last].t, 0);
    } else {
      const gap = Math.round((model.arrivals[last].level - hall.arrivals[last].level) * 10) / 10 || 0;
      outs.gap.textContent = `${minus(gap.toFixed(1))} dB`;
      outs.loss.textContent = `${hall.arrivals[last].air.toFixed(2)} dB · ${model.arrivals[last].air.toFixed(2)} dB`;
    }
  };
  const update = () => { result = compare({n: state.n, f: F, air: state.air}); report(); fig.redraw(); };
  const ns = slider(controls, {label: 'Scale <i class="k2">s</i> = 1 :', min: 2, max: 50, step: 1, value: state.n, format: v => String(v), oninput: v => { state.n = v; update(); }});
  if (timeMode) {
    us = slider(controls, {label: 'Stretch the model\'s time, × <i class="k2">k</i>', min: 0, max: 1, step: 'any', value: state.u, play: 3,
      format: v => `${(state.n ** v).toFixed(state.n ** v < 10 ? 2 : 1)}`, oninput: v => { state.u = v; report(); fig.redraw(); }});
    ns.addEventListener('input', () => us.setValue(state.u));
    outs = readout(el, [['model', 'Model\'s last echo, <i>t</i>′ × <i class="k2">k</i>'], ['hall', 'Hall\'s last echo']]);
    el.insertAdjacentHTML('beforeend', `<figcaption><b class="k1">Blue</b> bars: the echoes. The model's bars stand at <i class="k2">k</i> times their own time. At <i class="k2">k</i> = 1/<i class="k2">s</i>, <span class="k4">purple</span> ticks mark the hall's levels.</figcaption>`);
  } else {
    picks = choice(controls, [['room', 'room air, 50 %'], ['dry', 'dried air, 2 %'], ['ideal', 'corrected']], state.air, v => { state.air = v; update(); }, 'Air in the model');
    outs = readout(el, [['gap', 'Last echo, model − hall'], ['loss', 'Taken by the air on its path, hall · model']]);
    el.insertAdjacentHTML('beforeend', `<figcaption>At 2 kHz in the hall, with the model's time stretched by 1/<i class="k2">s</i>. <span class="k4">Purple</span> ticks: the hall's levels, which the model should reach. <span class="hall-bad">Red</span>: how far the model falls short.</figcaption>`);
  }
  report();

  // the first time on the screen: stretch the model's time from 1 to 1/s
  let played = !timeMode;
  animate(el, dt => {
    if (played) return false;
    state.u = dt > 100 ? 1 : Math.min(1, state.u + dt / 2.4);
    us.setValue(state.u); report(); fig.redraw();
    if (state.u >= 1) { played = true; return false; }
    return true;
  });

  return {
    set(o) {
      played = true;
      if (o.n !== undefined) { state.n = o.n; ns.setValue(o.n); }
      if (o.k !== undefined && us) { state.u = Math.log(o.k) / Math.log(state.n); us.setValue(state.u); }
      if (o.air !== undefined && picks) { state.air = o.air; picks.select(o.air); }
      update();
    },
    highlight(key) { state.lit = key; fig.redraw(); },
  };
}
