// "Shrink a concert hall": how the program finds the echoes. The hall in plan, with its mirror copies around it.
// Each copy holds an image source. A reflected front in the hall is a circle of radius c·t around an image;
// the echo reaches the listener when that circle does, after the time d/c, d = the distance from image to listener.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, FAINT, PAPER, SERIF} from '../../article.mjs';
import {HALL, paths, foldedPath, soundSpeed} from '../engine-hall.mjs';

const T_END = .2;                                   // seconds shown
const ms = t => `${(t * 1000).toFixed(1)} ms`;

export function build(el, {order = 1, t = .1} = {}) {
  const c = soundSpeed();
  // the images in the 3 × 3 block of rooms around the hall: |i|, |j| ≤ 1
  const all = paths(1e3).filter(p => Math.abs(p.i) <= 1 && Math.abs(p.j) <= 1);
  const state = {order, t, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const shown = () => all.filter(p => p.bounces <= state.order);

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const pad = 6, k = Math.min((w - 2 * pad) / (3 * HALL.Lx), (h - 2 * pad) / (3 * HALL.Ly));
    const ox = (w - 3 * HALL.Lx * k) / 2 + HALL.Lx * k, oy = (h - 3 * HALL.Ly * k) / 2 + HALL.Ly * k;
    const X = x => ox + x * k, Y = y => oy + y * k, r = c * state.t, list = shown();
    // the mirror copies of the room
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let i = -1; i <= 1; i++) for (let j = -1; j <= 1; j++) ctx.strokeRect(X(i * HALL.Lx), Y(j * HALL.Ly), HALL.Lx * k, HALL.Ly * k);
    ctx.fillStyle = PAPER; ctx.fillRect(X(0), Y(0), HALL.Lx * k, HALL.Ly * k);
    // the fronts: faint everywhere, strong inside the hall
    for (const p of list) {
      ctx.strokeStyle = FAINT; ctx.lineWidth = 1.2; ctx.beginPath(); ctx.arc(X(p.x), Y(p.y), r * k, 0, 7); ctx.stroke();
    }
    ctx.save(); ctx.beginPath(); ctx.rect(X(0), Y(0), HALL.Lx * k, HALL.Ly * k); ctx.clip();
    for (const p of list) {
      ctx.strokeStyle = K[0]; ctx.globalAlpha = .8 ** p.bounces; ctx.lineWidth = state.lit === 't' ? 3 : 2;
      ctx.beginPath(); ctx.arc(X(p.x), Y(p.y), r * k, 0, 7); ctx.stroke();
    }
    ctx.globalAlpha = 1;
    // the paths that have arrived, folded into the hall
    for (const p of list) if (p.d <= r) {
      const pts = foldedPath(p);
      ctx.strokeStyle = INK; ctx.lineWidth = state.lit === 'd' ? 2.2 : 1.2;
      ctx.beginPath(); pts.forEach(([x, y], q) => q ? ctx.lineTo(X(x), Y(y)) : ctx.moveTo(X(x), Y(y))); ctx.stroke();
    }
    ctx.restore();
    // the straight lines from the images, outside the hall
    for (const p of list) if (p.d <= r && p.bounces) {
      ctx.strokeStyle = MUTED; ctx.setLineDash([4, 4]); ctx.lineWidth = state.lit === 'd' ? 2 : 1;
      ctx.beginPath(); ctx.moveTo(X(p.x), Y(p.y)); ctx.lineTo(X(HALL.listener[0]), Y(HALL.listener[1])); ctx.stroke(); ctx.setLineDash([]);
    }
    ctx.strokeStyle = INK; ctx.lineWidth = 2; ctx.strokeRect(X(0), Y(0), HALL.Lx * k, HALL.Ly * k);
    // the source and its images, and the listener
    for (const p of list) {
      ctx.beginPath(); ctx.arc(X(p.x), Y(p.y), 4.5, 0, 7);
      if (p.bounces) { ctx.fillStyle = PAPER; ctx.fill(); ctx.strokeStyle = INK; ctx.lineWidth = 1.5; ctx.stroke(); } else { ctx.fillStyle = INK; ctx.fill(); }
    }
    const [lx, ly] = HALL.listener;
    ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(X(lx), Y(ly), 5.5, 0, 7); ctx.fill(); ctx.stroke();
    label(ctx, 'source', X(HALL.source[0]), Y(HALL.source[1]) + 17, {align: 'center', colour: INK});
    label(ctx, 'listener', X(lx), Y(ly) - 11, {align: 'center', colour: INK});
    label(ctx, 'hall', X(HALL.Lx) - 6, Y(0) + 15, {align: 'right', colour: INK, weight: 500});
    label(ctx, 'mirror copies of the hall', X(-HALL.Lx) + 6, Y(-HALL.Ly) + 15, {colour: MUTED});
    label(ctx, `t = ${ms(state.t)}`, X(2 * HALL.Lx) - 6, Y(2 * HALL.Ly) - 8, {align: 'right', colour: K[0], font: SERIF, size: 15});
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), 2 / 3, draw);
  fig.canvas.setAttribute('role', 'img');
  fig.canvas.setAttribute('aria-label', 'The hall in plan with its eight mirror copies, the image sources in them, and the fronts of one pulse.');

  const controls = el.querySelector('.fig-controls');
  let outs;
  const report = () => {
    const list = shown(), done = list.filter(p => p.d <= c * state.t), last = done.at(-1);
    outs.got.textContent = `${done.length} of ${list.length}`;
    outs.last.textContent = last ? `d = ${last.d.toFixed(1)} m, at d/c = ${ms(last.d / c)}` : 'none yet';
  };
  const ts = slider(controls, {label: 'Time after the pulse, <i class="k1">t</i>', min: 0, max: T_END * 1000, step: .5, value: state.t * 1000, format: v => `${v.toFixed(1)} ms`, play: 7,
    oninput: v => { played = true; state.t = v / 1000; report(); fig.redraw(); }});
  const picks = choice(controls, [[0, 'direct'], [1, '+ 1 wall'], [2, '+ 2 walls']], state.order, v => { state.order = Number(v); report(); fig.redraw(); }, 'Images shown');
  outs = readout(el, [['got', 'Echoes that have reached the listener'], ['last', 'Latest:']]);
  report();
  el.insertAdjacentHTML('beforeend', `<figcaption>Filled dot: the source. Open dots: its mirror images. <b class="k1">Blue</b>: the fronts of one pulse in the hall. Black: the paths of the echoes that have arrived; dashed: the same paths, unfolded.</figcaption>`);

  // at first sight: run the time from 0 to the chosen moment once
  let played = false;
  const run = animate(el, dt => {
    if (played) return false;
    if (dt > 100) { played = true; return false; }
    state.t = Math.min(t, (state.anim = (state.anim || 0) + dt * .045));
    ts.setValue(state.t * 1000); report(); fig.redraw();
    if (state.t >= t) { played = true; return false; }
    return true;
  });

  return {
    set(o) {
      played = true;
      if (o.t !== undefined) { state.t = o.t; ts.setValue(o.t * 1000); }
      if (o.order !== undefined) { state.order = o.order; picks.select(o.order); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); },
  };
}
