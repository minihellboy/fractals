// "Shrink a concert hall": what the air does. The attenuation coefficient m of air against the frequency, both on
// logarithmic axes (ISO 9613-1, engine-hall.mjs). The model needs the hall's curve moved by the factor 1/s to the
// right and by 1/s upward: a shift along a line of slope 1, at 45°. The air in the model gives what its curve gives.
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, RED, SERIF} from '../../article.mjs';
import {absorption, classical, HALL_AIR, DRY_AIR, BANDS} from '../engine-hall.mjs';

const lg = Math.log10, X0 = 2, X1 = 5.4, Y0 = -4, Y1 = 1.3;
const hz = f => f >= 1000 ? `${+(f / 1000).toFixed(1)} kHz` : `${Math.round(f)} Hz`;
const perMetre = m => m >= .1 ? m.toFixed(2) : m.toPrecision(2);
const AIRS = {room: f => absorption(f, HALL_AIR), dry: f => absorption(f, DRY_AIR), still: f => classical(f)};

export function build(el, {n = 10, band = 4, air = 'room'} = {}) {
  const state = {n, band, air, grow: 1, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const values = () => {
    const f = BANDS[state.band], m = absorption(f, HALL_AIR), fm = f * state.n;
    return {f, m, fm, need: m * state.n, have: AIRS[state.air](fm)};
  };

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 50, r: w - 12, t: 12, b: h - 34}, {X, Y} = axes(ctx, box, {x0: X0, x1: X1, y0: Y0, y1: Y1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    for (let e = 2; e <= 5; e++) { ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(X(e), box.t); ctx.lineTo(X(e), box.b); ctx.stroke(); label(ctx, ['100 Hz', '1 kHz', '10 kHz', '100 kHz'][e - 2], X(e), box.b + 15, {align: 'center'}); }
    for (let e = -4; e <= 1; e++) { ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(box.l, Y(e)); ctx.lineTo(box.r, Y(e)); ctx.stroke(); label(ctx, `10${['⁻⁴', '⁻³', '⁻²', '⁻¹', '⁰', '¹'][e + 4]}`, box.l - 6, Y(e) + 4, {align: 'right'}); }
    label(ctx, 'frequency →', box.r, box.b + 29, {align: 'right'});
    label(ctx, 'm, dB per metre', box.l + 6, box.t + 14, {colour: K[0], font: SERIF, size: 14});
    const curve = (fn, colour, width, dash = []) => {
      ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath();
      for (let i = 0; i <= 160; i++) { const x = X0 + (X1 - X0) * i / 160, y = lg(fn(10 ** x)); i ? ctx.lineTo(X(x), Y(y)) : ctx.moveTo(X(x), Y(y)); }
      ctx.stroke(); ctx.restore();
    };
    const sel = a => state.air === a;
    curve(AIRS.still, sel('still') ? INK : MUTED, sel('still') ? 2 : 1, [5, 4]);
    curve(AIRS.dry, sel('dry') ? INK : MUTED, sel('dry') ? 2.2 : 1.1);
    curve(AIRS.room, K[0], (sel('room') ? 2.6 : 1.8) + (state.lit === 'm' ? 1.4 : 0));
    curve(f => absorption(f / state.n, HALL_AIR) * state.n, K[3], state.lit === 'need' ? 3 : 2, [7, 5]);
    // labels on the curves
    label(ctx, 'room air, 50 %', X(2.55) - 6, Y(lg(AIRS.room(10 ** 2.55))) - 8, {align: 'right', colour: K[0]});
    label(ctx, 'dried air, 2 %', X(3.2), Y(lg(AIRS.dry(10 ** 3.2))) - 8, {align: 'center', colour: sel('dry') ? INK : MUTED});
    label(ctx, 'no relaxation, ∝ f²', X(3.25) + 6, Y(lg(AIRS.still(10 ** 3.25))) + 14, {colour: sel('still') ? INK : MUTED});
    // the 45° shift from the hall to what the model needs, and what the model's air gives
    const v = values(), g = state.grow, x0 = lg(v.f), y0 = lg(v.m), x1 = x0 + g * lg(state.n), y1 = y0 + g * lg(state.n);
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'slope' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(X(x0), Y(y0)); ctx.lineTo(X(x1), Y(y1)); ctx.stroke();
    if (g > .3) { const a = Math.atan2(Y(y1) - Y(y0), X(x1) - X(x0)); ctx.fillStyle = K[2]; ctx.beginPath(); ctx.moveTo(X(x1), Y(y1)); ctx.lineTo(X(x1) - 10 * Math.cos(a - .4), Y(y1) - 10 * Math.sin(a - .4)); ctx.lineTo(X(x1) - 10 * Math.cos(a + .4), Y(y1) - 10 * Math.sin(a + .4)); ctx.fill(); }
    if (g >= 1) label(ctx, `× 1/s right, × 1/s up`, (X(x0) + X(x1)) / 2 + 14, (Y(y0) + Y(y1)) / 2 + 30, {colour: K[2], size: 11.5});
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(X(x0), Y(y0), 5, 0, 7); ctx.fill();
    label(ctx, 'hall', X(x0), Y(y0) + 18, {align: 'center', colour: K[0]});
    if (g >= 1) {
      const yh = lg(v.have);
      if (Math.abs(yh - y1) > .01) { ctx.strokeStyle = RED; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(X(x1), Y(y1)); ctx.lineTo(X(x1), Y(yh)); ctx.stroke(); }
      ctx.strokeStyle = K[3]; ctx.lineWidth = 2.2; ctx.beginPath(); ctx.arc(X(x1), Y(y1), 6.5, 0, 7); ctx.stroke();
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(X(x1), Y(yh), 4, 0, 7); ctx.fill();
      const rightSide = X(x1) > box.r - 96;
      const lx = rightSide ? X(x1) - 10 : X(x1) + 10, align = rightSide ? 'right' : 'left';
      label(ctx, 'model needs', lx, Y(y1) + 4, {align, colour: K[3]});
      label(ctx, 'model has', lx, Y(yh) + (yh > y1 ? -4 : 14), {align, colour: INK});
    }
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? .9 : .7, draw);
  fig.canvas.setAttribute('role', 'img');
  fig.canvas.setAttribute('aria-label', 'The absorption of sound by air against the frequency, on logarithmic axes, with the shift that the model needs.');

  const controls = el.querySelector('.fig-controls');
  let outs;
  const report = () => {
    const v = values(), ratio = v.have / v.need;
    outs.need.textContent = `${perMetre(v.need)} dB/m at ${hz(v.fm)}`;
    outs.have.textContent = `${perMetre(v.have)} dB/m`;
    outs.ratio.textContent = `× ${ratio.toFixed(2)}`;
    const tag = outs.ratio.previousSibling;
    if (tag) tag.textContent = ratio > 1.02 ? 'Too much' : ratio < .98 ? 'Too little' : 'Match';
  };
  const redo = () => { report(); fig.redraw(); };
  const ns = slider(controls, {label: 'Scale <i class="k2">s</i> = 1 :', min: 2, max: 50, step: 1, value: state.n, format: v => String(v), oninput: v => { state.n = v; redo(); }});
  const fs = slider(controls, {label: 'Frequency in the hall, <i>f</i>', min: 0, max: BANDS.length - 1, step: 1, value: state.band, format: v => hz(BANDS[v]), oninput: v => { state.band = v; redo(); }});
  const picks = choice(controls, [['room', 'room air'], ['dry', 'dried air'], ['still', 'no relaxation']], state.air, v => { state.air = v; redo(); }, 'Air in the model');
  outs = readout(el, [['need', 'Model needs <i class="k4">m</i>′'], ['have', 'Its air gives'], ['ratio', 'Too much']]);
  report();
  el.insertAdjacentHTML('beforeend', `<figcaption><b class="k1">Blue</b>: room air at 20 °C. Grey: dried air; dashed: no relaxation. <span class="k4">Purple</span>: what the model needs, the blue curve moved along the <span class="k3">green</span> arrow. <span class="hall-bad">Red</span>: the difference.</figcaption>`);

  let played = false;
  animate(el, dt => {
    if (played) return false;
    state.grow = dt > 100 ? 1 : Math.min(1, (state.grow >= 1 ? 0 : state.grow) + dt / 1.3);
    fig.redraw();
    if (state.grow >= 1) { played = true; return false; }
    return true;
  });

  return {
    set(o) {
      played = true; state.grow = 1;
      if (o.n !== undefined) { state.n = o.n; ns.setValue(o.n); }
      if (o.f !== undefined) { state.band = BANDS.indexOf(o.f); fs.setValue(state.band); }
      if (o.air !== undefined) { state.air = o.air; picks.select(o.air); }
      redo();
    },
    highlight(key) { state.lit = key; fig.redraw(); },
  };
}
