// "Shrink a concert hall": the hall and its model side by side, drawn at the same size on the screen, with the
// sound pressure of one short tone burst (a sum over image sources, engine-hall.mjs). The model's clock runs at
// s times the hall's. With the frequency scaled, f′ = f/s, the two pictures are the same at every moment;
// without it the model holds far fewer wavelengths, and its picture is a different one.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, PAPER, SANS, SERIF} from '../../article.mjs';
import {HALL, field, imageList, soundSpeed, wavelengths} from '../engine-hall.mjs';

const F_HALL = 125, T_FROM = .012, T_TO = .12, RATE = .02;   // hall frequency (Hz), hall seconds shown, hall seconds per second
const GW = 150, GH = 100;                                       // grid of the pressure picture, per room
const hz = f => f >= 1000 ? `${+(f / 1000).toFixed(2)} kHz` : `${Math.round(f)} Hz`;
const metres = x => x >= 1 ? `${+x.toFixed(2)} m` : `${+(x * 100).toFixed(1)} cm`;
const ms = (t, d) => `${(t * 1000).toFixed(d)} ms`;
const hex = c => [1, 3, 5].map(i => parseInt(c.slice(i, i + 2), 16));
const BLUE = hex(K[0]), GREY = hex(MUTED), BACK = hex(PAPER);

export function build(el, {n = 10, scaleF = true} = {}) {
  const state = {n, scaleF, t: .046, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const stacked = el.clientWidth < 560;
  const c = soundSpeed();
  let images = {hall: imageList(1), model: imageList(1 / state.n)};

  // the pressure picture of one room, on a small grid, then drawn enlarged
  const grid = document.createElement('canvas'); grid.width = GW; grid.height = GH;
  const gctx = grid.getContext('2d'), pixels = gctx.createImageData(GW, GH);
  const paint = (scale, f, t, list) => {
    const d = pixels.data, Lx = HALL.Lx * scale, Ly = HALL.Ly * scale;
    for (let j = 0; j < GH; j++) for (let i = 0; i < GW; i++) {
      const p = field((i + .5) / GW * Lx, (j + .5) / GH * Ly, t, {scale, f, images: list, c, cut: 3});
      const a = Math.min(1, Math.abs(p) * 1.7), col = p > 0 ? BLUE : GREY, k = 4 * (j * GW + i);
      for (let q = 0; q < 3; q++) d[k + q] = Math.round(BACK[q] + (col[q] - BACK[q]) * a * (p > 0 ? 1 : .55));
      d[k + 3] = 255;
    }
    gctx.putImageData(pixels, 0, 0);
  };

  const draw = (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const s = 1 / state.n, fm = state.scaleF ? F_HALL / s : F_HALL;
    const head = 22, foot = 26, gap = stacked ? 0 : Math.max(24, w * .04);
    const ph = Math.min((stacked ? w - 2 : (w - gap) / 2) * HALL.Ly / HALL.Lx, stacked ? (h - 2 * head - 2 * foot) / 2 : h - head - foot), pw = ph * HALL.Lx / HALL.Ly + 1;
    const rooms = [
      {x: stacked ? 1 : (w - 2 * pw - gap) / 2, y: head, scale: 1, f: F_HALL, t: state.t, list: images.hall, title: `Hall · ${HALL.Lx} m × ${HALL.Ly} m`, clock: `t = ${ms(state.t, 0)}`},
      {x: stacked ? 1 : (w + gap) / 2, y: stacked ? head * 2 + ph + foot : head, scale: s, f: fm, t: s * state.t, list: images.model,
        title: `Model 1 : ${state.n} · ${metres(HALL.Lx * s)} × ${metres(HALL.Ly * s)}`, clock: `t′ = ${ms(s * state.t, state.n >= 10 ? 2 : 1)}`}];
    for (const r of rooms) {
      paint(r.scale, r.f, r.t, r.list);
      ctx.imageSmoothingEnabled = true; ctx.drawImage(grid, r.x, r.y, pw - 1, ph);
      const model = r.scale !== 1;
      ctx.strokeStyle = model && state.lit === 's' ? K[1] : INK; ctx.lineWidth = model && state.lit === 's' ? 3 : 1.6; ctx.strokeRect(r.x, r.y, pw - 1, ph);
      const X = v => r.x + v / HALL.Lx * (pw - 1), Y = v => r.y + v / HALL.Ly * ph;
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(X(HALL.source[0]), Y(HALL.source[1]), 4, 0, 7); ctx.fill();
      ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = 1.6; ctx.beginPath(); ctx.arc(X(HALL.listener[0]), Y(HALL.listener[1]), 4.5, 0, 7); ctx.fill(); ctx.stroke();
      label(ctx, r.title, r.x, r.y - 8, {colour: model ? K[1] : INK, weight: 500, size: 12.5});
      label(ctx, r.clock, r.x + pw - 1, r.y - 8, {align: 'right', colour: K[0], font: SERIF, size: state.lit === 't' ? 17 : 15, weight: state.lit === 't' ? 600 : ''});
      // a bar of one wavelength, in the units of this room
      const lam = c / r.f / r.scale, px = lam / HALL.Lx * (pw - 1), by = r.y + ph + 15, bar = Math.min(px, pw - 1);
      ctx.strokeStyle = state.lit === 'lambda' ? K[2] : INK; ctx.lineWidth = state.lit === 'lambda' ? 2.4 : 1.2;
      ctx.beginPath(); ctx.moveTo(r.x, by - 4); ctx.lineTo(r.x, by); ctx.lineTo(r.x + bar, by); if (px <= pw - 1) ctx.lineTo(r.x + bar, by - 4); ctx.stroke();
      const text = `one wavelength λ = ${metres(lam * r.scale)}${px > pw - 1 ? ', longer than the room' : ''}`, tx = bar < pw * .6 ? r.x + bar + 8 : r.x + 8;
      ctx.font = `12px ${SANS}`; ctx.fillStyle = PAPER; if (tx === r.x + 8) ctx.fillRect(tx - 3, by - 8, ctx.measureText(text).width + 6, 16);
      label(ctx, text, tx, by + 4, {colour: MUTED});
    }
  };
  const fig = canvasIn(el.querySelector('.fig-canvas'), stacked ? 1.5 : .34, draw);
  fig.canvas.setAttribute('role', 'img');
  fig.canvas.setAttribute('aria-label', 'The plan of the hall and of the model at the same size, with the sound pressure of one short tone: blue where it is above the mean, grey where it is below.');

  const run = animate(el, dt => {
    if (dt > 100) { state.t = .06; fig.redraw(); return false; }        // reduced motion: one still moment
    state.t += dt * RATE; if (state.t > T_TO) state.t = T_FROM;
    fig.redraw(); return true;
  });

  const controls = el.querySelector('.fig-controls');
  let outs;
  const report = () => {
    const s = 1 / state.n, fm = state.scaleF ? F_HALL / s : F_HALL;
    outs.fm.textContent = state.scaleF ? `${hz(fm)} = ${state.n} × 125 Hz` : `${hz(fm)}, not scaled`;
    outs.waves.textContent = `${wavelengths(F_HALL).toFixed(1)} · ${wavelengths(fm, s).toFixed(1)}`;
    outs.clock.textContent = `1/${state.n}`;
  };
  const ns = slider(controls, {label: 'Scale of the model, <i class="k2">s</i> = 1 :', min: 2, max: 50, step: 1, value: state.n, format: v => String(v),
    oninput: v => { state.n = v; images.model = imageList(1 / v); report(); fig.redraw(); }});
  const picks = choice(controls, [['on', 'scale the frequency, <i>f</i>′ = <i>f</i>/<i>s</i>'], ['off', 'keep <i>f</i>′ = <i>f</i>']], state.scaleF ? 'on' : 'off',
    v => { state.scaleF = v === 'on'; report(); fig.redraw(); }, 'Frequency in the model');
  outs = readout(el, [['fm', 'Frequency in the model'], ['waves', 'Room length in wavelengths <i class="k3">L</i>/<i class="k3">λ</i>, hall · model'], ['clock', 'Model clock <i>t</i>′/<i>t</i> =']]);
  report();
  el.insertAdjacentHTML('beforeend', `<figcaption>One short tone of 125 Hz: <b class="k1">blue</b> above the mean pressure, grey below. Dot: source; ring: listener. Both rooms are drawn at one size; the <span class="k2">model's</span> clock shows <i class="k2">s</i> times the hall's time.</figcaption>`);

  return {
    set(o) {
      if (o.n !== undefined) { state.n = o.n; ns.setValue(o.n); images.model = imageList(1 / o.n); }
      if (o.scaleF !== undefined) { state.scaleF = o.scaleF; picks.select(o.scaleF ? 'on' : 'off'); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); },
  };
}
