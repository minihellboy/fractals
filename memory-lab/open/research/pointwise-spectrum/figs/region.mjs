// One value limits the others. The spectrum has the value v at θ0 (the point; drag it). The shaded region holds the
// values that the two rules still allow at every other θ. Rule 1 draws one edge, rule 2 the other. A click beside the
// point moves the reading line, which gives the allowed values at one θ. The pictures use the plane: d = 2.
import {canvasIn, slider, readout, axes, label, K, INK, LINE, PAPER, SERIF} from '../../../../article.mjs';
import {lowerEnvelope, upperEnvelope} from '../engine.mjs';

const D = 2, clamp = (x, a, b) => Math.min(b, Math.max(a, x));

export function build(el, {t0 = .5, v = 1, probe = .6} = {}) {
  const state = {t0, v, probe, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  let A = null;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const B = {l: 40, r: w - 14, t: 30, b: h - 34}, lo = t => lowerEnvelope(D, state.t0, state.v, t), hi = t => upperEnvelope(D, state.t0, state.v, t);
    A = axes(ctx, B, {x0: 0, x1: 1, y0: 0, y1: 2.14});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.beginPath(); for (const y of [1, 2]) { ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); } ctx.stroke();
    for (const y of [0, 1, 2]) label(ctx, y === 2 ? '2 = d' : String(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    for (const x of [0, .25, .5, .75, 1]) label(ctx, String(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'θ', B.r - 4, B.b - 8, {align: 'right', font: SERIF, size: 15, colour: INK});
    const ts = []; for (let i = 1; i <= 398; i++) ts.push(i / 400);
    // the values that remain possible
    ctx.fillStyle = 'rgba(32, 38, 42, .1)'; ctx.beginPath();
    ts.forEach((t, i) => i ? ctx.lineTo(A.X(t), A.Y(hi(t))) : ctx.moveTo(A.X(t), A.Y(hi(t))));
    for (let i = ts.length - 1; i >= 0; i--) ctx.lineTo(A.X(ts[i]), A.Y(lo(ts[i])));
    ctx.closePath(); ctx.fill();
    // the two edges: rule 1 keeps (1 - θ) φ(θ) at its value, rule 2 keeps (d - (1 - θ) φ(θ)) / θ at its value
    const g = (1 - state.t0) * state.v, curve = (f, colour, lit) => {
      ctx.strokeStyle = colour; ctx.lineWidth = lit ? 3.8 : 2.2; ctx.beginPath(); let pen = false;
      for (const t of ts) { const y = f(t); if (y < -1e-9 || y > D + 1e-9) { pen = false; continue; } pen ? ctx.lineTo(A.X(t), A.Y(y)) : ctx.moveTo(A.X(t), A.Y(y)); pen = true; }
      ctx.stroke();
    };
    curve(t => g / (1 - t), K[0], state.lit === 'r1');
    curve(t => (D - t * (D - g) / state.t0) / (1 - t), K[1], state.lit === 'r2');
    // the reading line
    const p = state.probe, a = lo(p), b = hi(p);
    ctx.strokeStyle = K[3]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(A.X(p), A.Y(a)); ctx.lineTo(A.X(p), A.Y(b));
    for (const y of [a, b]) { ctx.moveTo(A.X(p) - 6, A.Y(y)); ctx.lineTo(A.X(p) + 6, A.Y(y)); } ctx.stroke();
    ctx.setLineDash([2, 4]); ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(A.X(p), B.b); ctx.lineTo(A.X(p), A.Y(a)); ctx.stroke(); ctx.setLineDash([]);
    // the point
    ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = state.lit === 'v' ? 4 : 2.4; ctx.beginPath(); ctx.arc(A.X(state.t0), A.Y(state.v), 6.5, 0, 7); ctx.fill(); ctx.stroke();
    const compact = w < 480;
    label(ctx, compact ? 'rule 1' : 'edge of rule 1', B.l + 2, 17, {colour: K[0], size: 12, weight: '500'});
    label(ctx, compact ? 'rule 2' : 'edge of rule 2', B.l + (compact ? 60 : 120), 17, {colour: K[1], size: 12, weight: '500'});
    label(ctx, compact ? 'possible' : 'grey: the values that are possible', B.r, 17, {align: 'right', size: 12});
  });

  const outs = readout(el, [['range', '']]);
  outs.range.classList.add('k4');
  const report = () => {
    const a = lowerEnvelope(D, state.t0, state.v, state.probe), b = upperEnvelope(D, state.t0, state.v, state.probe), at = `At <i>θ</i> = ${state.probe.toFixed(2)} `;
    outs.range.innerHTML = b - a < .005 ? `${at}the value must be ${a.toFixed(2)}` : `${at}the value lies between ${a.toFixed(2)} and ${b.toFixed(2)}`;
  };
  const change = () => { report(); fig.redraw(); };
  const controls = el.querySelector('.fig-controls');
  const s0 = slider(controls, {label: 'The parameter <i>θ</i><sub>0</sub>', min: .05, max: .95, step: .01, value: state.t0, format: x => x.toFixed(2), oninput: x => { state.t0 = x; change(); }});
  const sv = slider(controls, {label: 'The value <i>v</i> there', min: 0, max: D, step: .01, value: state.v, format: x => x.toFixed(2), oninput: x => { state.v = x; change(); }});

  // a hand on the picture: near the point it moves the point, elsewhere it moves the reading line
  const canvas = fig.canvas; let drag = null;
  canvas.style.cursor = 'crosshair';
  const at = e => { const r = canvas.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
  const move = e => {
    const [x, y] = at(e);
    if (drag === 'point') { state.t0 = clamp(Math.round(A.invX(x) * 100) / 100, .05, .95); state.v = clamp(Math.round(A.invY(y) * 100) / 100, 0, D); s0.setValue(state.t0); sv.setValue(state.v); }
    else state.probe = clamp(Math.round(A.invX(x) * 100) / 100, .02, .98);
    change();
  };
  canvas.addEventListener('pointerdown', e => {
    const [x, y] = at(e);
    drag = Math.hypot(x - A.X(state.t0), y - A.Y(state.v)) < 26 ? 'point' : 'probe';
    canvas.setPointerCapture(e.pointerId); move(e);
  });
  canvas.addEventListener('pointermove', e => { if (drag) move(e); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { drag = null; });
  report();
  return {
    set(o) {
      for (const key of ['t0', 'v', 'probe']) if (o[key] !== undefined) state[key] = o[key];
      s0.setValue(state.t0); sv.setValue(state.v); change();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
