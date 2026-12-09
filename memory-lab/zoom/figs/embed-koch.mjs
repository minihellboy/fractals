// Chapter 8: The Koch curve as a bi-Lipschitz embedding of ([0, 1], |s − t|^(log 3 / log 4)) into ℝ².
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, PAPER, SERIF} from '../../article.mjs';
import {seededRandom} from '../../engine.mjs';
import {KOCH_EXPONENT, kochPoint} from '../engine.mjs';

const STEPS = 4096;
const CURVE = Array.from({length: STEPS + 1}, (_, k) => kochPoint(k / STEPS));
const CLOUD = (() => {
  const rand = seededRandom(3), out = [];
  while (out.length < 420) {
    const s = rand(), gap = 10 ** (-5 * rand()), t = s + (rand() < .5 ? gap : -gap);
    if (t < 0 || t > 1) continue;
    const a = kochPoint(s), b = kochPoint(t);
    out.push([Math.log10(gap), Math.log10(Math.hypot(a[0] - b[0], a[1] - b[1]))]);
  }
  return out;
})();

export function build(el, {s = 900, t = 2500} = {}) {
  const state = {s, t, grabbed: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  let curveBox = {x: 16, w: 300};
  const fig = canvasIn(el.querySelector('.fig-canvas'), .42, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 16, gap = 26;
    const leftW = Math.floor((w - 2 * pad - gap) * .6);
    const rightX = pad + leftW + gap;
    curveBox = {x: pad, w: leftW};

    // ---- Left: Koch curve & interval rail [0, 1] ----
    const base = Math.round(h * .72), rail = Math.round(h * .86);
    const scale = Math.min(leftW, (base - 24) / .31);
    const ox = pad + (leftW - scale) / 2;
    curveBox = {x: ox, w: scale};
    const screen = ([x, y]) => [ox + x * scale, base - y * scale];

    const lo = Math.min(state.s, state.t), hi = Math.max(state.s, state.t);
    const a = CURVE[state.s], b = CURVE[state.t];
    const trace = (from, to, col, lw) => {
      ctx.strokeStyle = col; ctx.lineWidth = lw; ctx.lineJoin = 'round'; ctx.beginPath();
      for (let k = from; k <= to; k++) {
        const [x, y] = screen(CURVE[k]);
        k === from ? ctx.moveTo(x, y) : ctx.lineTo(x, y);
      }
      ctx.stroke();
    };
    trace(0, STEPS, '#9aa9bd', 1.1);
    trace(lo, hi, K[0], 2.4);

    // Rail [0, 1]
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(ox, rail); ctx.lineTo(ox + scale, rail); ctx.stroke();
    ctx.strokeStyle = state.lit === 'flat' ? K[0] : K[0]; ctx.lineWidth = state.lit === 'flat' ? 4.5 : 3;
    ctx.beginPath(); ctx.moveTo(ox + lo / STEPS * scale, rail); ctx.lineTo(ox + hi / STEPS * scale, rail); ctx.stroke();

    // Vertical connectors & plane chord
    ctx.setLineDash([3, 4]); ctx.strokeStyle = '#b4b6b0'; ctx.lineWidth = 1;
    for (const k of [state.s, state.t]) {
      const [x, y] = screen(CURVE[k]);
      ctx.beginPath(); ctx.moveTo(ox + k / STEPS * scale, rail); ctx.lineTo(x, y); ctx.stroke();
    }
    ctx.setLineDash([]);
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'plane' ? 3.5 : 2.2;
    ctx.beginPath(); ctx.moveTo(...screen(a)); ctx.lineTo(...screen(b)); ctx.stroke();

    for (const [k, name] of [[state.s, 's'], [state.t, 't']]) {
      const [x, y] = screen(CURVE[k]);
      ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(x, y, 5, 0, 7); ctx.fill();
      ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(ox + k / STEPS * scale, rail, 4.5, 0, 7); ctx.fill();
      label(ctx, name, ox + k / STEPS * scale, rail + 17, {align: 'center', font: SERIF, colour: INK, size: 14});
    }
    label(ctx, 'Drag s or t along the curve', ox, 18, {colour: MUTED, size: 11.5});

    // ---- Right: log-log cloud of 420 pairs inside the [0.48, 1.02] band ----
    const pBox = {l: rightX + 34, r: w - pad, t: 24, b: h - 30};
    const P = axes(ctx, pBox, {x0: -5, x1: 0, y0: -4.4, y1: .3});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(pBox.l, pBox.t); ctx.lineTo(pBox.l, pBox.b); ctx.lineTo(pBox.r, pBox.b); ctx.stroke();
    for (const tx of [-4, -2, 0]) label(ctx, String(tx).replace('-', '−'), P.X(tx), pBox.b + 14, {align: 'center', size: 10});
    for (const ty of [-4, -2, 0]) label(ctx, String(ty).replace('-', '−'), pBox.l - 5, P.Y(ty) + 3, {align: 'right', size: 10});
    label(ctx, 'log₁₀ |s − t|', pBox.r, h - 4, {align: 'right', size: 10});
    label(ctx, 'log₁₀ plane dist', pBox.l, 16, {colour: INK, size: 11.5, weight: 500});

    ctx.save(); ctx.beginPath(); ctx.rect(pBox.l, pBox.t, pBox.r - pBox.l, pBox.b - pBox.t); ctx.clip();
    // Slope 1 dashed reference
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1.2; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(P.X(-4.4), P.Y(-4.4)); ctx.lineTo(P.X(0), P.Y(0)); ctx.stroke();
    ctx.setLineDash([]);
    // Band lines c = 0.48 and c = 1.02 of slope KOCH_EXPONENT
    ctx.strokeStyle = state.lit === 'snow' ? K[2] : '#9aa9bd'; ctx.lineWidth = state.lit === 'snow' ? 2 : 1.1;
    for (const c of [.48, 1.02]) {
      ctx.beginPath(); ctx.moveTo(P.X(-5), P.Y(-5 * KOCH_EXPONENT + Math.log10(c)));
      ctx.lineTo(P.X(0), P.Y(Math.log10(c))); ctx.stroke();
    }
    ctx.fillStyle = 'rgba(49,94,180,.55)';
    for (const [x, y] of CLOUD) { ctx.beginPath(); ctx.arc(P.X(x), P.Y(y), 1.7, 0, 7); ctx.fill(); }
    const flat = (hi - lo) / STEPS, plane = Math.hypot(a[0] - b[0], a[1] - b[1]);
    if (flat > 0) {
      ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(P.X(Math.log10(flat)), P.Y(Math.log10(plane)), 5, 0, 7); ctx.fill();
      ctx.strokeStyle = INK; ctx.lineWidth = 1.2; ctx.stroke();
    }
    ctx.restore();
  });

  fig.canvas.classList.add('draggable');
  const posK = e => {
    const r = fig.canvas.getBoundingClientRect();
    return Math.max(0, Math.min(STEPS, Math.round(((e.clientX - r.left) - curveBox.x) / curveBox.w * STEPS)));
  };
  fig.canvas.addEventListener('pointerdown', e => {
    const r = fig.canvas.getBoundingClientRect();
    if (e.clientX - r.left > curveBox.x + curveBox.w + 16) return;
    const k = posK(e);
    state.grabbed = Math.abs(k - state.s) <= Math.abs(k - state.t) ? 's' : 't';
    fig.canvas.setPointerCapture(e.pointerId);
    state[state.grabbed] = k; (state.grabbed === 's' ? sS : sT).setValue(k);
    fig.redraw(); report();
  });
  fig.canvas.addEventListener('pointermove', e => {
    if (!state.grabbed) return;
    const k = posK(e);
    state[state.grabbed] = k; (state.grabbed === 's' ? sS : sT).setValue(k);
    fig.redraw(); report();
  });
  for (const type of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(type, () => { state.grabbed = null; });

  const controls = el.querySelector('.fig-controls');
  const sS = slider(controls, {label: 'Point <i>s</i>', min: 0, max: STEPS, step: 1, value: state.s,
    format: v => (v / STEPS).toFixed(4), oninput: v => { state.s = v; fig.redraw(); report(); }});
  const sT = slider(controls, {label: 'Point <i>t</i>', min: 0, max: STEPS, step: 1, value: state.t, play: 9,
    format: v => (v / STEPS).toFixed(4), oninput: v => { state.t = v; fig.redraw(); report(); }});

  const outs = readout(el, [['flat', '|<i>s</i> − <i>t</i>|'], ['snow', 'Snowflake |<i>s</i> − <i>t</i>|<sup>0.792</sup>'], ['plane', 'Plane distance'], ['ratio', 'Plane ÷ snowflake']]);
  const report = () => {
    const flat = Math.abs(state.t - state.s) / STEPS, snow = flat ** KOCH_EXPONENT;
    const a = CURVE[state.s], b = CURVE[state.t], plane = Math.hypot(a[0] - b[0], a[1] - b[1]);
    outs.flat.textContent = flat.toFixed(4);
    outs.snow.textContent = snow.toFixed(4);
    outs.plane.textContent = plane.toFixed(4);
    outs.ratio.textContent = flat ? (plane / snow).toFixed(3) : 'coincide';
  };
  report();

  return {
    set(o) {
      if (o.s !== undefined) { state.s = o.s; sS.setValue(o.s); }
      if (o.t !== undefined) { state.t = o.t; sT.setValue(o.t); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
