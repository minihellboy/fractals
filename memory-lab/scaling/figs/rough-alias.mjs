// "A curve rough at every scale", figure 5: one wave and its samples. Top: the wave cos(2πfx) on [0, 1] (blue), its
// samples at x = j/m (ochre), and the slowest wave through the same samples (red, dashed). Bottom: the frequency that
// the samples show, against the true frequency f: a zigzag that folds at every multiple of m/2 (purple).
// Controls: f (with ▷) and m.
import {canvasIn, slider, readout, label, K, INK, MUTED, LINE, FAINT, RED, SERIF} from '../../article.mjs';
import {aliasFrequency} from '../engine-rough.mjs';

const F_MAX = 40;

export function build(el, {f = 9, m = 10} = {}) {
  const state = {f, m, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const fmt = v => Number.isInteger(v) ? String(v) : v.toFixed(1);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {f, m} = state, fa = aliasFrequency(f, m), l = 34, r = w - 12;
    // top: the wave, the samples and the false wave
    const T = {t: 24, b: h * .52}, X = x => l + x * (r - l), Y = v => (T.t + T.b) / 2 - v * (T.b - T.t) / 2 * .9;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, T.t, r - l, T.b - T.t);
    const curve = (freq, colour, width, dash = []) => {
      ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.setLineDash(dash); ctx.beginPath();
      const n = Math.max(400, Math.round((r - l) * 2));
      for (let i = 0; i <= n; i++) { const x = i / n, y = Math.cos(2 * Math.PI * freq * x); i ? ctx.lineTo(X(x), Y(y)) : ctx.moveTo(X(x), Y(y)); }
      ctx.stroke(); ctx.setLineDash([]);
    };
    curve(f, K[0], state.lit === 'f' ? 2 : 1.1);
    const folded = Math.abs(fa - f) > 1e-9;
    if (folded) curve(fa, RED, state.lit === 'alias' ? 3 : 2.2, [7, 5]);
    for (let j = 0; j <= m; j++) {
      const x = j / m, y = Math.cos(2 * Math.PI * f * x);
      ctx.strokeStyle = 'rgba(161, 76, 35, .35)'; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(X(x), Y(0)); ctx.lineTo(X(x), Y(y)); ctx.stroke();
      ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(X(x), Y(y), state.lit === 'h' ? 6 : 4.5, 0, 7); ctx.fill();
    }
    if (state.lit === 'h' && m >= 2) { ctx.strokeStyle = K[1]; ctx.lineWidth = 2; ctx.beginPath(); ctx.moveTo(X(0), T.b - 6); ctx.lineTo(X(1 / m), T.b - 6); ctx.stroke(); label(ctx, 'h = 1/m', X(1 / m) + 6, T.b - 3, {colour: K[1]}); }
    const cyc = v => `${fmt(v)} ${Math.abs(v - 1) < 1e-9 ? 'cycle' : 'cycles'}`;
    label(ctx, w < 410 ? `wave: ${cyc(f)}` : `wave: ${cyc(f)} per unit`, l, T.t - 8, {colour: K[0]});
    label(ctx, folded ? (w < 410 ? `samples: ${cyc(fa)}` : `the samples show ${cyc(fa)}`) : (w < 410 ? 'true wave' : 'the samples show the true wave'), r, T.t - 8, {align: 'right', colour: folded ? RED : INK});
    label(ctx, '0', X(0), T.b + 14, {align: 'center', size: 11}); label(ctx, '1', X(1), T.b + 14, {align: 'center', size: 11});
    label(ctx, 'x', X(.5), T.b + 14, {align: 'center', font: SERIF, size: 14});

    // bottom: seen frequency against true frequency
    const P = {t: h * .64, b: h - 26}, top = 20, PX = v => l + v / F_MAX * (r - l), PY = v => P.b - v / top * (P.b - P.t);
    ctx.fillStyle = 'rgba(180, 68, 54, .06)'; ctx.fillRect(PX(Math.min(F_MAX, m / 2)), P.t, r - PX(Math.min(F_MAX, m / 2)), P.b - P.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, P.t, r - l, P.b - P.t);
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'nyq' ? 2.6 : 1.4; ctx.setLineDash([4, 3]);
    for (let q = 1; q * m / 2 <= F_MAX; q += 2) { ctx.beginPath(); ctx.moveTo(PX(q * m / 2), P.t); ctx.lineTo(PX(q * m / 2), P.b); ctx.stroke(); }
    ctx.beginPath(); ctx.moveTo(l, PY(m / 2)); ctx.lineTo(r, PY(m / 2)); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, 'm/2', PX(m / 2) + 4, P.t + 12, {colour: K[3]});
    ctx.strokeStyle = RED; ctx.lineWidth = 1.6; ctx.beginPath();
    for (let i = 0; i <= 800; i++) { const v = i / 800 * F_MAX, y = aliasFrequency(v, m); i ? ctx.lineTo(PX(v), PY(y)) : ctx.moveTo(PX(v), PY(y)); }
    ctx.stroke();
    ctx.strokeStyle = K[0]; ctx.lineWidth = 1; ctx.setLineDash([2, 3]); ctx.beginPath(); ctx.moveTo(PX(f), P.b); ctx.lineTo(PX(f), PY(fa)); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[0]; ctx.beginPath(); ctx.arc(PX(f), P.b, 4.5, 0, 7); ctx.fill();
    ctx.fillStyle = RED; ctx.beginPath(); ctx.arc(PX(f), PY(fa), 5, 0, 7); ctx.fill();
    for (const v of [0, 10, 20, 30, 40]) label(ctx, String(v), PX(v), P.b + 14, {align: 'center', size: 11});
    label(ctx, 'true frequency f →', r, h - 2, {align: 'right', size: 11});
    label(ctx, 'seen', l - 6, P.t + 10, {align: 'right', size: 11, colour: RED});
  });

  const outs = readout(el, [['f', 'Wave <i class="k1">f</i>'], ['n', 'Limit <i class="k4">m</i>/2'], ['a', 'The samples show']]);
  const report = () => { outs.f.textContent = fmt(state.f); outs.n.textContent = fmt(state.m / 2); outs.a.textContent = fmt(aliasFrequency(state.f, state.m)); };
  const controls = el.querySelector('.fig-controls');
  const fs = slider(controls, {label: 'Wave <i class="k1">f</i> (cycles per unit)', min: .5, max: F_MAX, step: .5, value: state.f, format: fmt, play: 16,
    oninput: v => { state.f = v; report(); fig.redraw(); }});
  const ms = slider(controls, {label: 'Samples per unit <i class="k2">m</i> = 1/<i class="k2">h</i>', min: 4, max: 40, step: 1, value: state.m, format: String,
    oninput: v => { state.m = v; report(); fig.redraw(); }});
  report();

  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);     // the caption under the controls
  return {
    set(o) {
      if (o.f !== undefined) { state.f = o.f; fs.setValue(o.f); }
      if (o.m !== undefined) { state.m = o.m; ms.setValue(o.m); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
