// Why the fixed point stops working at r = 3. Left: the curve near the fixed point x* = 1 − 1/r, with its tangent of
// slope s = 2 − r, and a cobweb that starts a little off x*. Right: the error e = x − x* after each pass. Near x*
// each pass multiplies the error by about s: it shrinks while |s| < 1 and grows when |s| > 1.
import {canvasIn, slider, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {orbit} from '../engine-cobweb.mjs';

const N = 24, OFF = .04;

export function build(el, {r = 2.8} = {}) {
  const state = {r, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .46, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const r = state.r, xs0 = 1 - 1 / r, s = 2 - r, xs = orbit(r, xs0 + OFF, N);
    // left panel: the curve around x*
    const half = w * .44, L = {l: 30, r: half, t: 10, b: h - 26}, span = .22;
    const A = axes(ctx, L, {x0: xs0 - span, x1: xs0 + span, y0: xs0 - span * (L.b - L.t) / (L.r - L.l), y1: xs0 + span * (L.b - L.t) / (L.r - L.l)});
    ctx.save(); ctx.beginPath(); ctx.rect(L.l, L.t, L.r - L.l, L.b - L.t); ctx.clip();
    ctx.setLineDash([4, 4]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(A.X(0), A.Y(0)); ctx.lineTo(A.X(1), A.Y(1)); ctx.stroke(); ctx.setLineDash([]);
    ctx.strokeStyle = INK; ctx.lineWidth = 1.8; ctx.beginPath();
    for (let i = 0; i <= 120; i++) { const x = xs0 - span + 2 * span * i / 120; i ? ctx.lineTo(A.X(x), A.Y(r * x * (1 - x))) : ctx.moveTo(A.X(x), A.Y(r * x * (1 - x))); }
    ctx.stroke();
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 's' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(A.X(xs0 - span), A.Y(xs0 - s * span)); ctx.lineTo(A.X(xs0 + span), A.Y(xs0 + s * span)); ctx.stroke();
    ctx.strokeStyle = K[0]; ctx.lineWidth = 1.2;
    for (let n = 1; n <= 10; n++) { ctx.globalAlpha = 1 - n / 13; ctx.beginPath(); ctx.moveTo(A.X(xs[n - 1]), A.Y(xs[n - 1])); ctx.lineTo(A.X(xs[n - 1]), A.Y(xs[n])); ctx.lineTo(A.X(xs[n]), A.Y(xs[n])); ctx.stroke(); }
    ctx.globalAlpha = 1; ctx.restore();
    ctx.strokeStyle = LINE; ctx.strokeRect(L.l, L.t, L.r - L.l, L.b - L.t);
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(A.X(xs0), A.Y(xs0), state.lit === 'xs' ? 7 : 5, 0, 7); ctx.fill();
    if (state.lit === 'xs') { ctx.strokeStyle = K[3]; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(A.X(xs0), A.Y(xs0), 10, 0, 7); ctx.stroke(); }
    label(ctx, 'x*', A.X(xs0) + 8, A.Y(xs0) + 16, {colour: K[3], font: SERIF, size: 15});
    const compact = w < 440;
    label(ctx, compact ? `slope ${s.toFixed(2)}` : `tangent, slope ${s.toFixed(2)}`, L.l + 6, L.t + 15, {colour: K[2], size: compact ? 11 : 12});
    label(ctx, 'near the fixed point', (L.l + L.r) / 2, h - 8, {align: 'center', size: compact ? 11 : 12});

    // right panel: the error after each pass, with adaptive scale so growing errors are not squashed flat
    const R = {l: half + 52, r: w - 10, t: 10, b: h - 26};
    let maxE = OFF * 1.4;
    for (let n = 0; n <= N; n++) maxE = Math.max(maxE, Math.abs(xs[n] - xs0));
    const big = maxE > OFF * 1.65, tick = big ? .2 : .04, top = big ? Math.max(.26, maxE * 1.25) : OFF * 1.65;
    const B = axes(ctx, R, {x0: -.5, x1: N + .5, y0: -top, y1: top});
    ctx.strokeStyle = LINE; ctx.strokeRect(R.l, R.t, R.r - R.l, R.b - R.t);
    ctx.beginPath(); ctx.moveTo(R.l, B.Y(0)); ctx.lineTo(R.r, B.Y(0)); ctx.stroke();
    // faint linearized prediction s^n · e0 (where it stays inside the frame)
    ctx.save(); ctx.beginPath(); ctx.rect(R.l, R.t, R.r - R.l, R.b - R.t); ctx.clip();
    ctx.strokeStyle = K[2]; ctx.globalAlpha = state.lit === 's' ? .85 : .4; ctx.setLineDash([3, 3]); ctx.lineWidth = state.lit === 's' ? 2 : 1.2;
    ctx.beginPath(); let pen = false;
    for (let n = 0; n <= N; n++) {
      const lin = OFF * s ** n;
      if (Math.abs(lin) > top * 1.1) break;
      pen ? ctx.lineTo(B.X(n), B.Y(lin)) : ctx.moveTo(B.X(n), B.Y(lin)); pen = true;
    }
    ctx.stroke(); ctx.setLineDash([]); ctx.globalAlpha = 1;
    const bw = Math.max(2, (R.r - R.l) / (N + 1) * .6);
    for (let n = 0; n <= N; n++) {
      const e = xs[n] - xs0;
      ctx.fillStyle = state.lit === 'e' ? K[1] : K[0]; ctx.fillRect(B.X(n) - bw / 2, Math.min(B.Y(0), B.Y(e)), bw, Math.abs(B.Y(e) - B.Y(0)));
    }
    ctx.restore();
    label(ctx, compact ? 'error e' : 'error e = x − x*', R.l + 6, R.t + 15, {colour: K[1], size: compact ? 11 : 12});
    label(ctx, `+${tick.toFixed(2)}`, R.l - 6, B.Y(tick) + 4, {align: 'right', size: 11});
    label(ctx, `−${tick.toFixed(2)}`, R.l - 6, B.Y(-tick) + 4, {align: 'right', size: 11});
    label(ctx, '0', R.l - 6, B.Y(0) + 4, {align: 'right', size: 11});
    for (const n of [0, 8, 16, 24]) label(ctx, String(n), B.X(n), R.b + 15, {align: 'center', size: 11});
    label(ctx, 'pass n →', R.r - 4, R.t + 15, {align: 'right', size: compact ? 11 : 12});
  });

  const outs = readout(el, [['s', 'Slope <i class="k3">s</i> = 2 − <i class="k2">r</i> ='], ['verdict', '']]);
  const report = () => {
    const s = 2 - state.r;
    outs.s.textContent = s.toFixed(2);
    outs.verdict.textContent = Math.abs(s) < .995 ? `each pass multiplies the error by about ${s.toFixed(2)}: it shrinks` : Math.abs(s) <= 1.005 ? '|s| = 1: the borderline' : `|s| > 1: the error grows, x* repels`;
  };
  const rs = slider(el.querySelector('.fig-controls'), {label: '<i class="k2">r</i>', min: 2.5, max: 3.5, step: .01, value: state.r, format: v => v.toFixed(2), play: 8,
    oninput: v => { state.r = v; report(); fig.redraw(); }});
  report();
  return {
    set(o) { if (o.r !== undefined) { state.r = o.r; rs.setValue(o.r); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
