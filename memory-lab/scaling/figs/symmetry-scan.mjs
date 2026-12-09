// "Symmetry under zoom", the scan. The mismatch of an object with its copy zoomed by b, for every b from 1 to about 34,
// on a logarithmic axis. The curve is drawn from left to right like a loop over b. It drops to 0 only at the zooms
// that are symmetries: at the powers of 3 (purple) for the Cantor set, the spiral without a turn and the profile, and
// everywhere for the spiral with its turn. Pointing at the plot reads one b.
import {canvasIn, animate, choice, readout, label, K, INK, MUTED, LINE, FAINT, RED} from '../../article.mjs';
import {mismatchCurve, mismatch, zoomOf, U_MAX} from '../engine-symmetry.mjs';

const KINDS = [['cantor', 'Cantor set'], ['spiral', 'spiral, zoom only'], ['turned', 'spiral, zoom and turn'], ['profile', 'profile']];
const curveOf = kind => mismatchCurve(kind === 'turned' ? 'spiral' : kind, {turned: kind === 'turned', steps: 640});
const valueAt = (kind, u) => mismatch(kind === 'turned' ? 'spiral' : kind, zoomOf(u), {turned: kind === 'turned'});
const bText = u => { const k = Math.round(u); return Math.abs(u - k) < 1e-9 ? String(3 ** k) : zoomOf(u).toFixed(2); };

export function build(el, {kind = 'cantor'} = {}) {
  const state = {kind, pts: curveOf(kind), shown: 0, u: null, lit: null};
  const cap = el.querySelector('figcaption');
  const before = node => { cap ? cap.before(node) : el.append(node); return node; };
  const box = before(Object.assign(document.createElement('div'), {className: 'fig-canvas'}));
  let frame = null;

  const fig = canvasIn(box, el.clientWidth < 640 ? .55 : .26, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const P = {l: 44, r: w - 14, t: 12, b: h - 34};
    const X = u => P.l + u / U_MAX * (P.r - P.l), Y = m => P.b - m * (P.b - P.t);
    frame = {P, X};
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(P.l, P.t, P.r - P.l, P.b - P.t);
    for (const m of [0, .5, 1]) { label(ctx, String(m), P.l - 6, Y(m) + 4, {align: 'right', size: 11}); if (m === .5) { ctx.strokeStyle = FAINT; ctx.beginPath(); ctx.moveTo(P.l, Y(m)); ctx.lineTo(P.r, Y(m)); ctx.stroke(); } }
    // b on a log scale: grey ticks for 2, 5, 15; purple lines for the powers of 3
    for (const b of [2, 5, 15]) { const x = X(Math.log(b) / Math.log(3)); label(ctx, String(b), x, P.b + 14, {align: 'center', size: 11}); }
    for (let k = 0; k <= 3; k++) {
      const x = X(k); ctx.strokeStyle = K[3]; ctx.globalAlpha = state.lit === 'pow' ? .9 : .45; ctx.lineWidth = state.lit === 'pow' ? 2 : 1; ctx.setLineDash([4, 4]);
      ctx.beginPath(); ctx.moveTo(x, P.t); ctx.lineTo(x, P.b); ctx.stroke(); ctx.setLineDash([]); ctx.globalAlpha = 1;
      label(ctx, `${3 ** k}`, x, P.b + 14, {align: 'center', size: 12, colour: K[3], weight: 600});
    }
    label(ctx, 'zoom b (log scale) →', P.r, h - 3, {align: 'right', size: 11, colour: state.lit === 'b' ? K[1] : MUTED, weight: state.lit === 'b' ? '600' : ''});
    label(ctx, 'mismatch', P.l + 6, P.t + 13, {colour: RED, size: 11});
    // the curve, up to where the scan has come
    const k = Math.min(state.pts.length, Math.floor(state.shown));
    ctx.strokeStyle = RED; ctx.lineWidth = state.lit === 'd' ? 2.8 : 1.8; ctx.lineJoin = 'round'; ctx.beginPath();
    for (let i = 0; i < k; i++) { const [u, m] = state.pts[i]; i ? ctx.lineTo(X(u), Y(m)) : ctx.moveTo(X(u), Y(m)); }
    ctx.stroke();
    // the zero points
    for (let j = 0; j <= 3; j++) if (k > j * 200 && valueAt(state.kind, j) < 1e-9) { ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(j), Y(0), 4.5, 0, 7); ctx.fill(); }
    // the cursor: the scan's front, or the b the reader points at
    const cu = state.u ?? (k < state.pts.length ? state.pts[Math.max(0, k - 1)][0] : null);
    if (cu !== null) {
      ctx.strokeStyle = K[1]; ctx.lineWidth = 1.5; ctx.beginPath(); ctx.moveTo(X(cu), P.t); ctx.lineTo(X(cu), P.b); ctx.stroke();
      const m = valueAt(state.kind, cu); ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(X(cu), Y(m), 4, 0, 7); ctx.fill();
    }
  });

  const controls = before(Object.assign(document.createElement('div'), {className: 'fig-controls'}));
  const picks = choice(controls, KINDS, state.kind, v => pick(v), 'Object');
  const outs = readout(el, [['b', 'zoom <i class="k2">b</i> ='], ['d', 'mismatch =']]);
  before(el.querySelector('.fig-readout'));
  const report = () => {
    const u = state.u ?? (state.shown >= state.pts.length ? null : state.pts[Math.max(0, Math.floor(state.shown) - 1)][0]);
    if (u === null) { outs.b.textContent = 'point at the plot'; outs.d.textContent = '—'; return; }
    outs.b.textContent = bText(u); outs.d.textContent = valueAt(state.kind, u).toFixed(3);
  };

  const run = animate(el, dt => { state.shown = Math.min(state.pts.length, state.shown + dt * 260); report(); fig.redraw(); return state.shown < state.pts.length; });
  const pick = v => { state.kind = v; state.pts = curveOf(v); state.shown = 0; state.u = null; picks.select(v); report(); fig.redraw(); run.start(); };
  const point = e => {
    if (!frame) return;
    const r = fig.canvas.getBoundingClientRect(), x = e.clientX - r.left, {P, X} = frame;
    if (x < P.l || x > P.r) return;
    const u = (x - P.l) / (P.r - P.l) * U_MAX; state.u = Math.abs(u - Math.round(u)) < 6e-3 ? Math.round(u) : u; state.shown = state.pts.length; report(); fig.redraw();
  };
  fig.canvas.addEventListener('pointermove', point); fig.canvas.addEventListener('pointerdown', point);
  fig.canvas.addEventListener('pointerleave', () => { state.u = null; report(); fig.redraw(); });
  el.addEventListener('onscreen', () => { if (!state.shown) run.start(); });
  report();
  return {
    set(o) { if (o.kind) pick(o.kind); if (o.b !== undefined) { state.u = Math.log(o.b) / Math.log(3); state.shown = state.pts.length; report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
