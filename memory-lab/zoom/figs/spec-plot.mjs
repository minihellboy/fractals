// Chapter 5: Assouad spectrum curve paired with the (log 1/R, log 1/r) log-scale plane and sweeping θ-ray.
import {canvasIn, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {sequenceSpectrum, sequenceTransition, measuredSequenceSpectrum, carpetDimensions, carpetSpectrum} from '../engine.mjs';
import {MCMULLEN, getOwnCarpet} from './shared.mjs';

const MEASURED_CACHE = new Map();

export function build(el, {set = 'sequence', p = 1, theta = .4} = {}) {
  const state = {set, p, theta, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const info = () => {
    const seq = state.set === 'sequence', c = state.set === 'own' ? getOwnCarpet() : MCMULLEN;
    const d = seq ? {box: 1 / (1 + state.p), assouad: 1, transition: sequenceTransition(state.p)} : carpetDimensions(c);
    const f = t => seq ? sequenceSpectrum(state.p, t) : carpetSpectrum(c, t);
    return {seq, c, d, f};
  };

  let specBox = null, specP = null;
  const fig = canvasIn(el.querySelector('.fig-canvas'), .44, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const {seq, c, d, f} = info();
    const pad = 16, gap = 28;
    const leftW = Math.floor((w - 2 * pad - gap) * .58);
    const rightX = pad + leftW + gap;

    // ---- Left: Spectrum graph θ ↦ dim_A^θ ----
    const topY = Math.max(d.assouad * 1.2, .35);
    specBox = {l: pad + 34, r: pad + leftW, t: 26, b: h - 30};
    specP = axes(ctx, specBox, {x0: 0, x1: 1, y0: 0, y1: topY});

    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(specBox.l, specBox.t); ctx.lineTo(specBox.l, specBox.b); ctx.lineTo(specBox.r, specBox.b); ctx.stroke();
    for (const t of [0, .2, .4, .6, .8, 1]) label(ctx, t.toFixed(1).replace('.0', ''), specP.X(t), specBox.b + 14, {align: 'center', size: 10.5});
    label(ctx, 'θ →', specBox.r, h - 4, {align: 'right', size: 11});
    label(ctx, 'Assouad spectrum dim_A^θ', specBox.l, 16, {colour: INK, size: 12, weight: 600});

    // Reference dim_B and dim_A lines
    for (const [val, tag] of [[d.box, `dim_B ${d.box.toFixed(2)}`], [d.assouad, `dim_A ${d.assouad.toFixed(2)}`]]) {
      ctx.strokeStyle = FAINT; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(specBox.l, specP.Y(val)); ctx.lineTo(specBox.r, specP.Y(val)); ctx.stroke();
      label(ctx, val.toFixed(2), specBox.l - 5, specP.Y(val) + 3, {align: 'right', size: 10});
      if (Math.abs(d.assouad - d.box) > .05 || tag.startsWith('dim_A')) {
        label(ctx, tag, specBox.r - 4, specP.Y(val) - 4, {align: 'right', colour: MUTED, size: 10});
      }
    }

    // Universal ceiling dim_B / (1 - θ)
    ctx.save(); ctx.beginPath(); ctx.rect(specBox.l, specBox.t, specBox.r - specBox.l, specBox.b - specBox.t); ctx.clip();
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1.3; ctx.setLineDash([5, 4]);
    ctx.beginPath();
    for (let i = 0; i <= 180; i++) {
      const t = .98 * i / 180, y = d.box / (1 - t);
      i ? ctx.lineTo(specP.X(t), specP.Y(y)) : ctx.moveTo(specP.X(t), specP.Y(y));
    }
    ctx.stroke(); ctx.setLineDash([]);

    // Spectrum curve
    ctx.strokeStyle = K[0]; ctx.lineWidth = 2.6; ctx.beginPath();
    for (let i = 0; i <= 180; i++) {
      const t = .99 * i / 180, y = f(t);
      i ? ctx.lineTo(specP.X(t), specP.Y(y)) : ctx.moveTo(specP.X(t), specP.Y(y));
    }
    ctx.stroke();

    // Measured dots for 1/n^p
    if (seq) {
      if (!MEASURED_CACHE.has(state.p)) {
        MEASURED_CACHE.set(state.p, [.1, .2, .3, .4, .5, .6, .7, .8].map(t => ({x: t, y: measuredSequenceSpectrum(state.p, t)})));
      }
      for (const q of MEASURED_CACHE.get(state.p)) {
        ctx.fillStyle = PAPER; ctx.strokeStyle = K[0]; ctx.lineWidth = 1.4;
        ctx.beginPath(); ctx.arc(specP.X(q.x), specP.Y(q.y), 3.4, 0, 7); ctx.fill(); ctx.stroke();
      }
    }
    ctx.restore();

    // Corner marker + active θ marker
    if (d.transition && Math.abs(d.assouad - d.box) > 1e-6) {
      const cx = specP.X(d.transition);
      ctx.strokeStyle = 'rgba(138,79,140,.4)'; ctx.lineWidth = 1.2; ctx.setLineDash([3, 3]);
      ctx.beginPath(); ctx.moveTo(cx, specBox.t); ctx.lineTo(cx, specBox.b); ctx.stroke();
      ctx.setLineDash([]);
    }
    const curY = f(state.theta);
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(specP.X(state.theta), specP.Y(curY), 5.5, 0, 7); ctx.fill();
    ctx.strokeStyle = PAPER; ctx.lineWidth = 1.5; ctx.stroke();

    // ---- Right: Log-scale plane (log 1/R, log 1/r) with ray of slope 1/θ ----
    const rBox = {l: rightX + 28, r: w - pad, t: 26, b: h - 30};
    const S = axes(ctx, rBox, {x0: 0, x1: 6, y0: 0, y1: 6});
    label(ctx, 'Log-scale plane (log₁₀ 1/R vs log₁₀ 1/r)', rBox.l, 16, {colour: INK, size: 12, weight: 600});

    // Shaded unallowed region r > R (below diagonal)
    ctx.fillStyle = '#ecebe4';
    ctx.beginPath(); ctx.moveTo(S.X(0), S.Y(0)); ctx.lineTo(S.X(6), S.Y(0)); ctx.lineTo(S.X(6), S.Y(6)); ctx.closePath(); ctx.fill();

    // Shaded maximally crowded wedge: between diagonal (slope 1) and corner ray (slope 1/θ*)
    const corner = d.transition || .5;
    if (Math.abs(d.assouad - d.box) > 1e-6) {
      ctx.fillStyle = 'rgba(161,76,35,.15)';
      ctx.beginPath();
      ctx.moveTo(S.X(0), S.Y(0));
      ctx.lineTo(S.X(6 * corner), S.Y(6));
      ctx.lineTo(S.X(6), S.Y(6));
      ctx.closePath(); ctx.fill();
      ctx.strokeStyle = K[1]; ctx.lineWidth = 1.3; ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(S.X(0), S.Y(0)); ctx.lineTo(S.X(6 * corner), S.Y(6)); ctx.stroke();
      ctx.setLineDash([]);
      label(ctx, 'max crowding', S.X(4.7), S.Y(5.3), {align: 'right', colour: K[1], size: 10});
    }

    // Diagonal R = r
    ctx.strokeStyle = LINE; ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(S.X(0), S.Y(0)); ctx.lineTo(S.X(6), S.Y(6)); ctx.stroke();
    ctx.strokeRect(rBox.l, rBox.t, rBox.r - rBox.l, rBox.b - rBox.t);

    // Active ray: log(1/R) = θ * log(1/r)
    ctx.strokeStyle = state.lit === 'theta' ? K[3] : K[3];
    ctx.lineWidth = state.lit === 'theta' ? 3.2 : 2.3;
    ctx.beginPath(); ctx.moveTo(S.X(0), S.Y(0)); ctx.lineTo(S.X(6 * state.theta), S.Y(6)); ctx.stroke();
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(S.X(6 * state.theta), S.Y(6), 4.5, 0, 7); ctx.fill();

    label(ctx, 'log₁₀(1/R) →', rBox.r, h - 4, {align: 'right', size: 10.5, colour: state.lit === 'R' ? K[1] : MUTED});
    label(ctx, 'dim_B', rBox.l + 6, rBox.t + 14, {colour: MUTED, size: 10});
    label(ctx, 'R = r', S.X(5.4), S.Y(4.7), {align: 'right', colour: MUTED, size: 10});
  });

  // Drag on spectrum plot to scrub θ directly
  let dragging = false;
  const scrub = e => {
    if (!specBox || !specP) return false;
    const r = fig.canvas.getBoundingClientRect(), px = e.clientX - r.left;
    if (px < specBox.l - 8 || px > specBox.r + 8) return false;
    state.theta = Math.max(.02, Math.min(.98, Math.round(specP.invX(px) * 50) / 50));
    sTheta.setValue(state.theta); fig.redraw(); report();
    return true;
  };
  fig.canvas.addEventListener('pointerdown', e => { if (scrub(e)) { dragging = true; fig.canvas.setPointerCapture(e.pointerId); } });
  fig.canvas.addEventListener('pointermove', e => { if (dragging) scrub(e); });
  for (const t of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(t, () => { dragging = false; });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [['sequence', 'Sequence 1/n^p'], ['mcmullen', '2 × 3 carpet'], ['own', 'Your carpet (Ch 4)']], state.set, v => {
    state.set = v; sP.closest('.fig-slider').hidden = v !== 'sequence'; fig.redraw(); report();
  }, 'Set');
  const sTheta = slider(controls, {label: 'Coupling <i class="k4">θ</i>', min: .02, max: .98, step: .02, value: state.theta, play: 8,
    format: v => v.toFixed(2), oninput: v => { state.theta = v; fig.redraw(); report(); }});
  const sP = slider(controls, {label: 'Power <i>p</i>', min: .5, max: 3, step: .25, value: state.p,
    format: v => `<i>p</i> = ${v}`, oninput: v => { state.p = v; fig.redraw(); report(); }});
  sP.closest('.fig-slider').hidden = state.set !== 'sequence';

  const outs = readout(el, [['val', 'Spectrum dim<sub>A</sub><sup>θ</sup>'], ['ends', 'dim<sub>B</sub> · dim<sub>A</sub>'], ['corner', 'Corner θ*'], ['scale', 'At mesh 10⁻⁶']]);
  const report = () => {
    const {seq, c, d, f} = info(), flat = d.assouad - d.box < 1e-9;
    outs.val.textContent = f(state.theta).toFixed(3);
    outs.ends.textContent = `${d.box.toFixed(3)} · ${d.assouad.toFixed(3)}`;
    outs.corner.textContent = flat ? 'none (level)' : seq ? `p/(1+p) = ${d.transition.toFixed(3)}` : `log ${c.m} / log ${c.n} = ${d.transition.toFixed(3)}`;
    outs.scale.textContent = `window = ${fmt(Math.round(10 ** (6 * (1 - state.theta))))} meshes`;
  };
  document.addEventListener('zoomcarpet', () => { if (state.set === 'own') { fig.redraw(); report(); } });
  report();

  return {
    set(o) {
      if (o.set !== undefined) { state.set = o.set; pick.select(o.set); sP.closest('.fig-slider').hidden = o.set !== 'sequence'; }
      if (o.p !== undefined) { state.p = o.p; sP.setValue(o.p); }
      if (o.theta !== undefined) { state.theta = o.theta; sTheta.setValue(o.theta); }
      fig.redraw(); report();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
