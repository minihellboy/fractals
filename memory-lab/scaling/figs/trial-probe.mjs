// The local slope as a probe. Top: one of the three curves on log–log axes, the probe on it, and the tangent at the
// probe. Its slope is the local slope s(x) = d ln y / d ln x. Bottom: s(x) along the whole curve. For the power law
// it is one number; for the exponential it falls without end; for the broken power law it jumps at the break.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER, SERIF} from '../../article.mjs';
import {value, lnValue, logLogSlope, semilogSlope, CURVES} from '../engine-trial.mjs';
import {COLOUR, NAME, KINDS, fmt, scale, frame, curve, decades, decadeLabel} from './trial.mjs';

const XMIN = 1, XMAX = 100;

export function build(el, {curve: kind0 = 'power', x = 3} = {}) {
  const state = {kind: kind0, x, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  let geometry = null;

  const fig = canvasIn(el.querySelector('.fig-canvas'), .86, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const split = Math.round(h * .62);
    const top = {l: 44, r: w - 12, t: 10, b: split - 30}, bottom = {l: 44, r: w - 12, t: split + 6, b: h - 30};
    const X = scale(XMIN, XMAX, top.l, top.r, true), Y = scale(1e-3, 1.3, top.b, top.t, true);
    geometry = {X, top};
    frame(ctx, top, X, Y, {xs: decades(XMIN, XMAX), ys: decades(1e-3, 1), xfmt: decadeLabel, yfmt: decadeLabel, xlabel: 'x  (log scale)'});
    label(ctx, 'y  (log scale)', top.l + 8, top.b - 8, {font: SERIF, size: 13, colour: MUTED});
    // the other two curves, faint; the chosen one in its colour
    for (const kind of KINDS) if (kind !== state.kind) curve(ctx, top, X, Y, x => value(kind, x), XMIN, XMAX, {colour: LINE, width: 1.4});
    curve(ctx, top, X, Y, x => value(state.kind, x), XMIN, XMAX, {colour: COLOUR[state.kind], width: state.lit === state.kind ? 3.2 : 2.2});
    label(ctx, NAME[state.kind], top.r - 8, top.t + 16, {align: 'right', colour: COLOUR[state.kind], weight: 500});
    // the tangent at the probe: a straight line in (ln x, ln y), half a decade each side
    const xp = state.x, lp = lnValue(state.kind, xp), s = logLogSlope(state.kind, xp);
    const tan = t => Math.exp(lp + s * (Math.log(t) - Math.log(xp)));
    const lit = state.lit === 's';
    curve(ctx, top, X, Y, tan, xp / 10 ** .55, xp * 10 ** .55, {colour: K[2], width: lit ? 3.6 : 2.4});
    if (state.kind === 'broken') {
      const x0 = CURVES.broken.x0; ctx.fillStyle = K[3];
      ctx.beginPath(); ctx.arc(X(x0), Y(value('broken', x0)), state.lit === 'x0' ? 5.5 : 3.6, 0, 7); ctx.fill();
      label(ctx, 'break x₀ = 20', X(x0) + 8, Y(value('broken', x0)) - 8, {colour: K[3], size: 11.5});
    }
    // the probe
    const pxp = X(xp), pyp = Y(Math.exp(lp));
    ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(pxp, pyp, state.lit === 'probe' ? 7.5 : 6, 0, 7); ctx.fill(); ctx.stroke();
    const flipLeft = pxp > top.r - 86, nearTop = pyp < top.t + 26;
    label(ctx, `slope ${fmt(s)}`, flipLeft ? pxp - 12 : pxp + 12, nearTop ? pyp + 20 : Math.min(top.b - 6, pyp - 12), {align: flipLeft ? 'right' : 'left', colour: K[2], weight: 500});

    // bottom: the local slope along the curve
    const S = scale(-5.2, .3, bottom.b, bottom.t, false);
    frame(ctx, bottom, X, S, {xs: decades(XMIN, XMAX), ys: [-4, -2, 0], xfmt: decadeLabel, yfmt: v => fmt(v, 0), xlabel: 'x', ylabel: ''});
    label(ctx, 'local slope s(x)', bottom.l + 8, bottom.t + 15, {colour: K[2], font: SERIF, size: 14});
    for (const kind of KINDS) if (kind !== state.kind) curve(ctx, bottom, X, S, x => logLogSlope(kind, x), XMIN, XMAX, {colour: LINE, width: 1.3});
    curve(ctx, bottom, X, S, x => logLogSlope(state.kind, x), XMIN, XMAX, {colour: K[2], width: lit ? 3.4 : 2.2});
    ctx.strokeStyle = INK; ctx.lineWidth = 1; ctx.setLineDash([3, 3]);
    ctx.beginPath(); ctx.moveTo(X(xp), Y(Math.exp(lp)) + 8); ctx.lineTo(X(xp), bottom.b); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = PAPER; ctx.strokeStyle = INK; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(X(xp), S(Math.max(-5.2, s)), 4.5, 0, 7); ctx.fill(); ctx.stroke();
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['x', 'Probe at <i class="k4">x</i> ='], ['s', 'Local slope <i class="k3">s</i> = d ln <i>y</i> / d ln <i>x</i> ='], ['semi', 'Slope on semilog axes, d ln <i>y</i> / d<i>x</i> =']]);
  const report = () => {
    outs.x.textContent = state.x < 10 ? state.x.toFixed(2) : state.x.toFixed(1);
    outs.s.textContent = fmt(logLogSlope(state.kind, state.x));
    outs.semi.textContent = fmt(semilogSlope(state.kind, state.x), 3);
  };
  const update = () => { report(); fig.redraw(); };
  const picks = choice(controls, KINDS.map(k => [k, NAME[k][0].toUpperCase() + NAME[k].slice(1)]), state.kind, v => { state.kind = v; update(); }, 'Curve');
  const probe = slider(controls, {label: 'Probe <i class="k4">x</i>', min: 0, max: 2, step: .001, value: Math.log10(state.x), play: 8,
    format: v => { const x = 10 ** v; return x < 10 ? x.toFixed(2) : x.toFixed(1); }, oninput: v => { state.x = 10 ** v; update(); }});
  // drag along the curve
  const canvas = fig.canvas; canvas.classList.add('draggable');
  const pick = e => {
    if (!geometry) return;
    const rect = canvas.getBoundingClientRect(), px = e.clientX - rect.left;
    state.x = Math.min(XMAX, Math.max(XMIN, geometry.X.inv(px)));
    probe.setValue(Math.log10(state.x)); update();
  };
  canvas.addEventListener('pointerdown', e => { canvas.setPointerCapture(e.pointerId); pick(e); });
  canvas.addEventListener('pointermove', e => { if (canvas.hasPointerCapture(e.pointerId)) pick(e); });
  report();

  return {
    set(o) {
      if (o.curve) { state.kind = o.curve; picks.select(o.curve); }
      if (o.x !== undefined) { state.x = o.x; probe.setValue(Math.log10(o.x)); }
      update();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
