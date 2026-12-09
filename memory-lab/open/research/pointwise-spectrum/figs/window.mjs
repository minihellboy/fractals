// The count at two sizes, for the comb. Left: the whole comb, with the window around the point x of the bottom
// segment. Right: the upper half of the window, enlarged, with the cells of side r. The occupied cells are filled.
// The comb has no points under the bottom segment, so the lower half of the window is empty and is not drawn.
import {canvasIn, slider, readout, label, K, INK, LINE, PAPER, SERIF} from '../../../../article.mjs';
import {combCount} from '../engine.mjs';

const power = e => `2<sup>−${Number.isInteger(e) ? e : e.toFixed(1)}</sup>`;
const whole = n => Math.round(n).toLocaleString('en-US');

export function build(el, {theta = .25, u = 6} = {}) {
  const state = {theta, u, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  // on a narrow screen the picture is the enlarged half window alone, and it gets a taller canvas
  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? .62 : .4, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const c = combCount(state), {R, r} = c, compact = w < 560;
    const S = compact ? 0 : h - 60, bottom = h - 34;
    let Wp = compact ? w - 24 : w - S - 74, Hp = Wp / 2;
    if (Hp > h - 60) { Hp = h - 60; Wp = 2 * Hp; }
    const P = {l: w - 12 - Wp, r: w - 12, t: bottom - Hp, b: bottom};

    // left: the whole comb in the unit square
    if (!compact) {
      const L = {l: 12, t: bottom - S, s: S}, Y = y => L.t + (1 - y) * L.s;
      ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(L.l, L.t, L.s, L.s);
      ctx.strokeStyle = INK; ctx.lineWidth = 1;
      let n = 1;
      for (; n < 400 && (1 / n - 1 / (n + 1)) * L.s > 1.6; n++) { ctx.beginPath(); ctx.moveTo(L.l, Y(1 / n)); ctx.lineTo(L.l + L.s, Y(1 / n)); ctx.stroke(); }
      ctx.fillStyle = INK; ctx.globalAlpha = .82; ctx.fillRect(L.l, Y(1 / n), L.s, Y(0) - Y(1 / n)); ctx.globalAlpha = 1;
      // the window: its upper half
      const wx = L.l + (.5 - R) * L.s, ww = 2 * R * L.s, wh = Math.min(R, 1) * L.s, x0 = Math.max(L.l, wx), x1 = Math.min(L.l + L.s, wx + ww);
      ctx.fillStyle = 'rgba(49, 94, 180, .16)'; ctx.fillRect(x0, Y(0) - wh, x1 - x0, wh);
      ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'R' ? 3.2 : 1.8; ctx.strokeRect(x0, Y(0) - Math.max(wh, 2), Math.max(x1 - x0, 2), Math.max(wh, 2));
      ctx.lineWidth = 1; ctx.globalAlpha = .55; ctx.beginPath();
      ctx.moveTo(x1, Y(0) - wh); ctx.lineTo(P.l, P.t); ctx.moveTo(x1, Y(0)); ctx.lineTo(P.l, P.b); ctx.stroke(); ctx.globalAlpha = 1;
      ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(L.l + L.s / 2, Y(0), state.lit === 'x' ? 6 : 4, 0, 7); ctx.fill();
      label(ctx, 'the comb', L.l, L.t - 7, {size: 12});
      label(ctx, 'x', L.l + L.s / 2, Y(0) + 17, {align: 'center', colour: K[3], font: SERIF, size: 15});
    }

    // right: the upper half of the window
    const scale = Wp / (2 * R), cell = r * scale, X = x => P.l + (x - (.5 - R)) * scale, Y = y => P.b - y * scale;
    ctx.save(); ctx.beginPath(); ctx.rect(P.l, P.t, Wp, Hp); ctx.clip();
    // the occupied cells
    ctx.fillStyle = K[2]; ctx.globalAlpha = state.lit === 'N' ? .62 : .4;
    if (c.band) ctx.fillRect(P.l, Y((c.band[1] + 1) * r), Wp, (c.band[1] + 1 - c.band[0]) * cell);
    if (c.lines) for (let m = c.lines[0]; m <= c.lines[1]; m++) ctx.fillRect(P.l, Y((Math.floor(1 / (m * r)) + 1) * r), Wp, cell);
    ctx.globalAlpha = 1;
    // the grid of the cells, if the cells are large enough to see
    if (cell >= 5) {
      ctx.strokeStyle = PAPER; ctx.globalAlpha = .75; ctx.lineWidth = 1; ctx.beginPath();
      for (let i = Math.ceil((.5 - R) / r); i * r <= .5 + R; i++) { ctx.moveTo(Math.round(X(i * r)) + .5, P.t); ctx.lineTo(Math.round(X(i * r)) + .5, P.b); }
      for (let j = 0; j * r <= R; j++) { ctx.moveTo(P.l, Math.round(Y(j * r)) + .5); ctx.lineTo(P.r, Math.round(Y(j * r)) + .5); }
      ctx.stroke(); ctx.globalAlpha = 1;
      ctx.strokeStyle = LINE; ctx.beginPath();
      for (let i = Math.ceil((.5 - R) / r); i * r <= .5 + R; i++) { ctx.moveTo(Math.round(X(i * r)) + .5, P.t); ctx.lineTo(Math.round(X(i * r)) + .5, P.b); }
      for (let j = 0; j * r <= R; j++) { ctx.moveTo(P.l, Math.round(Y(j * r)) + .5); ctx.lineTo(P.r, Math.round(Y(j * r)) + .5); }
      ctx.globalAlpha = .55; ctx.stroke(); ctx.globalAlpha = 1;
    }
    // the set: the lines of the comb in the window; where they are closer than the picture can show, a grey band
    ctx.strokeStyle = INK; ctx.lineWidth = 1.5;
    let n = Math.max(1, Math.ceil(1 / R));
    for (let k = 0; k < 600 && (1 / n - 1 / (n + 1)) * scale > 2.4; n++, k++) { ctx.beginPath(); ctx.moveTo(P.l, Y(1 / n)); ctx.lineTo(P.r, Y(1 / n)); ctx.stroke(); }
    ctx.fillStyle = INK; ctx.globalAlpha = .42; ctx.fillRect(P.l, Y(1 / n), Wp, P.b - Y(1 / n)); ctx.globalAlpha = 1;
    ctx.restore();
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'R' ? 3.2 : 1.8; ctx.strokeRect(P.l, P.t, Wp, Hp);
    // one cell, to show its size
    if (cell >= 5) {
      const j = c.lines ? Math.floor(1 / (c.lines[0] * r)) : c.band[1], i = Math.ceil((.5 - R) / r) + 1;
      ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'r' ? 3.4 : 2.2; ctx.strokeRect(X(i * r), Y((j + 1) * r), cell, cell);
    }
    // the point and the half-side
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(P.l + Wp / 2, P.b, state.lit === 'x' ? 7 : 5, 0, 7); ctx.fill();
    label(ctx, 'x', P.l + Wp / 2, P.b + 18, {align: 'center', colour: K[3], font: SERIF, size: 15});
    ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'R' ? 2.6 : 1.4; ctx.beginPath();
    ctx.moveTo(P.l + Wp / 2 + 14, P.b + 13); ctx.lineTo(P.r, P.b + 13); ctx.moveTo(P.r, P.b + 8); ctx.lineTo(P.r, P.b + 18); ctx.stroke();
    label(ctx, 'R', P.l + Wp * .75, P.b + 28, {align: 'center', colour: K[0], font: SERIF, size: 15});
    label(ctx, compact ? 'upper half of the window' : 'the upper half of the window, enlarged', P.l, P.t - 7, {size: 12});
    label(ctx, cell >= 5 ? 'one cell' : compact ? 'cells too small to draw' : 'the cells are too small to draw', P.r, P.t - 7, {align: 'right', colour: K[1], size: 12});
  });

  const outs = readout(el, [['R', 'Window <i class="k1">R</i> ='], ['r', 'Cell <i class="k2">r</i> ='], ['N', 'Occupied cells <i class="k3">N</i> ='], ['line', 'One line would occupy'], ['full', 'A full half window']]);
  const report = () => {
    const c = combCount(state);
    outs.R.innerHTML = power(state.theta * state.u); outs.r.innerHTML = power(state.u);
    outs.N.textContent = whole(c.N); outs.line.textContent = whole(c.cols); outs.full.textContent = whole(c.cols * (Math.floor(c.R / c.r) + 1));
  };
  const change = () => { report(); fig.redraw(); };
  const controls = el.querySelector('.fig-controls');
  const ts = slider(controls, {label: '<i>θ</i>', min: .1, max: .9, step: .01, value: state.theta, format: v => v.toFixed(2), oninput: v => { state.theta = v; change(); }});
  const us = slider(controls, {label: 'Cell size <i class="k2">r</i>', min: 4, max: 14, step: 1, value: state.u, format: power, oninput: v => { state.u = v; change(); }});
  report();
  return {
    set(o) {
      if (o.theta !== undefined) { state.theta = o.theta; ts.setValue(o.theta); }
      if (o.u !== undefined) { state.u = o.u; us.setValue(o.u); }
      change();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
