// The set that hides its crowding. The exponent of the count against the cell size r = 2^-u, for three kinds of
// centre: the point 0, a point of one grid, and the best centre for each cell size. At every fixed point the
// exponent goes to 0. The best centre keeps the exponent at d, because each grid takes over from the one before.
import {canvasIn, slider, choice, label, K, INK, MUTED, LINE} from '../../../../article.mjs';
import {hiddenExponent, hiddenBest, hiddenGrid} from '../engine.mjs';

const D = 2, U0 = 14, U1 = 520, GRIDS = [2, 3, 4, 5, 6];
const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹', cellSize = u => '2⁻' + String(u).split('').map(c => SUP[c]).join('');

export function build(el, {theta = .5, grid = 3} = {}) {
  const state = {theta, grid, lit: null};
  el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');

  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const B = {l: 40, r: w - 14, t: 30, b: h - 36}, compact = w < 520;
    const X = u => B.l + Math.log(u / U0) / Math.log(U1 / U0) * (B.r - B.l), Y = y => B.b - Math.min(y, D) / 2.3 * (B.b - B.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.beginPath(); for (const y of [1, 2]) { ctx.moveTo(B.l, Y(y)); ctx.lineTo(B.r, Y(y)); } ctx.stroke();
    for (const y of [0, 1, 2]) label(ctx, y === 2 ? '2 = d' : String(y), B.l - 6, Y(y) + 4, {align: 'right', size: 11});
    for (const u of [20, 50, 100, 200, 500]) label(ctx, cellSize(u), X(u), B.b + 16, {align: 'center', size: 11.5});
    label(ctx, compact ? 'r, smaller →' : 'cell size r, smaller →', B.r - 6, Y(1) - 8, {align: 'right', size: 11.5});
    const us = []; for (let i = 0; i <= 420; i++) us.push(U0 * (U1 / U0) ** (i / 420));
    const path = f => { ctx.beginPath(); us.forEach((u, i) => i ? ctx.lineTo(X(u), Y(f(u))) : ctx.moveTo(X(u), Y(f(u)))); ctx.stroke(); };
    ctx.save(); ctx.beginPath(); ctx.rect(B.l, B.t - 4, B.r - B.l, B.b - B.t + 4); ctx.clip();
    // the best centre for each cell size
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'best' ? 7 : 5; ctx.globalAlpha = .55; path(u => hiddenBest({theta: state.theta, u}));
    // the corner of each grid
    ctx.strokeStyle = K[1];
    for (const k of GRIDS) {
      const own = k === state.grid;
      ctx.globalAlpha = own ? 1 : .26; ctx.lineWidth = own ? (state.lit === 'grid' ? 3.8 : 2.4) : 1.1; path(u => hiddenExponent({theta: state.theta, u, centre: k}));
    }
    // the point 0
    ctx.globalAlpha = 1; ctx.strokeStyle = K[0]; ctx.lineWidth = state.lit === 'zero' ? 3.8 : 2.4; path(u => hiddenExponent({theta: state.theta, u, centre: 'zero'}));
    // where the cells are as small as the spacing of the chosen grid
    const T = hiddenGrid(state.grid).T;
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(X(T), B.b); ctx.lineTo(X(T), Y(2)); ctx.stroke(); ctx.setLineDash([]);
    ctx.restore();
    label(ctx, compact ? `spacing of grid ${state.grid}` : `cells = spacing of grid ${state.grid}`, X(T) + 6, Y(2) + 17, {size: 11});
    label(ctx, compact ? 'best centre' : 'the best centre for each cell size', B.l + 2, 17, {colour: K[2], size: 12, weight: '500'});
    label(ctx, compact ? `grid ${state.grid}` : `a point of grid ${state.grid}`, B.l + (compact ? 84 : 220), 17, {colour: K[1], size: 12, weight: '500'});
    label(ctx, compact ? 'point 0' : 'the point 0', B.r, 17, {align: 'right', colour: K[0], size: 12, weight: '500'});
  });

  const controls = el.querySelector('.fig-controls');
  const ts = slider(controls, {label: '<i>θ</i>', min: .2, max: .8, step: .01, value: state.theta, format: v => v.toFixed(2), play: 8, oninput: v => { state.theta = v; fig.redraw(); }});
  const picks = choice(controls, [2, 3, 4, 5].map(k => [k, `Grid ${k}`]), state.grid, k => { state.grid = Number(k); fig.redraw(); }, 'The grid of the point');
  return {
    set(o) {
      if (o.theta !== undefined) { state.theta = o.theta; ts.setValue(o.theta); }
      if (o.grid !== undefined) { state.grid = o.grid; picks.select(o.grid); }
      fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
