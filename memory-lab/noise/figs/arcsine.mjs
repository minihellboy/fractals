// "How unfair a fair game looks", figure 1: one long fair coin game, drawn as the lead s of the blue player over
// time. A step is blue where blue is ahead and ochre where ochre is ahead; the purple line marks the last tie.
// The first view shows the whole game of seed 1; "↻ New game" draws the next seed step by step.
// The module also exports the small drawing helpers of the chapter's other figures.
import {canvasIn, animate, readout, axes, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {game, isAhead, density} from '../engine-arcsine.mjs';

const N = 1000, RATE = 700;              // tosses in the game, tosses drawn per second

export const pct = v => `${(100 * v).toFixed(1)} %`;
export const fill = (colour, alpha) => { const n = parseInt(colour.slice(1), 16); return `rgba(${n >> 16},${n >> 8 & 255},${n & 255},${alpha})`; };

// Light grid lines and labels of a plot over the fraction a ∈ [0, 1].
export function fractionAxis(ctx, box, X, {title = 'fraction of the game'} = {}) {
  ctx.strokeStyle = LINE; ctx.lineWidth = 1;
  for (const a of [0, .25, .5, .75, 1]) {
    ctx.beginPath(); ctx.moveTo(X(a), box.t); ctx.lineTo(X(a), box.b); ctx.stroke();
    label(ctx, a === 0 ? '0' : a === 1 ? '1' : String(a), X(a), box.b + 15, {align: 'center'});
  }
  ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(box.l, box.b); ctx.lineTo(box.r, box.b); ctx.stroke();
  if (title) label(ctx, title, (box.l + box.r) / 2, box.b + 31, {align: 'center', size: 11.5});
}

// The arcsine density 1/(π√(a(1 − a))), drawn on a grid that is dense near the ends, clipped to the box.
export function densityCurve(ctx, box, X, Y, {width = 2, colour = K[2]} = {}) {
  ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t - 1, box.r - box.l, box.b - box.t + 1); ctx.clip();
  ctx.strokeStyle = colour; ctx.lineWidth = width; ctx.beginPath();
  for (let i = 1; i < 400; i++) { const a = (1 - Math.cos(Math.PI * i / 400)) / 2, y = Math.max(box.t - 20, Y(density(a))); i > 1 ? ctx.lineTo(X(a), y) : ctx.moveTo(X(a), y); }
  ctx.stroke(); ctx.restore();
}

export function build(el, {seed = 1} = {}) {
  const state = {seed, g: game(N, seed), shown: N, lit: null, t: 0};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');
  el.dataset.seed = state.seed;

  // the counts of the first `shown` steps
  const counts = () => {
    const {path, lastTie, changes: totalChanges} = state.g;
    let ahead = 0, tie = 0, changes = 0, side = 0;
    for (let t = 1; t <= state.shown; t++) {
      const up = isAhead(path[t], path[t - 1]);
      if (up) ahead++;
      if (path[t] === 0) tie = t;
      const now = up ? 1 : -1;
      if (side && now !== side) changes++;
      side = now;
    }
    return {ahead, tie: state.shown === N ? lastTie : tie, changes: state.shown === N ? totalChanges : changes};
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .5, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 40, r: w - 12, t: 16, b: h - 26}, {path} = state.g;
    let top = 10; for (const v of path) top = Math.max(top, Math.abs(v));
    top = Math.ceil(top * 1.1 / 10) * 10;
    const {X, Y} = axes(ctx, box, {x0: 0, x1: N, y0: -top, y1: top});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (const v of [-top, -top / 2, top / 2, top]) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, String(v).replace('-', '−'), box.l - 6, Y(v) + 4, {align: 'right'}); }
    for (const t of [0, 250, 500, 750, 1000]) label(ctx, String(t), X(t), box.b + 16, {align: t === 1000 ? 'right' : 'center'});
    label(ctx, 'toss t →', box.r, box.t - 4, {align: 'right'});
    label(ctx, 's', box.l + 6, box.t + 8, {colour: K[0], font: SERIF, size: 15});
    // the areas between the path and the axis, one colour for each side
    const n = state.shown;
    for (const [side, colour] of [[true, K[0]], [false, K[1]]]) {
      const boost = (state.lit === 'ahead' && side) || (state.lit === 'ochre' && !side);
      ctx.fillStyle = fill(colour, boost ? .32 : .14);
      ctx.beginPath();
      for (let t = 1; t <= n; t++) {
        if (isAhead(path[t], path[t - 1]) !== side) continue;
        ctx.moveTo(X(t - 1), Y(0)); ctx.lineTo(X(t - 1), Y(path[t - 1])); ctx.lineTo(X(t), Y(path[t])); ctx.lineTo(X(t), Y(0)); ctx.closePath();
      }
      ctx.fill();
    }
    // the zero line: a tie
    ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(box.l, Y(0)); ctx.lineTo(box.r, Y(0)); ctx.stroke();
    label(ctx, '0', box.l - 6, Y(0) + 4, {align: 'right'});
    // the path, coloured by who is ahead on each step
    ctx.lineWidth = state.lit === 's' ? 2.6 : 1.5; ctx.lineJoin = 'round';
    for (const [side, colour] of [[true, K[0]], [false, K[1]]]) {
      ctx.strokeStyle = colour; ctx.beginPath();
      for (let t = 1; t <= n; t++) if (isAhead(path[t], path[t - 1]) === side) { ctx.moveTo(X(t - 1), Y(path[t - 1])); ctx.lineTo(X(t), Y(path[t])); }
      ctx.stroke();
    }
    // the last tie so far
    const {tie} = counts();
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'tie' ? 2.6 : 1.5; ctx.setLineDash([4, 4]);
    ctx.beginPath(); ctx.moveTo(X(tie), box.t); ctx.lineTo(X(tie), box.b); ctx.stroke(); ctx.setLineDash([]);
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(tie), Y(0), state.lit === 'tie' ? 6 : 4.5, 0, 7); ctx.fill();
    const right = X(tie) < (box.l + box.r) / 2;
    label(ctx, 'last tie', X(tie) + (right ? 6 : -6), box.b - 6, {align: right ? 'left' : 'right', colour: K[3], weight: 500});
    if (n < N) { ctx.fillStyle = INK; ctx.beginPath(); ctx.arc(X(n), Y(path[n]), 3.5, 0, 7); ctx.fill(); }
  });

  const outs = readout(el, [['blue', '<span class="k1">Blue</span> ahead'], ['ochre', '<span class="k2">Ochre</span> ahead'], ['tie', '<span class="k4">Last tie</span> at toss'], ['changes', 'Lead changes']]);
  const report = () => {
    const {ahead, tie, changes} = counts(), n = Math.max(1, state.shown);
    outs.blue.textContent = pct(ahead / n); outs.ochre.textContent = pct((state.shown - ahead) / n); outs.tie.textContent = String(tie); outs.changes.textContent = String(changes);
    el.dataset.shown = state.shown;
  };

  const run = animate(el, dt => {
    state.t += dt * RATE;
    const n = Math.min(N, Math.floor(state.t));
    if (n !== state.shown) { state.shown = n; report(); fig.redraw(); }
    return n < N;
  });
  const newGame = s => {
    state.seed = s; state.g = game(N, s); el.dataset.seed = s;
    state.t = 0; state.shown = 0; report(); fig.redraw(); run.start();
  };
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New game'});
  again.addEventListener('click', () => newGame(state.seed + 1));
  controls.append(again);
  report();

  return {
    set(o) { if (o.seed !== undefined) newGame(o.seed); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
