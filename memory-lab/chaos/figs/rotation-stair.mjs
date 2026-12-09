// The devil's staircase: the rotation number ρ of the circle map against the step Ω, for one bend K. Each of the
// columns runs the program; a column whose program settles on a loop of length q is on the step p/q (purple).
// Slider: K. Buttons: the whole range or a window between two steps. Point at the plot to read one column.
// The last reading adds the exact widths of the steps with q ≤ 16 (engine: coverage).
import {canvasIn, animate, slider, choice, readout, axes, label, K, INK, MUTED, LINE, FAINT, SERIF} from '../../article.mjs';
import {staircase, coverage, rotationNumber} from '../engine-rotation.mjs';
import {verdict, rhoText, loopText} from './rotation-bend.mjs';

// The windows: [from, to, button text]. Their ends lie just inside the steps named, at K = 1.
export const VIEWS = {
  whole: [0, 1, '0 to 1'],
  a: [.355, .475, 'between 1/3 and 1/2'],
  b: [.362, .4075, 'between 1/3 and 2/5'],
  c: [.3885, .4045, 'between 3/8 and 2/5']
};
const COLS = 720;

export function build(el, {K: bend = 1, view = 'whole', omega = .36} = {}) {
  const state = {K: bend, view, omega, lit: null};
  const rho = new Float64Array(COLS).fill(NaN), cyc = new Array(COLS).fill(null);
  let grid = null, cover = null, covered = null, yr = [0, 1];
  const range = () => VIEWS[state.view];
  const restart = () => {
    const [from, to] = range(), whole = state.view === 'whole';
    grid = staircase(state.K, from, to, COLS, whole ? {steps: 1200, transient: 400, qMax: 120} : {steps: 4000, transient: 1500, qMax: 200});
    yr = whole ? [0, 1] : (() => { const a = rotationNumber(from, state.K, {steps: 20000, transient: 2000}), b = rotationNumber(to, state.K, {steps: 20000, transient: 2000}), p = (b - a) * .04; return [a - p, b + p]; })();
    if (!(state.omega >= from && state.omega <= to)) state.omega = (from + to) / 2;
  };
  const restartCover = () => { cover = coverage(state.K, 16); covered = null; };
  restart(); restartCover();
  rho.fill(NaN); cyc.fill(null);

  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  let plot = null;

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 560 ? .8 : .36, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const [from, to] = range(), whole = state.view === 'whole';
    const box = {l: 52, r: w - 14, t: 14, b: h - 36}, A = axes(ctx, box, {x0: from, x1: to, y0: yr[0], y1: yr[1]});
    plot = {box, A};
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(box.l, box.t, box.r - box.l, box.b - box.t);
    const f = (v, d) => whole ? String(v) : v.toFixed(d);
    const xt = whole ? [0, .25, .5, .75, 1] : [from, (from + to) / 2, to], yt = whole ? [0, .25, .5, .75, 1] : [yr[0], (yr[0] + yr[1]) / 2, yr[1]];
    xt.forEach((v, i) => label(ctx, f(v, 4), A.X(v), box.b + 15, {align: i === 0 ? 'left' : i === xt.length - 1 ? 'right' : 'center', size: 11}));
    for (const v of yt) label(ctx, f(v, 3), box.l - 6, A.Y(v) + 4, {align: 'right', size: 11});
    label(ctx, 'step Ω →', box.r, h - 3, {align: 'right', size: 12, colour: K[1], weight: state.lit === 'Omega' ? '600' : ''});
    label(ctx, 'ρ', box.l + 8, box.t + 16, {font: SERIF, size: 17, colour: K[2]});
    ctx.save(); ctx.beginPath(); ctx.rect(box.l, box.t, box.r - box.l, box.b - box.t); ctx.clip();
    // K = 0: the diagonal ρ = Ω
    ctx.setLineDash([5, 5]); ctx.strokeStyle = MUTED; ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(A.X(from), A.Y(from)); ctx.lineTo(A.X(to), A.Y(to)); ctx.stroke(); ctx.setLineDash([]);
    const xOf = i => box.l + (i + .5) / COLS * (box.r - box.l);
    // the rotation number
    ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'rho' ? 2.6 : 1.6; ctx.beginPath(); let on = false;
    for (let i = 0; i < COLS; i++) { if (Number.isNaN(rho[i])) { on = false; continue; } const y = A.Y(rho[i]); on ? ctx.lineTo(xOf(i), y) : ctx.moveTo(xOf(i), y); on = true; }
    ctx.stroke();
    // the steps: runs of columns on the same loop
    const runs = [];
    for (let i = 0; i < COLS;) {
      const c = cyc[i]; let j = i + 1;
      if (c) { while (j < COLS && cyc[j] && cyc[j].p * c.q === cyc[j].q * c.p) j++; runs.push({p: c.p, q: c.q, a: i, b: j - 1}); }
      i = j;
    }
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'q' ? 5 : 3.4; ctx.lineCap = 'butt';
    for (const run of runs) { const y = A.Y(run.p / run.q); ctx.beginPath(); ctx.moveTo(xOf(run.a) - 1, y); ctx.lineTo(xOf(run.b) + 1, y); ctx.stroke(); }
    ctx.restore();
    // labels on the widest steps, without overlaps
    const placed = [];
    for (const run of [...runs].sort((x, y) => (y.b - y.a) - (x.b - x.a))) {
      const x = (xOf(run.a) + xOf(run.b)) / 2, wpx = xOf(run.b) - xOf(run.a), text = `${run.p}/${run.q}`, half = text.length * 3.6 + 3;
      if (wpx < 6 || placed.some(([a, b]) => x + half > a && x - half < b) || placed.length > 16) continue;
      const y = A.Y(run.p / run.q) - 7;
      if (y < box.t + 10 || x - half < box.l || x + half > box.r) continue;
      placed.push([x - half, x + half]);
      label(ctx, text, x, y, {align: 'center', size: 11.5, colour: K[3], weight: 500});
    }
    // the chosen column
    if (state.omega >= from && state.omega <= to) {
      const x = A.X(state.omega);
      ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'Omega' ? 2.4 : 1.2; ctx.beginPath(); ctx.moveTo(x, box.t); ctx.lineTo(x, box.b); ctx.stroke();
    }
    label(ctx, `K = ${state.K.toFixed(2)}`, box.r - 8, box.b - 10, {align: 'right', size: 13, colour: K[1], font: SERIF});
  });

  const outs = readout(el, [['omega', 'Step <i class="k2">Ω</i>'], ['rho', '<i class="k3">ρ</i>'], ['cover', 'Steps with <i>q</i> ≤ 16 cover']]);
  const reportColumn = () => {
    const v = verdict(state.omega, state.K);
    outs.omega.textContent = state.omega.toFixed(4);
    outs.rho.textContent = `${rhoText(v)}${v.cycle ? `, ${loopText(v)}` : ''}`;
  };
  const reportCover = () => { outs.cover.textContent = covered === null ? 'computing…' : `${(100 * covered).toFixed(1)} % of 0 ≤ Ω ≤ 1`; };

  let coverTimer = 0;
  const run = animate(el, dt => {
    const ms = dt > 100 ? Infinity : 12;
    if (!grid.done) { grid.advance(ms); for (let i = 0; i < COLS; i++) if (!Number.isNaN(grid.rho[i])) { rho[i] = grid.rho[i]; cyc[i] = grid.cycle[i]; } }
    if (covered === null && cover) { if (cover.advance(dt > 100 ? Infinity : 10) >= 1) { covered = cover.result().covered; reportCover(); } }
    fig.redraw();
    return !(grid.done && (covered !== null || !cover));
  });

  const controls = el.querySelector('.fig-controls');
  const ks = slider(controls, {label: 'Bend <i class="k2">K</i>', min: 0, max: 1, step: .01, value: state.K, format: v => v.toFixed(2), play: 8,
    oninput: v => {
      state.K = v; restart(); reportColumn();
      const playing = el.querySelector('.play-button')?.getAttribute('aria-pressed') === 'true';
      clearTimeout(coverTimer);
      if (playing) {
        // While ▷ sweeps K rapidly, show 'computing…' and recompute once playback settles.
        cover = null; covered = null; reportCover();
        coverTimer = setTimeout(() => { restartCover(); reportCover(); run.start(); }, 180);
      } else {
        restartCover(); reportCover();
      }
      run.start();
    }});
  const views = choice(controls, Object.entries(VIEWS).map(([k, [, , t]]) => [k, t]), state.view, v => { state.view = v; rho.fill(NaN); cyc.fill(null); restart(); reportColumn(); fig.redraw(); run.start(); }, 'Window of Ω');
  reportColumn(); reportCover();

  // point at a column to read it
  const pick = e => {
    if (!plot) return;
    const rect = fig.canvas.getBoundingClientRect(), x = e.clientX - rect.left;
    if (x < plot.box.l || x > plot.box.r) return;
    state.omega = plot.A.invX(x); reportColumn(); fig.redraw();
  };
  fig.canvas.addEventListener('pointermove', pick);
  fig.canvas.addEventListener('pointerdown', pick);
  el.addEventListener('onscreen', () => run.start());

  return {
    set(o) {
      let fresh = false;
      if (o.K !== undefined) { ks.setValue(o.K); if (o.K !== state.K) { clearTimeout(coverTimer); state.K = o.K; restartCover(); fresh = true; } }
      if (o.view && o.view !== state.view) { state.view = o.view; views.select(o.view); rho.fill(NaN); cyc.fill(null); fresh = true; }
      if (fresh) restart();
      if (o.omega !== undefined) state.omega = o.omega;
      reportColumn(); reportCover(); fig.redraw(); run.start();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
