// "How unfair a fair game looks", figure 2: a histogram of 4,000 games of 200 tosses each, built a few hundred games
// per frame, against the arcsine density (green). Three programs: the fraction of the time blue is ahead, the time of
// the last tie as a fraction of the game, and a comparison without memory, where an independent coin decides who is
// ahead on each step. Bars are densities: the share of games in a bin divided by the width of the bin.
import {canvasIn, animate, choice, readout, axes, label, K, MUTED, LINE} from '../../article.mjs';
import {createExperiment, binEdges, lawBins, peakBins, coinBins} from '../engine-arcsine.mjs';
import {fractionAxis, densityCurve, pct, fill} from './arcsine.mjs';

export const GAMES = 4000, TOSSES = 200, BINS = 20;
const RATE = 2500;                      // games per second while it runs
const TITLES = {ahead: 'fraction of the game blue is ahead', tie: 'last tie ÷ length of the game', peak: 'time of the first peak ÷ length of the game', coin: 'fraction of steps the coin gave blue'};

export function build(el, {mode = 'ahead', seed = 1} = {}) {
  const state = {mode, seed, ex: null, lit: null, done: 0};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const controls = el.querySelector('.fig-controls');
  // the height of the plot comes from the exact law of the mode, so that it does not jump while the bars grow
  const top = () => {
    const m = state.mode === 'coin' ? coinBins(TOSSES, BINS) : state.mode === 'peak' ? peakBins(TOSSES / 2, BINS) : lawBins(TOSSES / 2, BINS);
    let t = 0; m.forEach((v, j) => { const [a, b] = binEdges(j, BINS); t = Math.max(t, v / (b - a)); });
    return Math.max(4.6, Math.ceil(t * 1.08));
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const box = {l: 36, r: w - 14, t: 14, b: h - 38}, y1 = top(), {X, Y} = axes(ctx, box, {x0: 0, x1: 1, y0: 0, y1});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    const step = y1 > 8 ? 2 : 1;
    for (let v = step; v <= y1; v += step) { ctx.beginPath(); ctx.moveTo(box.l, Y(v)); ctx.lineTo(box.r, Y(v)); ctx.stroke(); label(ctx, String(v), box.l - 6, Y(v) + 4, {align: 'right'}); }
    fractionAxis(ctx, box, X, {title: TITLES[state.mode]});
    label(ctx, 'density', box.l + 6, box.t + 10, {colour: MUTED});
    const ex = state.ex, lit = state.lit === 'ahead' || state.lit === 'tie';
    if (ex && ex.games) {
      ex.counts.forEach((c, j) => {
        const [a, b] = binEdges(j, BINS), d = c / ex.games / (b - a);
        ctx.fillStyle = fill(K[0], lit ? .75 : .55); ctx.fillRect(X(a) + .5, Y(Math.min(d, y1)), X(b) - X(a) - 1, Y(0) - Y(Math.min(d, y1)));
      });
    }
    densityCurve(ctx, box, X, Y, {width: state.lit === 'density' ? 3.4 : 2.2});
    const lx = state.mode === 'coin' ? .22 : .5;
    label(ctx, '1 / (π √(a (1 − a)))', X(lx), Y(1 / (Math.PI * Math.sqrt(lx * (1 - lx)))) - 10, {align: 'center', colour: K[2], size: 12.5});
  });

  const outs = readout(el, [['games', 'Games'], ['ends', 'At most 10 % or at least 90 %'], ['middle', 'Between 40 % and 60 %']]);
  const report = () => {
    const ex = state.ex;
    outs.games.textContent = ex.games.toLocaleString('en');
    outs.ends.textContent = pct(ex.ends / Math.max(1, ex.games));
    outs.middle.textContent = pct(ex.middle / Math.max(1, ex.games));
    el.dataset.games = ex.games; el.dataset.mode = state.mode; el.dataset.seed = state.seed;
  };

  const run = animate(el, dt => {
    const ex = state.ex;
    if (ex.games >= GAMES) return false;
    state.done += dt * RATE;
    const until = performance.now() + 8, target = Math.min(GAMES, Math.floor(state.done));
    while (ex.games < target && (dt > 1 || performance.now() < until)) ex.play(Math.min(50, target - ex.games));
    report(); fig.redraw();
    return ex.games < GAMES;
  });
  const restart = () => {
    state.ex = createExperiment({mode: state.mode, N: TOSSES, seed: state.seed, bins: BINS});
    state.ex.play(200); state.done = 200;                    // the first view already shows a few bars
    report(); fig.redraw(); run.start();
  };
  const picks = choice(controls, [['ahead', 'time ahead'], ['tie', 'last tie'], ['peak', 'time of peak'], ['coin', 'independent coin each step']], state.mode, v => { state.mode = v; restart(); }, 'What to count');
  const again = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: '↻ New sample'});
  again.addEventListener('click', () => { state.seed += 1; restart(); });
  controls.append(again);
  state.ex = createExperiment({mode: state.mode, N: TOSSES, seed: state.seed, bins: BINS});
  state.ex.play(200); state.done = 200;
  report();

  return {
    set(o) { if (o.mode) { state.mode = o.mode; picks.select(o.mode); } if (o.seed !== undefined) state.seed = o.seed; restart(); },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
