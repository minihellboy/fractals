// Clusters inside clusters: one Lévy flight of 20,000 steps with α = 1.2, and two zooms. Each zoom splits the window
// into 5 × 5 squares and enlarges the square that holds the most points (purple frame) by 5.
import {canvasIn, label, K, INK, MUTED, PAPER} from '../../article.mjs';
import {flight, zooms} from '../engine-levy.mjs';
import {button} from './levy.mjs';

export const STEPS = 20000, CELLS = 5;

export function build(el, {alpha = 1.2, seed = 1} = {}) {
  const state = {alpha, seed, path: null, windows: null, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="levy-panels">${[0, 1, 2].map(i => `<div class="fig-canvas" data-panel="${i}"></div>`).join('')}</div><div class="fig-controls"></div>`);
  const compute = () => { state.path = flight(STEPS, state.alpha, state.seed); state.windows = zooms(state.path.xs, state.path.ys, CELLS); };
  compute();

  const panels = [0, 1, 2].map(i => canvasIn(el.querySelector(`[data-panel="${i}"]`), 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {xs, ys} = state.path, {cx, cy, half} = state.windows[i], k = (w / 2) / half;
    const X = x => w / 2 + (x - cx) * k, Y = y => h / 2 - (y - cy) * k;
    ctx.save(); ctx.beginPath(); ctx.rect(0, 0, w, h); ctx.clip();
    // steps longer than a quarter of the window are drawn faint, so that the clusters stand out
    const far = (half / 2) ** 2;
    for (const [long, alpha] of [[true, .22], [false, .75]]) {
      ctx.strokeStyle = K[0]; ctx.globalAlpha = alpha; ctx.lineWidth = state.lit === 'path' ? 1.3 : .7; ctx.beginPath();
      for (let j = 1; j < xs.length; j++) {
        if (((xs[j] - xs[j - 1]) ** 2 + (ys[j] - ys[j - 1]) ** 2 > far) !== long) continue;
        ctx.moveTo(X(xs[j - 1]), Y(ys[j - 1])); ctx.lineTo(X(xs[j]), Y(ys[j]));
      }
      ctx.stroke();
    }
    ctx.globalAlpha = 1;
    if (i < 2) {
      const z = state.windows[i + 1];
      ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'zoom' ? 3.2 : 2;
      ctx.strokeRect(X(z.cx - z.half), Y(z.cy + z.half), 2 * z.half * k, 2 * z.half * k);
    }
    ctx.restore();
    const title = i === 0 ? 'the whole path' : `zoom × ${CELLS ** i}`, sub = `width ${Math.round(2 * half).toLocaleString('en')}`;
    ctx.fillStyle = PAPER; ctx.globalAlpha = .86;
    ctx.fillRect(4, 3, title.length * 7.2 + 12, 17);
    ctx.fillRect(4, h - 21, sub.length * 6.4 + 12, 17);
    ctx.globalAlpha = 1;
    label(ctx, title, 8, 16, {colour: INK, size: 12, weight: 500});
    label(ctx, sub, 8, h - 8, {colour: MUTED, size: 11});
  }));
  const controls = el.querySelector('.fig-controls');
  button(controls, '↻ New sample', () => { state.seed += 1; compute(); el.dataset.seed = state.seed; panels.forEach(p => p.redraw()); });
  el.dataset.seed = state.seed;

  return {
    set(o) { if (o.seed !== undefined) state.seed = o.seed; if (o.alpha !== undefined) state.alpha = o.alpha; compute(); el.dataset.seed = state.seed; panels.forEach(p => p.redraw()); },
    highlight(key) { state.lit = key; panels.forEach(p => p.redraw()); }
  };
}
