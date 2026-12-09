// Chapter 3: Fixed vs roaming microscope on the Le Donne & Rajala (2015) set of runs.
import {canvasIn, slider, choice, readout, label, K, MUTED, LINE, PAPER} from '../../article.mjs';
import {runWindow, runSet} from '../engine.mjs';
import {superscript} from './shared.mjs';

const WHOLE = runSet(14);

export function build(el, {scope = 'fixed', k = 6} = {}) {
  const state = {scope, k};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .34, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const win = runWindow(state.scope, state.k);
    const left = Math.min(82, Math.floor(w * .16)), width = w - left - 14;
    const top = 16, bar = Math.max(20, Math.round(h * .16));
    const low = Math.round(h * .56), tall = Math.max(36, h - low - 16);

    // Top bar: the whole set
    ctx.fillStyle = K[0];
    for (const x of WHOLE) ctx.fillRect(left + x * width - .7, top, 1.4, bar);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    ctx.strokeRect(left, top, width, bar);
    ctx.strokeRect(left, low, width, tall);

    // Zoom trapezoid
    const a = left + win.lo * width, ww = Math.max(4, win.width * width);
    ctx.fillStyle = 'rgba(49,94,180,.07)';
    ctx.beginPath(); ctx.moveTo(a, top + bar); ctx.lineTo(a + ww, top + bar);
    ctx.lineTo(left + width, low); ctx.lineTo(left, low); ctx.closePath(); ctx.fill();
    ctx.strokeStyle = K[1]; ctx.lineWidth = 2;
    ctx.strokeRect(a - 1, top - 4, ww + 2, bar + 8);

    // Enlarged window
    ctx.fillStyle = K[0];
    for (const x of win.points) ctx.fillRect(left + x * (width - 1.5), low, 1.5, tall);

    label(ctx, 'The set', 10, top + bar / 2 + 4, {colour: MUTED, size: 12});
    label(ctx, 'Window', 10, low + tall / 2 + 4, {colour: K[1], size: 12, weight: 500});
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [['fixed', 'Fixed at 0'], ['roam', 'Following the runs']], state.scope, v => {
    state.scope = v; fig.redraw(); report();
  }, 'Microscope mode');
  const sK = slider(controls, {label: 'Level <i>k</i>', min: 1, max: 24, step: 1, value: state.k, play: 8,
    format: v => `<i>k</i> = ${v} · width ${state.scope === 'fixed' ? `2${superscript(1 - v)}` : `${v}·4${superscript(-v)}`}`,
    oninput: v => { state.k = v; fig.redraw(); report(); }});

  const outs = readout(el, [['gap', 'Largest gap in window'], ['limit', 'Limit picture']]);
  const report = () => {
    const win = runWindow(state.scope, state.k);
    sK.setValue(state.k);
    outs.gap.textContent = `${(100 * win.gap).toFixed(1)}% of the window`;
    outs.limit.textContent = state.scope === 'fixed' ? '0 and ½, ¼, ⅛, … · dim 0' : 'the segment [0, 1] · dim 1';
  };
  report();

  return {
    set(o) {
      if (o.scope !== undefined) { state.scope = o.scope; pick.select(o.scope); }
      if (o.k !== undefined) { state.k = o.k; sK.setValue(o.k); }
      fig.redraw(); report();
    }
  };
}
