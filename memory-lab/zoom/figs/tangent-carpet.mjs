// Chapter 3: Zoom into McMullen's 2x3 carpet at the thickest (0, 0) vs thinnest (1, 1/2) place beside its weak tangent.
import {canvasIn, slider, choice, readout, label, K, INK, MUTED, LINE, PAPER} from '../../article.mjs';
import {fmt} from '../../book.mjs';
import {boxCounts} from '../../work/engine.mjs';
import {carpetDimensions, rasterCarpet, rasterCantor, rasterProduct} from '../engine.mjs';
import {MCMULLEN, paintRaster, thicken, windowExponent} from './shared.mjs';

const RES = 256, TRES = 243;
const dM = carpetDimensions(MCMULLEN);
const ACROSS = rasterCantor(2, MCMULLEN.used, TRES);
const TANGENTS = {
  thick: thicken(rasterProduct(ACROSS, rasterCantor(3, MCMULLEN.rows[0], TRES)), TRES),
  thin: thicken(rasterProduct(ACROSS, rasterCantor(3, MCMULLEN.rows[1], TRES)), TRES)
};

export function build(el, {place = 'thick', z = 2} = {}) {
  const state = {place, z};
  let curGrid = null, curExp = 0;
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);

  const recompute = () => {
    const s = 3 ** -state.z;
    curGrid = state.place === 'thick' ? rasterCarpet(MCMULLEN, 0, 0, s, RES) : rasterCarpet(MCMULLEN, 1 - s, .5 - s / 2, s, RES);
    curExp = windowExponent(boxCounts(curGrid, RES));
  };
  recompute();

  const fig = canvasIn(el.querySelector('.fig-canvas'), .58, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const pad = 12, gap = 16;
    const big = Math.min(h - 32, Math.floor((w - 2 * pad - gap) * .58));
    const small = Math.min(h - 32, w - 2 * pad - gap - big);

    paintRaster(ctx, curGrid, RES, {x: pad, y: 24, size: big});
    ctx.strokeStyle = K[1]; ctx.lineWidth = 1.6; ctx.strokeRect(pad, 24, big, big);
    label(ctx, `Window at ${state.place === 'thick' ? '(0, 0)' : '(1, ½)'} · × ${fmt(Math.round(3 ** state.z))}`, pad, 16, {colour: INK, size: 12, weight: 500});

    const rx = pad + big + gap;
    paintRaster(ctx, TANGENTS[state.place], TRES, {x: rx, y: 24, size: small}, {smooth: true});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(rx, 24, small, small);
    label(ctx, 'Weak tangent (limit)', rx, 16, {colour: MUTED, size: 12});
  });

  const controls = el.querySelector('.fig-controls');
  const pick = choice(controls, [['thick', 'Thickest (0, 0)'], ['thin', 'Thinnest (1, ½)']], state.place, v => {
    state.place = v; recompute(); fig.redraw(); report();
  }, 'Place to zoom');
  const sZ = slider(controls, {label: 'Magnification 3<sup><i>z</i></sup>', min: 0, max: 9, step: .25, value: state.z, play: 9,
    format: v => `× ${fmt(Math.round(3 ** v))}`,
    oninput: v => { state.z = v; recompute(); fig.redraw(); report(); }});

  const outs = readout(el, [['fit', 'Window exponent'], ['tan', 'Tangent dim<sub>H</sub>'], ['box', 'Carpet dim<sub>B</sub>']]);
  const report = () => {
    outs.fit.textContent = curExp.toFixed(2);
    outs.tan.textContent = (state.place === 'thick' ? dM.assouad : dM.lower).toFixed(3);
    outs.box.textContent = dM.box.toFixed(3);
  };
  report();

  return {
    set(o) {
      if (o.place !== undefined) { state.place = o.place; pick.select(o.place); }
      if (o.z !== undefined) { state.z = o.z; sZ.setValue(o.z); }
      recompute(); fig.redraw(); report();
    }
  };
}
