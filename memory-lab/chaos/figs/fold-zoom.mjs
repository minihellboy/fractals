// "Stretch and fold": zoom into one strand of the attractor. Four panels: the whole attractor, then Hénon's three
// frames (his Figures 4, 5 and 6), each 10 times smaller than the one before and drawn with equal scales on both
// axes. One long run of the loop is counted into all four at once, a slice per animation frame, while the figure is
// on the screen. A pixel with more states is darker. The dashed box in each panel is the next panel.
import {canvasIn, readout, label, isVisible, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {HENON, HENON_FRAMES, henonFixedPoints, henonEigenvectors, accumulate, settle} from '../engine-fold.mjs';

export const TOTAL = 5e7;
export const VIEWS = [[-1.5, 1.5, -.6, .6], ...HENON_FRAMES];
const RW = 640, RH = 256, SLICE = 400000;
const TITLES = ['the whole attractor', '20 × larger', '200 × larger', '2,000 × larger'];
const fmt = n => Math.round(n).toLocaleString('en-US');
const [FP] = henonFixedPoints();
const DIRS = henonEigenvectors(FP[0]);

export function build(el, {lit = -1} = {}) {
  const state = {lit, hl: null};
  const rasters = VIEWS.map(([x0, x1, y0, y1]) => ({x0, x1, y0, y1, w: RW, h: RH, counts: new Uint32Array(RW * RH), hits: 0}));
  const layers = VIEWS.map(() => Object.assign(document.createElement('canvas'), {width: RW, height: RH}));
  const [sx, sy] = settle('henon', HENON);
  const orbit = {x: sx, y: sy, n: 0};

  el.insertAdjacentHTML('afterbegin', `<div class="fold-zoom-grid">${VIEWS.map(([x0, x1], i) => {
    const digits = Math.max(1, Math.ceil(-Math.log10(x1 - x0)) + 1), num = v => v.toFixed(digits).replace('-', '−');
    return `<div class="fold-zoom-cell"><p class="fold-zoom-title"><b>${TITLES[i]}</b><span><i>x</i> from ${num(x0)} to ${num(x1)}</span></p><div class="fig-canvas"></div></div>`;
  }).join('')}</div>`);
  const cells = [...el.querySelectorAll('.fold-zoom-cell')];
  const paint = i => {
    const r = rasters[i], c = layers[i].getContext('2d'), img = c.createImageData(RW, RH), d = img.data;
    let top = 1, used = 0; for (const v of r.counts) { if (v > top) top = v; if (v) used++; }
    const log = Math.log(top + 1), grow = used < 2500 ? 1 : 0;
    for (let j = 0; j < r.counts.length; j++) {
      const v = r.counts[j]; if (!v) continue;
      const alpha = Math.round(255 * Math.min(1, .45 + .55 * Math.log(v + 1) / log)), x = j % RW, y = (j - x) / RW;
      for (let dy = -grow; dy <= grow; dy++) for (let dx = -grow; dx <= grow; dx++) {
        const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= RW || Y >= RH) continue;
        const at = 4 * (Y * RW + X); d[at] = 49; d[at + 1] = 94; d[at + 2] = 180; if (d[at + 3] < alpha) d[at + 3] = alpha;
      }
    }
    c.putImageData(img, 0, 0);
  };
  const figs = [...el.querySelectorAll('.fold-zoom-grid .fig-canvas')].map((box, i) => {
    const f = canvasIn(box, .4, (ctx, w, h) => {
      ctx.clearRect(0, 0, w, h);
      const [x0, x1, y0, y1] = VIEWS[i], P = {l: 0, r: w, t: 0, b: h};
      const X = x => P.l + (x - x0) / (x1 - x0) * (P.r - P.l), Y = y => P.b - (y - y0) / (y1 - y0) * (P.b - P.t);
      ctx.drawImage(layers[i], P.l, P.t, P.r - P.l, P.b - P.t);
      const on = state.lit === i;
      ctx.strokeStyle = on ? INK : LINE; ctx.lineWidth = on ? 3 : 1; ctx.strokeRect(P.l + .5, P.t + .5, P.r - P.l - 1, P.b - P.t - 1);
      cells[i].classList.toggle('is-lit', on);
      ctx.save(); ctx.beginPath(); ctx.rect(P.l, P.t, P.r - P.l, P.b - P.t); ctx.clip();
      // the stretched and the squeezed direction at the fixed point
      if (state.hl === 'stretch' || state.hl === 'squeeze') {
        const [{dir: q}, {dir: s}] = DIRS, d = state.hl === 'stretch' ? s : q, L = (x1 - x0) * .45;
        ctx.strokeStyle = K[2]; ctx.lineWidth = 2.4; ctx.beginPath(); ctx.moveTo(X(FP[0] - L * d[0]), Y(FP[1] - L * d[1])); ctx.lineTo(X(FP[0] + L * d[0]), Y(FP[1] + L * d[1])); ctx.stroke();
      }
      // the next frame
      if (i < 3) {
        const [a0, a1, b0, b1] = VIEWS[i + 1], cx = (X(a0) + X(a1)) / 2, cy = (Y(b0) - Y(b1)) / 2 + Y(b1), hw = Math.max(6, (X(a1) - X(a0)) / 2), hh = Math.max(6 * .4, (Y(b0) - Y(b1)) / 2), next = state.lit === i + 1;
        ctx.setLineDash(next ? [] : [4, 3]); ctx.strokeStyle = INK; ctx.lineWidth = next ? 2.5 : 1.2; ctx.strokeRect(cx - hw, cy - hh, 2 * hw, 2 * hh); ctx.setLineDash([]);
      }
      // the fixed point
      ctx.strokeStyle = K[3]; ctx.lineWidth = state.hl === 'fp' ? 2.6 : 1.6; ctx.beginPath(); ctx.arc(X(FP[0]), Y(FP[1]), state.hl === 'fp' ? 8 : 5, 0, 7); ctx.stroke();
      ctx.restore();
    });
    f.canvas.style.cursor = 'pointer';
    f.canvas.addEventListener('click', () => { state.lit = state.lit === i ? -1 : i; figs.forEach(g => g.redraw()); });
    return f;
  });
  const outs = readout(el, [['n', 'Passes counted'], ['hits', 'States in the smallest frame']]);
  const report = () => { outs.n.textContent = fmt(orbit.n); outs.hits.textContent = fmt(rasters[3].hits); el.dataset.state = orbit.n >= TOTAL ? 'done' : 'counting'; };
  let shown = 0, active = false;
  const redraw = () => { rasters.forEach((_, i) => paint(i)); figs.forEach(f => f.redraw()); };
  const slice = () => {
    if (!isVisible(el)) { active = false; return; }
    const until = performance.now() + 10;
    while (orbit.n < TOTAL && performance.now() < until) accumulate('henon', HENON, orbit, Math.min(SLICE, TOTAL - orbit.n), rasters);
    const now = performance.now(), done = orbit.n >= TOTAL;
    if (done || now - shown > 180) { shown = now; redraw(); }
    report();
    if (!done) requestAnimationFrame(slice); else active = false;
  };
  report();
  el.addEventListener('onscreen', () => { if (orbit.n < TOTAL && !active) { active = true; requestAnimationFrame(slice); } });
  return {
    set(o) { if (o.lit !== undefined) { state.lit = o.lit; figs.forEach(f => f.redraw()); } },
    highlight(key) { state.hl = key; figs.forEach(f => f.redraw()); }
  };
}
