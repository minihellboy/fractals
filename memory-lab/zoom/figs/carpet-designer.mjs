// Chapter 4: Interactive Bedford–McMullen carpet designer with 4-dimension table and 3-panel tangent triptych.
import {canvasIn, choice, label, K, LINE, PAPER} from '../../article.mjs';
import {carpet, carpetDimensions, rasterCarpet, rasterCantor, rasterProduct} from '../engine.mjs';
import {paintRaster, thicken, setOwnCarpet} from './shared.mjs';

const DEFAULTS = {
  '2x3': [[0, 0], [0, 2], [1, 1]],
  '2x4': [[0, 0], [0, 1], [0, 3], [1, 2]],
  '3x4': [[0, 0], [0, 1], [0, 3], [1, 2], [2, 0], [2, 3]],
  '3x5': [[0, 0], [0, 2], [0, 4], [1, 1], [1, 3], [2, 2]]
};
const PRESETS = {
  mcmullen: {grid: '2x3', cells: [[0, 0], [0, 2], [1, 1]]},
  uniform: {grid: '2x3', cells: [[0, 0], [0, 2], [1, 0], [1, 1]]},
  rich: {grid: '3x4', cells: [[0, 0], [0, 1], [0, 3], [1, 2], [2, 0], [2, 3]]}
};
const RES = 216;

export function build(el, {preset = 'mcmullen'} = {}) {
  const kept = Object.fromEntries(Object.entries(DEFAULTS).map(([g, cells]) => [g, new Set(cells.map(c => c.join()))]));
  const state = {grid: PRESETS[preset]?.grid || '2x3'};
  if (PRESETS[preset]) kept[state.grid] = new Set(PRESETS[preset].cells.map(c => c.join()));

  el.insertAdjacentHTML('afterbegin', `
    <div class="fig-controls"></div>
    <div class="carpet-top">
      <div>
        <div class="fig-head"><b>Pattern</b><span class="carpet-count"></span></div>
        <div class="carpet-editor" role="group" aria-label="Cells of the pattern"></div>
      </div>
      <div>
        <table class="bar-table"><thead><tr><th scope="col">Dimension</th><th scope="col" class="bar-cell"><span class="sr-only">Bar</span></th><th scope="col">Value</th></tr></thead><tbody></tbody></table>
      </div>
    </div>
    <div class="carpet-triptych">
      <figure><div class="fig-canvas" data-pane="whole"></div><figcaption>The carpet</figcaption></figure>
      <figure><div class="fig-canvas" data-pane="thick"></div><figcaption class="cap-thick">Thickest tangent</figcaption></figure>
      <figure><div class="fig-canvas" data-pane="thin"></div><figcaption class="cap-thin">Thinnest tangent</figcaption></figure>
    </div>
  `);

  const editor = el.querySelector('.carpet-editor');
  const countEl = el.querySelector('.carpet-count');
  const tbody = el.querySelector('.bar-table tbody');
  const capThick = el.querySelector('.cap-thick');
  const capThin = el.querySelector('.cap-thin');

  let rasters = {whole: null, thick: null, thin: null};
  const makePane = (sel, smooth) => canvasIn(el.querySelector(sel), 1, (ctx, w, h) => {
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, w, h);
    const grid = rasters[sel.includes('whole') ? 'whole' : sel.includes('thick') ? 'thick' : 'thin'];
    if (!grid) return;
    const pad = 6, size = Math.min(w, h) - 2 * pad;
    paintRaster(ctx, grid, RES, {x: pad, y: pad, size}, {smooth});
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(pad, pad, size, size);
  });
  const panes = [makePane('[data-pane="whole"]', false), makePane('[data-pane="thick"]', true), makePane('[data-pane="thin"]', true)];

  function draw() {
    const [m, n] = state.grid.split('x').map(Number);
    const on = kept[state.grid];
    const c = carpet(m, n, [...on].map(k => k.split(',').map(Number)));
    const d = carpetDimensions(c);
    setOwnCarpet(c);

    editor.style.gridTemplateColumns = `repeat(${m}, auto)`;
    editor.innerHTML = Array.from({length: n}, (_, row) =>
      Array.from({length: m}, (_, i) => {
        const j = n - 1 - row;
        return `<button type="button" data-cell="${i},${j}" aria-pressed="${on.has(`${i},${j}`)}" aria-label="Column ${i + 1}, row ${j + 1}"></button>`;
      }).join('')
    ).join('');
    countEl.textContent = `${c.N} of ${m * n} cells · columns: ${c.counts.join(', ')}`;

    const rows = [
      ['Assouad', 'assouad', d.assouad, K[3]],
      ['Box', 'box', d.box, K[1]],
      ['Hausdorff', 'hausdorff', d.hausdorff, K[0]],
      ['Lower', 'lower', d.lower, K[2]]
    ];
    tbody.innerHTML = rows.map(([name, key, v, col]) =>
      `<tr><th scope="row">${name}</th><td class="bar-cell"><i class="bar" style="width:${(50 * v).toFixed(1)}%;background:${col}"></i></td><td data-dim="${key}">${v.toFixed(4)}</td></tr>`
    ).join('');

    const across = rasterCantor(m, c.used, RES);
    const densest = c.counts.indexOf(c.max), sparsest = c.counts.indexOf(c.min);
    rasters.whole = rasterCarpet(c, 0, 0, 1, RES);
    rasters.thick = thicken(rasterProduct(across, rasterCantor(n, c.rows[densest], RES)), RES);
    rasters.thin = thicken(rasterProduct(across, rasterCantor(n, c.rows[sparsest], RES)), RES);
    capThick.textContent = `Thickest tangent · dim ${d.assouad.toFixed(3)}`;
    capThin.textContent = `Thinnest tangent · dim ${d.lower.toFixed(3)}`;
    panes.forEach(p => p.redraw());
  }

  editor.addEventListener('click', e => {
    const cell = e.target.closest('[data-cell]'); if (!cell) return;
    const on = kept[state.grid], key = cell.dataset.cell;
    if (on.has(key)) { if (on.size > 1) on.delete(key); } else on.add(key);
    draw();
    editor.querySelector(`[data-cell="${key}"]`)?.focus();
  });

  const controls = el.querySelector('.fig-controls');
  const pickGrid = choice(controls, [['2x3', '2 × 3'], ['2x4', '2 × 4'], ['3x4', '3 × 4'], ['3x5', '3 × 5']], state.grid, v => {
    state.grid = v; draw();
  }, 'Grid');
  const resetBtn = Object.assign(document.createElement('button'), {type: 'button', className: 'fig-step', textContent: 'Reset grid ↻'});
  resetBtn.addEventListener('click', () => { kept[state.grid] = new Set(DEFAULTS[state.grid].map(c => c.join())); draw(); });
  controls.append(resetBtn);
  draw();

  return {
    set(o) {
      if (o.preset && PRESETS[o.preset]) {
        state.grid = PRESETS[o.preset].grid;
        kept[state.grid] = new Set(PRESETS[o.preset].cells.map(c => c.join()));
        pickGrid.select(state.grid);
      } else if (o.grid) {
        state.grid = o.grid; pickGrid.select(o.grid);
      }
      draw();
    }
  };
}
