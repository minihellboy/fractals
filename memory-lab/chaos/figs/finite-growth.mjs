// "Chaos on a computer": how long the loop is, against the number of bits b, on a logarithmic scale. For each b
// from 8 to 30, 24 runs from random starts. Purple dots: the loop length p of each run. Purple line: the mean loop;
// blue line: the mean tail. Green dashes: √(πN/8), the mean tail and the mean loop of a random map of N states
// (Flajolet and Odlyzko). The grey bars under the plot count the runs that end at the state 0. Controls: the map
// (the rounded logistic map at r = 4, or a new random map for each run) and the chosen b, whose column is ochre.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, SERIF, SANS} from '../../article.mjs';
import {B_MIN, B_MAX, sampleRuns, states, randomMapEstimate} from '../engine-finite.mjs';

const COUNT = 24, Y_MAX = 18, fmt = n => Math.round(n).toLocaleString('en-US');
const sup = n => String(n).replace(/[0-9]/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const cache = {};
// the runs of one map for every b, computed once
export function table(map) {
  if (!cache[map]) cache[map] = Array.from({length: B_MAX - B_MIN + 1}, (_, i) => {
    const bits = B_MIN + i, runs = sampleRuns(map, bits, COUNT), mean = key => runs.reduce((s, r) => s + r[key], 0) / runs.length;
    return {bits, runs, tail: mean('tail'), period: mean('period'), zero: runs.filter(r => r.toZero).length, N: states(map, bits)};
  });
  return cache[map];
}

export function build(el, {map = 'logistic', bits = 19} = {}) {
  const state = {map, bits, shown: 0, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const geometry = (w, h) => ({l: 44, r: w - 12, t: 14, b: h - 74, zt: h - 50, zb: h - 26});

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .95 : .74, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const g = geometry(w, h), rows = table(state.map), k = Math.min(rows.length, Math.floor(state.shown));
    const X = b => g.l + (b - B_MIN + .5) / (B_MAX - B_MIN + 1) * (g.r - g.l), Y = v => g.b - Math.min(Y_MAX, Math.log2(Math.max(1, v))) / Y_MAX * (g.b - g.t);
    const cw = (g.r - g.l) / (B_MAX - B_MIN + 1);
    // the chosen column
    ctx.fillStyle = state.lit === 'b' ? 'rgba(161,76,35,.2)' : 'rgba(161,76,35,.1)'; ctx.fillRect(X(state.bits) - cw / 2, g.t, cw, g.zb - g.t);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1;
    for (let e = 0; e <= Y_MAX; e += 4) { ctx.beginPath(); ctx.moveTo(g.l, Y(2 ** e)); ctx.lineTo(g.r, Y(2 ** e)); ctx.stroke(); if (e) { label(ctx, String(e), g.l - 6, Y(2 ** e) - 1, {align: 'right', size: 9.5}); ctx.font = `9.5px ${SANS}`; label(ctx, '2', g.l - 7 - ctx.measureText(String(e)).width, Y(2 ** e) + 5, {align: 'right', size: 12}); } else label(ctx, '1', g.l - 6, Y(1) + 4, {align: 'right', size: 12}); }
    ctx.strokeRect(g.l, g.t, g.r - g.l, g.b - g.t);
    for (let b = 8; b <= (w < 600 ? 26 : 28); b += w < 520 ? 4 : 2) label(ctx, String(b), X(b), g.zb + 16, {align: 'center', size: 11});
    label(ctx, w < 560 ? 'b →' : 'bits b →', g.r, g.zb + 16, {align: 'right', colour: K[1]});
    // the random-map estimate
    ctx.setLineDash([6, 4]); ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'est' ? 3 : 1.6; ctx.beginPath();
    rows.forEach((o, i) => { const y = Y(randomMapEstimate(o.N)); i ? ctx.lineTo(X(o.bits), y) : ctx.moveTo(X(o.bits), y); }); ctx.stroke(); ctx.setLineDash([]);
    const last = rows.at(-1); label(ctx, '√(πN/8)', X(last.bits) - 4, Y(randomMapEstimate(last.N)) - 9, {align: 'right', colour: K[2], font: SERIF, size: 14});
    // one dot per run: its loop length
    for (let i = 0; i < k; i++) rows[i].runs.forEach((r, j) => {
      ctx.fillStyle = K[3]; ctx.globalAlpha = state.lit === 'p' ? .8 : .42;
      ctx.beginPath(); ctx.arc(X(rows[i].bits) + (j / (COUNT - 1) - .5) * cw * .55, Y(r.period), 2.3, 0, 7); ctx.fill();
    });
    ctx.globalAlpha = 1;
    // the means
    for (const [key, colour, lit] of [['tail', K[0], 't'], ['period', K[3], 'p']]) {
      ctx.strokeStyle = colour; ctx.lineWidth = state.lit === lit ? 3.2 : 2; ctx.beginPath();
      for (let i = 0; i < k; i++) { const x = X(rows[i].bits), y = Y(rows[i][key]); i ? ctx.lineTo(x, y) : ctx.moveTo(x, y); }
      ctx.stroke();
      for (let i = 0; i < k; i++) { ctx.fillStyle = colour; ctx.beginPath(); ctx.arc(X(rows[i].bits), Y(rows[i][key]), 3.4, 0, 7); ctx.fill(); }
    }
    label(ctx, 'mean tail t', g.l + 10, g.t + 18, {colour: K[0], weight: 500});
    label(ctx, 'mean loop p (dots: each run)', g.l + 10, g.t + 36, {colour: K[3], weight: 500});
    // the runs that end at 0
    ctx.strokeStyle = LINE; ctx.strokeRect(g.l, g.zt, g.r - g.l, g.zb - g.zt);
    for (let i = 0; i < k; i++) { const z = rows[i].zero / COUNT; ctx.fillStyle = MUTED; ctx.fillRect(X(rows[i].bits) - cw * .3, g.zb - z * (g.zb - g.zt), cw * .6, z * (g.zb - g.zt)); }
    label(ctx, 'runs that end at 0', g.l + 6, g.zt - 5, {size: 11});
  });

  const outs = readout(el, [['N', 'States <i>N</i>'], ['m', 'Mean <i class="k1">t</i> · <i class="k4">p</i>'], ['z', 'End at 0']]);
  const report = () => {
    const o = table(state.map).find(r => r.bits === state.bits);
    outs.N.textContent = state.map === 'logistic' ? `2${sup(o.bits)} + 1` : `2${sup(o.bits)}`;
    outs.m.textContent = `${fmt(o.tail)} · ${fmt(o.period)} (√(πN/8) = ${fmt(randomMapEstimate(o.N))})`;
    outs.z.textContent = `${o.zero} of ${COUNT}`;
  };
  const anim = animate(el, dt => { state.shown += dt * 14; fig.redraw(); return state.shown < B_MAX - B_MIN + 1; });
  const controls = el.querySelector('.fig-controls');
  const bs = slider(controls, {label: 'Bits <i class="k2">b</i>', min: B_MIN, max: B_MAX, step: 1, value: state.bits, format: v => `b = ${v}`, oninput: v => { state.bits = v; report(); fig.redraw(); }});
  const picks = choice(controls, [['logistic', 'Rounded logistic, r = 4'], ['random', 'Random map']], state.map, v => { state.map = v; report(); state.shown = 0; anim.start(); }, 'Map');
  // point or tap a column to choose its b
  const canvas = fig.canvas;
  const pickCol = e => {
    const rect = canvas.getBoundingClientRect(), g = geometry(rect.width, rect.height), b = B_MIN + Math.floor((e.clientX - rect.left - g.l) / (g.r - g.l) * (B_MAX - B_MIN + 1));
    if (b >= B_MIN && b <= B_MAX && b !== state.bits) { state.bits = b; bs.setValue(b); report(); fig.redraw(); el.dispatchEvent(new Event('input', {bubbles: true})); }
  };
  canvas.addEventListener('pointermove', pickCol);
  canvas.addEventListener('pointerdown', pickCol);
  report();
  el.addEventListener('onscreen', () => { if (!state.shown) anim.start(); });
  return {
    set(o) {
      const changed = o.map && o.map !== state.map;
      if (o.map) { state.map = o.map; picks.select(o.map); }
      if (o.bits !== undefined) { state.bits = o.bits; bs.setValue(o.bits); }
      report(); if (changed) { state.shown = 0; anim.start(); } else fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
