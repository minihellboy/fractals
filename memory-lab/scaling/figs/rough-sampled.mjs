// "A curve rough at every scale", figure 6: the samples of W. Top: W over [0, 1] (blue) and its samples at x = j/m
// (ochre), joined by straight lines: what a program that stores the samples has. Bottom: the waves as the samples see
// them. Wave n is a bar of height aⁿ at the frequency that its samples show: at its true frequency bⁿ/2 if bⁿ < m
// (blue), folded below m/2 if not (red). Controls: m, and the ratio b.
import {canvasIn, slider, choice, readout, label, K, MUTED, LINE, RED, PAPER, SERIF} from '../../article.mjs';
import {partialSum, shownSample, frequency, aliasFrequency, resolvedBySamples, termsResolved} from '../engine-rough.mjs';
import {plotRange} from './rough.mjs';

const A = .7, N = 10;

export function build(el, {b = 3, m = 64} = {}) {
  const state = {b, m, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth > 700 ? .36 : .95, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {b, m} = state, wide = w / h > 1.8, l = 34, r = wide ? w * .58 : w - 12;
    // the curve and its samples
    const T = {t: 22, b: wide ? h - 34 : h * .53}, top = 1 / (1 - A) * 1.05, X = x => l + x * (r - l), Y = v => (T.t + T.b) / 2 - v / top * (T.b - T.t) / 2;
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, T.t, r - l, T.b - T.t);
    plotRange(ctx, x => partialSum(A, b, N, x), 0, 1, l, r, Y, {colour: K[0], width: state.lit === 'W' ? 2.2 : 1.1, alpha: state.lit === 'W' ? 1 : .75});
    const ys = Array.from({length: m + 1}, (_, j) => shownSample(A, b, N, 0, false, j, m));
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'h' ? 2.4 : 1.6; ctx.beginPath();
    ys.forEach((y, j) => j ? ctx.lineTo(X(j / m), Y(y)) : ctx.moveTo(X(0), Y(y))); ctx.stroke();
    const dot = Math.max(1.6, Math.min(4, (r - l) / m / 3));
    ctx.fillStyle = K[1]; ys.forEach((y, j) => { ctx.beginPath(); ctx.arc(X(j / m), Y(y), dot, 0, 7); ctx.fill(); });
    label(ctx, `W, sum of ${N} waves (b = ${b})`, l, T.t - 7, {colour: K[0]});
    label(ctx, `${m + 1} samples, step h = 1/${m}`, r, T.t - 7, {align: 'right', colour: K[1]});
    label(ctx, '0', X(0), T.b + 14, {align: 'center', size: 11}); label(ctx, '1', X(1), T.b + 14, {align: 'center', size: 11});
    label(ctx, 'x', X(.5), T.b + 14, {align: 'center', font: SERIF, size: 14});

    // the waves as the samples see them (group waves that land on the same seen frequency)
    const P = wide ? {l: r + 42, r: w - 12, t: 22, b: h - 34} : {l, r: w - 12, t: h * .64, b: h - 34};
    const PX = v => P.l + v / (m / 2) * (P.r - P.l), PY = v => P.b - v / 1.08 * (P.b - P.t);
    ctx.strokeStyle = LINE; ctx.strokeRect(P.l, P.t, P.r - P.l, P.b - P.t);
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'nyq' ? 2.6 : 1.4; ctx.setLineDash([4, 3]); ctx.beginPath(); ctx.moveTo(P.r, P.t); ctx.lineTo(P.r, P.b); ctx.stroke(); ctx.setLineDash([]);
    const bw = Math.max(3, Math.min(9, (P.r - P.l) / 40));
    const byFreq = new Map();
    for (let n = 0; n < N; n++) {
      const ok = resolvedBySamples(b, n, m), fa = aliasFrequency(frequency(b, n), m), key = Math.round(fa * 1000);
      if (!byFreq.has(key)) byFreq.set(key, {fa, ok: [], bad: []});
      byFreq.get(key)[ok ? 'ok' : 'bad'].push(n);
    }
    const labels = [];
    for (const g of byFreq.values()) {
      const both = g.ok.length > 0 && g.bad.length > 0, base = Math.min(P.r - bw / 2, Math.max(P.l + bw / 2, PX(g.fa)));
      for (const [list, isOk, dx] of [[g.ok, true, both ? -bw * .55 : 0], [g.bad, false, both ? bw * .55 : 0]]) {
        if (!list.length) continue;
        const x = Math.min(P.r - bw / 2, Math.max(P.l + bw / 2, base + dx)), topN = list[0];
        ctx.fillStyle = isOk ? K[0] : RED; ctx.globalAlpha = isOk ? .85 : .7;
        ctx.fillRect(x - bw / 2, PY(A ** topN), bw, P.b - PY(A ** topN)); ctx.globalAlpha = 1;
        if (list.length > 1) {
          ctx.strokeStyle = PAPER; ctx.lineWidth = 1;
          for (let i = 1; i < list.length; i++) { const y = PY(A ** list[i]); ctx.beginPath(); ctx.moveTo(x - bw / 2, y); ctx.lineTo(x + bw / 2, y); ctx.stroke(); }
        }
        labels.push({x, y: PY(A ** topN) - 4, text: list.join(','), colour: isOk ? K[0] : RED});
      }
    }
    labels.sort((a, b) => a.x - b.x);
    for (let i = 0; i < labels.length; i++) {
      const cur = labels[i], halfW = cur.text.length * 3.1;
      let align = 'center', lx = cur.x;
      if (lx - halfW < P.l + 2) { align = 'left'; lx = P.l + 2; }
      else if (lx + halfW > P.r - 2) { align = 'right'; lx = P.r - 2; }
      let ly = cur.y;
      for (let j = 0; j < i; j++) {
        const p = labels[j];
        if (Math.abs(lx - p.lx) < (cur.text.length + p.text.length) * 3.2 + 4 && Math.abs(ly - p.ly) < 11) ly = Math.max(P.t + 22, p.ly - 11);
      }
      cur.lx = lx; cur.ly = ly;
      label(ctx, cur.text, lx, ly, {align, size: 10.5, colour: cur.colour});
    }
    label(ctx, 'height aⁿ of wave n', P.l + 6, P.t + 13, {colour: state.lit === 'a' ? K[1] : MUTED, weight: state.lit === 'a' ? 600 : '', size: 11});
    label(ctx, '0', P.l, P.b + 14, {align: 'center', size: 11});
    label(ctx, `m/2 = ${m / 2}`, P.r, P.b + 14, {align: 'right', size: 11, colour: K[3]});
    label(ctx, 'frequency the samples show →', P.r, P.b + 28, {align: 'right', size: 11});
  });

  const outs = readout(el, [['ok', 'Waves the samples follow'], ['bad', 'Waves folded back']]);
  const report = () => { const k = termsResolved(state.b, N, state.m); outs.ok.textContent = `${k} of ${N}`; outs.bad.textContent = String(N - k); };
  const controls = el.querySelector('.fig-controls');
  const ms = slider(controls, {label: 'Samples per unit <i class="k2">m</i> = 1/<i class="k2">h</i>', min: 4, max: 160, step: 1, value: state.m, format: String,
    oninput: v => { state.m = v; report(); fig.redraw(); }});
  const picks = choice(controls, [[2, '<i>b</i> = 2'], [3, '3']], state.b, v => { state.b = Number(v); report(); fig.redraw(); }, 'Ratio b');
  report();

  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);     // the caption under the controls
  return {
    set(o) {
      if (o.b !== undefined) { state.b = o.b; picks.select(o.b); }
      if (o.m !== undefined) { state.m = o.m; ms.setValue(o.m); }
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
