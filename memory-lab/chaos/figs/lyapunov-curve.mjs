// λ against r, under the bifurcation diagram with the same r across. Top: for each column r, the states the run
// keeps visiting (passes 500 to 799 from 0.3). Bottom: λ for that r, the average of ln|f′| over 1,500 passes.
// Above 0 the area is ochre (an error grows), below 0 blue (the run converges or loops). The ochre line is the
// chosen r; its readings use 10,000 passes.
import {canvasIn, animate, slider, readout, label, K, INK, MUTED, LINE, FAINT, PAPER, SERIF} from '../../article.mjs';
import {curveMaker, lyapunov, findCycle, stepsPerDigit} from '../engine-lyapunov.mjs';

const R0 = 2.8, R1 = 4, LO = -1.5, HI = 1, BLUE = [49, 94, 180], WASH = [255, 254, 250];

export function build(el, {r = 3.7} = {}) {
  const state = {r, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div><div class="fig-controls"></div>`);
  const off = document.createElement('canvas');
  let g = null, maker = null, img = null, painted = 0, tick = null;

  const layout = (w, h) => {
    const l = 46, r = w - 12, t = 22, mid = Math.round(h * .44), b = h - 34;
    return {w, h, l, r, t, stripB: mid, plotT: mid + 22, b, cols: Math.max(20, Math.min(1400, Math.round(r - l))), rows: Math.max(20, Math.round(mid - t))};
  };
  const start = () => {
    maker = curveMaker(R0, R1, g.cols, {rows: g.rows});
    off.width = g.cols; off.height = g.rows; img = off.getContext('2d').createImageData(g.cols, g.rows); painted = 0;
    for (let i = 0; i < img.data.length; i += 4) { img.data[i] = WASH[0]; img.data[i + 1] = WASH[1]; img.data[i + 2] = WASH[2]; img.data[i + 3] = 255; }
    tick?.start();
  };
  const paint = () => {
    const {count, rows, strip} = maker, out = img.data;
    for (let i = painted; i < maker.done; i++) for (let j = 0; j < rows; j++) {
      const a = Math.min(.9, Math.sqrt(strip[j * count + i] / 4) * .5), o = 4 * (j * count + i);
      out[o] = WASH[0] + (BLUE[0] - WASH[0]) * a; out[o + 1] = WASH[1] + (BLUE[1] - WASH[1]) * a; out[o + 2] = WASH[2] + (BLUE[2] - WASH[2]) * a; out[o + 3] = 255;
    }
    painted = maker.done; off.getContext('2d').putImageData(img, 0, 0);
  };

  const draw = (ctx, w, h) => {
    const fresh = !g || g.w !== w || g.h !== h;
    if (fresh) g = layout(w, h);
    ctx.clearRect(0, 0, w, h);
    const {l, r, t, stripB, plotT, b} = g, X = v => l + (v - R0) / (R1 - R0) * (r - l), Y = v => b - (Math.max(LO, Math.min(HI, v)) - LO) / (HI - LO) * (b - plotT);
    // top: the bifurcation diagram
    ctx.fillStyle = PAPER; ctx.fillRect(l, t, r - l, stripB - t);
    if (img) { ctx.globalAlpha = state.lit === 'x' ? 1 : .9; ctx.drawImage(off, l, t, r - l, stripB - t); ctx.globalAlpha = 1; }
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, t, r - l, stripB - t);
    label(ctx, 'states the run keeps visiting', l + 6, t - 7, {colour: K[0]});
    for (const v of [0, 1]) label(ctx, String(v), l - 6, v ? t + 10 : stripB, {align: 'right', size: 11});
    label(ctx, 'x', l - 30, (t + stripB) / 2 + 5, {colour: K[0], font: SERIF, size: 15});
    // bottom: λ
    ctx.strokeStyle = LINE; ctx.strokeRect(l, plotT, r - l, b - plotT);
    label(ctx, 'λ, the average stretch per pass', l + 6, plotT - 7, {colour: K[2]});
    for (const v of [-1, 0]) label(ctx, String(v).replace('-', '−'), l - 6, Y(v) + 4, {align: 'right', size: 11});
    label(ctx, 'λ', l - 30, (plotT + b) / 2 + 5, {colour: K[2], font: SERIF, size: 16});
    if (maker) {
      const {rs, lambda} = maker, n = maker.done, y0 = Y(0);
      // areas: ochre above 0, blue below
      for (let i = 0; i < n; i++) {
        const x = X(rs[i]), y = Y(lambda[i]), wcol = Math.max(1, (r - l) / maker.count + .5);
        ctx.fillStyle = lambda[i] > 0 ? K[1] : K[0]; ctx.globalAlpha = .16;
        ctx.fillRect(x - wcol / 2, Math.min(y, y0), wcol, Math.abs(y - y0));
      }
      ctx.globalAlpha = 1;
      ctx.strokeStyle = K[2]; ctx.lineWidth = state.lit === 'lambda' ? 2.4 : 1.3; ctx.beginPath();
      for (let i = 0; i < n; i++) i ? ctx.lineTo(X(rs[i]), Y(lambda[i])) : ctx.moveTo(X(rs[i]), Y(lambda[i]));
      ctx.stroke();
    }
    ctx.strokeStyle = MUTED; ctx.setLineDash([3, 3]); ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(l, Y(0)); ctx.lineTo(r, Y(0)); ctx.stroke();
    ctx.strokeStyle = K[3]; ctx.lineWidth = state.lit === 'ln2' ? 2.2 : 1; ctx.setLineDash([6, 4]);
    ctx.beginPath(); ctx.moveTo(l, Y(Math.LN2)); ctx.lineTo(r, Y(Math.LN2)); ctx.stroke(); ctx.setLineDash([]);
    label(ctx, 'ln 2', l + 6, Y(Math.LN2) - 5, {colour: K[3]});
    // axis of r
    for (let v = 2.8; v <= 4.0001; v += .2) {
      ctx.strokeStyle = LINE; ctx.beginPath(); ctx.moveTo(X(v), b); ctx.lineTo(X(v), b + 4); ctx.stroke();
      const align = v < 2.85 ? 'left' : v > 3.95 ? 'right' : 'center';
      label(ctx, v.toFixed(1), X(v), b + 15, {align, size: 11});
    }
    label(ctx, 'r →', r, h - 3, {align: 'right', colour: K[1], font: SERIF, size: 13.5});
    // the chosen r
    const px = X(state.r);
    ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'r' ? 2.4 : 1.4; ctx.beginPath(); ctx.moveTo(px, t); ctx.lineTo(px, b); ctx.stroke();
    ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(px, Y(chosen.lambda), 4.5, 0, 7); ctx.fill();
    if (fresh) start();
  };

  let chosen = {lambda: lyapunov(state.r)};
  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 640 ? .85 : .42, draw);
  fig.canvas.classList.add('draggable');
  tick = animate(el, dt => {
    if (!maker) return false;
    maker.advance(dt > 100 ? 1e6 : 10); paint(); fig.redraw();
    return maker.done < maker.count;
  });
  if (maker) tick.start();

  const controls = el.querySelector('.fig-controls');
  const rs = slider(controls, {label: '<i class="k2">r</i>', min: R0, max: R1, step: .001, value: state.r, format: v => v.toFixed(3), play: 24, oninput: v => choose(v)});
  const outs = readout(el, [['lambda', '<i class="k3">λ</i> over 10,000 passes'], ['run', 'The run:'], ['digit', 'Passes per lost digit']]);
  const choose = v => {
    state.r = Math.round(v * 1000) / 1000;
    const cycle = findCycle(state.r);
    chosen = {lambda: lyapunov(state.r), cycle};
    outs.lambda.textContent = chosen.lambda.toFixed(3);
    outs.run.textContent = cycle ? (cycle.period === 1 ? 'settles on one value' : `a loop of length ${cycle.period}`) : Math.abs(state.r - 3) < 1e-6 ? 'converges slowly to 0.667' : 'no loop of length ≤ 256 found';
    const s = stepsPerDigit(chosen.lambda);
    outs.digit.textContent = Number.isFinite(s) ? s.toFixed(2) : 'none: λ ≤ 0';
    fig.redraw();
  };
  choose(state.r);
  // point or drag on the picture to choose r
  let down = false;
  const pick = e => { const rect = fig.canvas.getBoundingClientRect(), u = Math.max(0, Math.min(1, (e.clientX - rect.left - g.l) / (g.r - g.l))); const v = R0 + u * (R1 - R0); rs.setValue(v); choose(v); };
  fig.canvas.addEventListener('pointerdown', e => { down = true; fig.canvas.setPointerCapture(e.pointerId); rs.dispatchEvent(new Event('playstop')); pick(e); });
  fig.canvas.addEventListener('pointermove', e => { if (down) pick(e); });
  for (const type of ['pointerup', 'pointercancel']) fig.canvas.addEventListener(type, () => { down = false; });

  return {
    set(o) { if (o.r !== undefined) { rs.setValue(o.r); choose(o.r); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
