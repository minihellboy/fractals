// The Benford wheel with data. Each number x is a dot at the position u = ⟨log₁₀ x⟩ (in turns, 0 at the top,
// clockwise); the nine sectors run from log₁₀ d to log₁₀(d + 1). Beside or under the wheel, bars count the first
// digits of the data, and green marks give Benford's law. Large form: a slider for the change of units (it turns
// every dot by log₁₀ a) and buttons for the data. Small form (mini): one data set, no controls.
// The drawing helpers are shared with the other figures of the chapter.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, FAINT, PAPER, SERIF} from '../../article.mjs';
import {EDGES, LAW, makeData, digitAt, frac, sharesOf, largestGap} from '../engine-benford.mjs';

export const angle = t => -Math.PI / 2 + 2 * Math.PI * t;
export const at = (cx, cy, t, r) => [cx + r * Math.cos(angle(t)), cy + r * Math.sin(angle(t))];
export const tint = (hex, a) => { const n = parseInt(hex.slice(1), 16); return `rgba(${n >> 16},${n >> 8 & 255},${n & 255},${a})`; };
export const pct = (p, d = 1) => `${(100 * p).toFixed(d)}%`;

// The nine sectors as a ring between r0 and R, with their digits outside. mark = a digit to tint (purple).
export function drawSectors(ctx, cx, cy, R, r0, {lit = null, mark = 0, size = 12, labels = true} = {}) {
  for (let d = 1; d <= 9; d++) {
    ctx.beginPath(); ctx.arc(cx, cy, R, angle(EDGES[d - 1]), angle(EDGES[d])); ctx.arc(cx, cy, r0, angle(EDGES[d]), angle(EDGES[d - 1]), true); ctx.closePath();
    ctx.fillStyle = d === mark ? tint(K[3], .16) : d % 2 ? PAPER : FAINT; ctx.fill();
  }
  ctx.strokeStyle = LINE; ctx.lineWidth = 1;
  ctx.beginPath(); ctx.arc(cx, cy, R, 0, 7); ctx.stroke();
  if (r0 > 0) { ctx.beginPath(); ctx.arc(cx, cy, r0, 0, 7); ctx.stroke(); }
  for (let d = 1; d <= 9; d++) {
    const [x0, y0] = at(cx, cy, EDGES[d - 1], r0), [x1, y1] = at(cx, cy, EDGES[d - 1], R + 4);
    ctx.strokeStyle = d === 1 ? INK : LINE; ctx.beginPath(); ctx.moveTo(x0, y0); ctx.lineTo(x1, y1); ctx.stroke();
  }
  // the law as the length of each sector: green arcs just outside the rim
  if (lit === 'P') for (let d = 1; d <= 9; d++) {
    ctx.strokeStyle = K[2]; ctx.lineWidth = 3; ctx.beginPath(); ctx.arc(cx, cy, R + 3, angle(EDGES[d - 1]) + .02, angle(EDGES[d]) - .02); ctx.stroke(); ctx.lineWidth = 1;
  }
  if (labels) for (let d = 1; d <= 9; d++) {
    const [lx, ly] = at(cx, cy, (EDGES[d - 1] + EDGES[d]) / 2, R + size + 2);
    const strong = lit === 'd' || d === mark;
    label(ctx, String(d), lx, ly, {align: 'center', base: 'middle', size, weight: strong ? 600 : 500, colour: strong ? K[3] : MUTED});
  }
}

// Bars of the shares of the nine first digits, with Benford's law as green marks.
export function drawBars(ctx, box, shares, {lit = null, top = .4, mini = false} = {}) {
  const {l, r, t, b} = box, py = p => b - Math.min(p, top) / top * (b - t), slot = (r - l) / 9;
  ctx.lineWidth = 1;
  for (let p = 0; p <= top + 1e-9; p += .1) {
    ctx.strokeStyle = p ? FAINT : LINE; ctx.beginPath(); ctx.moveTo(l, py(p)); ctx.lineTo(r, py(p)); ctx.stroke();
    if (!mini) label(ctx, `${Math.round(p * 100)}%`, l - 6, py(p) + 4, {align: 'right', size: 11});
  }
  for (let d = 1; d <= 9; d++) {
    const x = l + (d - .5) * slot, w = slot * .58, y = py(shares[d - 1]);
    ctx.fillStyle = lit === 'x' || lit === 'u' ? K[0] : tint(K[0], .78); ctx.fillRect(x - w / 2, y, w, b - y);
    if (shares[d - 1] > top) { ctx.fillStyle = PAPER; ctx.fillRect(x - w / 2, t + 6, w, 3); }
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'P' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(x - slot * .42, py(LAW[d - 1])); ctx.lineTo(x + slot * .42, py(LAW[d - 1])); ctx.stroke(); ctx.lineWidth = 1;
    label(ctx, String(d), x, b + (mini ? 13 : 16), {align: 'center', size: mini ? 11 : 12, colour: lit === 'd' ? K[3] : MUTED, weight: lit === 'd' ? 600 : ''});
  }
}

const DATA = [['lognormal', 'Six decades'], ['uniform', 'Even, 0 to 10⁶'], ['narrow', '120 to 190']];
const factor = s => { const a = 10 ** s; return a >= 9.995 ? '10' : a.toFixed(2); };
const cache = {};
const dataOf = kind => cache[kind] ??= makeData(kind);

export function build(el, {data = 'lognormal', n = 1000, mini = false, shift = 0} = {}) {
  const state = {kind: data, shift, shown: mini ? 0 : n, lit: null, intro: !mini};
  const counts = () => { const {logs} = dataOf(state.kind), c = new Array(9).fill(0); for (let i = 0; i < n; i++) c[digitAt(frac(logs[i] + state.shift)) - 1]++; return c; };

  const paintWheel = (ctx, cx, cy, R, r0, small) => {
    const {logs, radii} = dataOf(state.kind), k = Math.min(n, Math.floor(state.shown)), dot = small ? 1.6 : 1.9;
    drawSectors(ctx, cx, cy, R, r0, {lit: state.lit, size: small ? 11 : 13});
    ctx.fillStyle = tint(K[0], state.lit === 'x' || state.lit === 'u' ? .9 : .55); ctx.beginPath();
    for (let i = 0; i < k; i++) {
      const [x, y] = at(cx, cy, frac(logs[i] + state.shift), r0 + 4 + (R - r0 - 8) * radii[i]);
      ctx.moveTo(x + dot, y); ctx.arc(x, y, dot, 0, 7);
    }
    ctx.fill();
    if (small) return;
    // the turn log₁₀ a as an ochre arc inside the ring, and the factor in the middle
    const rr = r0 * .78;
    ctx.strokeStyle = MUTED; ctx.beginPath(); ctx.moveTo(cx, cy - rr - 5); ctx.lineTo(cx, cy - rr + 5); ctx.stroke();
    if (state.shift > .001) {
      ctx.strokeStyle = K[1]; ctx.lineWidth = state.lit === 'a' ? 4 : 2.4; ctx.beginPath(); ctx.arc(cx, cy, rr, angle(0), angle(state.shift)); ctx.stroke(); ctx.lineWidth = 1;
      const [ex, ey] = at(cx, cy, state.shift, rr); ctx.fillStyle = K[1]; ctx.beginPath(); ctx.arc(ex, ey, 3.5, 0, 7); ctx.fill();
    }
    label(ctx, `× ${factor(state.shift)}`, cx, cy + 1, {align: 'center', base: 'middle', size: 17, font: SERIF, colour: K[1]});
  };

  if (mini) {
    el.insertAdjacentHTML('afterbegin', '<div class="fig-canvas"></div>');
    const fig = canvasIn(el.querySelector('.fig-canvas'), 1.3, (ctx, w, h) => {
      ctx.clearRect(0, 0, w, h);
      const R = w * .36, cx = w / 2, cy = R + 22;
      paintWheel(ctx, cx, cy, R, R * .32, true);
      const shown = Math.min(n, Math.floor(state.shown)), {logs} = dataOf(state.kind), c = new Array(9).fill(0);
      for (let i = 0; i < shown; i++) c[digitAt(frac(logs[i])) - 1]++;
      drawBars(ctx, {l: 14, r: w - 14, t: cy + R + 26, b: h - 18}, shown ? sharesOf(c) : new Array(9).fill(0), {lit: state.lit, top: c[0] / (shown || 1) > .45 ? 1 : .4, mini: true});
    });
    const run = animate(el, dt => { state.shown += dt * n / 1.6; fig.redraw(); return state.shown < n; });
    el.addEventListener('onscreen', () => { if (!state.shown) run.start(); });
    return {highlight(key) { state.lit = key; fig.redraw(); }};
  }

  el.insertAdjacentHTML('afterbegin', '<div class="bf-duo"><div class="fig-canvas"></div><div class="fig-canvas"></div></div>');
  el.insertAdjacentHTML('beforeend', '<div class="fig-controls"></div>');
  const [wheelBox, barBox] = el.querySelectorAll('.bf-duo > .fig-canvas');
  const wheel = canvasIn(wheelBox, 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const R = w * .4; paintWheel(ctx, w / 2, h / 2, R, R * .36, false);
  });
  let shares = sharesOf(counts());
  const bars = canvasIn(barBox, 1, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const top = Math.max(...shares) > .4 ? 1 : .4;
    label(ctx, 'first digits of the data', 40, 16, {size: 12});
    drawBars(ctx, {l: 40, r: w - 6, t: 30, b: h - 24}, shares, {lit: state.lit, top});
  });

  const controls = el.querySelector('.fig-controls');
  const outs = readout(el, [['turn', 'Turn log<sub>10</sub> <i class="k2">a</i>'], ['one', 'First digit 1'], ['gap', 'Largest gap to the law']]);
  const report = () => {
    const c = counts(); shares = sharesOf(c);
    outs.turn.textContent = `${state.shift.toFixed(3)} turn`;
    outs.one.textContent = `${pct(shares[0])} (${c[0]} of ${n})`;
    outs.gap.textContent = `${(100 * largestGap(shares)).toFixed(1)} points`;
    units.setAttribute('aria-valuetext', `a = ${factor(state.shift)}`);
    wheel.redraw(); bars.redraw();
  };
  const units = slider(controls, {label: 'Change of units, factor <i class="k2">a</i>', min: 0, max: 1, step: .001, value: state.shift, play: 10,
    format: v => `× ${factor(v)}`, oninput: v => { state.intro = false; state.shift = v; report(); }});
  const picks = choice(controls, DATA, state.kind, v => { state.intro = false; state.kind = v; report(); }, 'Data');
  for (const type of ['pointerdown', 'keydown']) units.addEventListener(type, () => { state.intro = false; });
  report();

  // On the first view the wheel makes one whole turn: the dots move, and for spread data the bars stay.
  let t = 0;
  const intro = animate(el, dt => {
    if (!state.intro) return false;
    t += dt / 7;
    if (t >= 1) { state.intro = false; state.shift = 0; units.setValue(0); report(); return false; }
    state.shift = t; units.setValue(t); report(); return true;
  });
  el.addEventListener('onscreen', () => { if (state.intro && t === 0) intro.start(); });

  return {
    set(o) {
      state.intro = false;
      if (o.data) { state.kind = o.data; picks.select(o.data); }
      if (o.a !== undefined) { state.shift = Math.log10(o.a); units.setValue(state.shift); }
      report();
    },
    highlight(key) { state.lit = key; wheel.redraw(); bars.redraw(); }
  };
}
