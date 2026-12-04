// Figures that belong to one section of a page. Shared by every topic laid out as exhibits.
import {$, reducedMotion} from './book.mjs';

export const INK = [32, 38, 42], MUTED = '#55606a', LINE = '#d9d8d0';
export const pressed = (buttons, test) => buttons.forEach(b => b.setAttribute('aria-pressed', test(b)));

// Exhibits are built when they first come near the screen, and animate only while they are on it.
export const visible = new Set();
export function exhibit(id, build) {
  const el = $(id); let built = false;
  new IntersectionObserver(entries => entries.forEach(e => {
    if (e.isIntersecting) { visible.add(el); if (!built) { built = true; build(el); } } else visible.delete(el);
  }), {rootMargin: '300px'}).observe(el);
  return el;
}

// Least-squares line through points {x, y}.
export function fitLine(pts) {
  const n = pts.length, mx = pts.reduce((a, p) => a + p.x, 0) / n, my = pts.reduce((a, p) => a + p.y, 0) / n;
  let num = 0, den = 0;
  for (const p of pts) { num += (p.x - mx) * (p.y - my); den += (p.x - mx) ** 2; }
  const slope = den ? num / den : NaN;
  return {slope, intercept: my - slope * mx};
}

// A small plot in an SVG with a viewBox. Points are {x, y, used, colour, small}.
//   fit, guide   straight lines {slope, intercept}: solid blue and dashed grey
//   curves       polylines {points: [[x, y], …], colour, dash, width}
//   xrange, yrange   fixed axis ranges [min, max]; otherwise the data decide
//   xticks, yticks   labelled ticks {at, label}
export function plot(svg, points, {fit = null, guide = null, xlabel = '', ylabel = '', xrange = null, yrange = null, curves = [], xticks = [], yticks = []} = {}) {
  const {width: W, height: H} = svg.viewBox.baseVal, L = 34, R = 10, T = 10, B = 30;
  const all = [...points, ...curves.flatMap(c => c.points.map(([x, y]) => ({x, y})))];
  if (!all.length) { svg.innerHTML = ''; return; }
  const xs = all.map(p => p.x), ys = all.map(p => p.y);
  const [x0, x1] = xrange || [Math.min(...xs), Math.max(...xs)], [y0, y1] = yrange || [Math.min(...ys), Math.max(...ys)];
  const px = x => L + (x - x0) / (x1 - x0 || 1) * (W - L - R), py = y => H - B - (y - y0) / (y1 - y0 || 1) * (H - T - B);
  const clip = `clip-path="url(#${svg.id}-clip)"`;
  const line = (m, c, colour, dash) => `<line x1="${px(x0)}" y1="${py(m * x0 + c)}" x2="${px(x1)}" y2="${py(m * x1 + c)}" stroke="${colour}" stroke-width="1.5" ${dash ? 'stroke-dasharray="5 4"' : ''} ${clip}/>`;
  const text = (x, y, anchor, label) => `<text x="${x}" y="${y}" text-anchor="${anchor}" font-size="11" fill="var(--muted)" font-family="Geist, sans-serif">${label}</text>`;
  svg.innerHTML = `<defs><clipPath id="${svg.id}-clip"><rect x="${L}" y="${T}" width="${W - L - R}" height="${H - T - B}"/></clipPath></defs>
    <path d="M${L} ${T}V${H - B}H${W - R}" fill="none" stroke="var(--line)"/>
    ${xticks.map(t => `<path d="M${px(t.at)} ${H - B}v4" stroke="var(--line)"/>${text(px(t.at), H - B + 15, 'middle', t.label)}`).join('')}
    ${yticks.map(t => `<path d="M${L} ${py(t.at)}h-4" stroke="var(--line)"/>${text(L - 6, py(t.at) + 3.5, 'end', t.label)}`).join('')}
    ${guide ? line(guide.slope, guide.intercept, "var(--muted)", true) : ''}${fit ? line(fit.slope, fit.intercept, "var(--blue)", false) : ''}
    ${curves.map(c => `<polyline points="${c.points.map(([x, y]) => `${px(x).toFixed(1)},${py(y).toFixed(1)}`).join(' ')}" fill="none" stroke="${c.colour || "var(--blue)"}" stroke-width="${c.width || 1.6}" ${c.dash ? 'stroke-dasharray="5 4"' : ''} ${clip}/>`).join('')}
    ${points.map(p => `<circle cx="${px(p.x)}" cy="${py(p.y)}" r="${p.small ? 1.3 : 3.2}" fill="${p.used === false ? "var(--paper)" : p.colour || "var(--blue)"}" stroke="${p.colour || "var(--blue)"}" stroke-width="${p.small ? 0 : 1.2}"/>`).join('')}
    ${text(W - R, xticks.length ? H - 3 : H - 9, 'end', xlabel)}${text(L + 6, T + 9, 'start', ylabel)}`;
}

// A slider marked with data-play gets a button that runs it from where it stands to its far end.
// The value of data-play is the time for a full run in seconds. Each step fires the slider's own
// input event, so the figure needs no extra code. Touching the slider stops the run, and so does a
// `playstop` event sent to the slider. Where the reader has asked for reduced motion the button
// jumps to the far end.
export function playable(root = document) {
  for (const input of root.querySelectorAll('input[type=range][data-play]')) {
    if (input.dataset.playReady) continue; input.dataset.playReady = 'true';
    const label = input.id && root.querySelector(`label[for="${input.id}"]`), name = label ? label.textContent.trim() : 'the slider';
    const button = Object.assign(document.createElement('button'), {type: 'button', className: 'play-button', textContent: '▷', title: `Play: run ${name} through its range`});
    button.setAttribute('aria-label', `Play ${name}`); button.setAttribute('aria-pressed', 'false');
    if (label) label.after(button); else input.before(button);
    let frame = 0;
    const stop = () => { cancelAnimationFrame(frame); frame = 0; button.textContent = '▷'; button.setAttribute('aria-pressed', 'false'); };
    const set = value => { input.value = value; input.dispatchEvent(new Event('input', {bubbles: true})); };
    button.addEventListener('click', () => {
      if (frame) return stop();
      const min = Number(input.min || 0), max = Number(input.max || 100), from = Number(input.value) >= max ? min : Number(input.value);
      if (reducedMotion) return set(max);
      const started = performance.now(), duration = (Number(input.dataset.play) || 6) * 1000 * (max - from) / (max - min);
      button.textContent = 'Ⅱ'; button.setAttribute('aria-pressed', 'true');
      const tick = now => { const t = Math.min(1, (now - started) / duration); set(from + (max - from) * t); if (t < 1) frame = requestAnimationFrame(tick); else stop(); };
      frame = requestAnimationFrame(tick);
    });
    for (const type of ['pointerdown', 'keydown', 'playstop']) input.addEventListener(type, stop);
  }
}

// Dragging turns a three-dimensional figure; the arrow keys do the same.
// view = {yaw, pitch}; the pitch stays between the two limits.
export function turnable(canvas, view, redraw, [low, high] = [.15, 1.4]) {
  let last = null;
  const clamp = p => Math.max(low, Math.min(high, p));
  canvas.addEventListener('pointerdown', e => { last = [e.clientX, e.clientY]; canvas.setPointerCapture(e.pointerId); });
  canvas.addEventListener('pointermove', e => { if (!last) return; view.yaw += (e.clientX - last[0]) * .01; view.pitch = clamp(view.pitch + (e.clientY - last[1]) * .006); last = [e.clientX, e.clientY]; redraw(); });
  for (const type of ['pointerup', 'pointercancel']) canvas.addEventListener(type, () => { last = null; });
  canvas.addEventListener('keydown', e => {
    const step = {ArrowLeft: [-.12, 0], ArrowRight: [.12, 0], ArrowUp: [0, -.08], ArrowDown: [0, .08]}[e.key]; if (!step) return;
    e.preventDefault(); view.yaw += step[0]; view.pitch = clamp(view.pitch + step[1]); redraw();
  });
}
