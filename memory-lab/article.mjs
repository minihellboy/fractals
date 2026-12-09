// Article topics: one long page, many small figures. This module builds each live figure when it comes near
// the screen, runs its animation only while it is on the screen, connects the values in the text to the
// figures, and lights a symbol in every figure of the chapter when the reader points at it in a formula.
//
// In the page:
//   <figure class="live" id="…" data-fig="name" data-opts='{…}'>   built by ./figs/name.mjs: build(el, opts) → api
//   <button class="set" data-for="figure id" data-set='{…}'>3.2</button>   calls api.set({…})
//   <i class="k2" data-hl="r">r</i>      pointing at it calls api.highlight('r') on the figures of the chapter
import {$$, reducedMotion, trackReading} from './book.mjs';
import {playable} from './exhibit.mjs';

// The colours of the formulas, as canvases draw them (light paper; the dark theme filters canvases).
export const K = ['#315eb4', '#a14c23', '#2b7c6c', '#8a4f8c'];
export const INK = '#20262a', MUTED = '#55606a', LINE = '#d9d8d0', FAINT = '#ecebe4', PAPER = '#fffefa', RED = '#b44436';
export const SANS = 'Geist, system-ui, sans-serif', MONO = 'GeistMono, ui-monospace, monospace', SERIF = 'STIX, Georgia, serif';

const apis = new WeakMap(), onScreen = new Set();
export const isVisible = el => onScreen.has(el);

// A canvas that fills the width of its box at the device's resolution. aspect = height / width.
// draw(ctx, w, h) is called with the size in CSS pixels whenever the width changes.
export function canvasIn(box, aspect, draw) {
  const canvas = document.createElement('canvas'), ctx = canvas.getContext('2d');
  box.append(canvas);
  const size = {w: 0, h: 0};
  const fit = () => {
    const w = Math.max(160, Math.round(box.clientWidth)), h = Math.round(w * aspect), dpr = Math.min(2, window.devicePixelRatio || 1);
    if (w === size.w && h === size.h) return;
    size.w = w; size.h = h;
    canvas.width = Math.round(w * dpr); canvas.height = Math.round(h * dpr);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    draw(ctx, w, h);
  };
  const ro = new ResizeObserver(fit);
  ro.observe(box);
  fit();
  return {canvas, ctx, size, redraw: () => { const dpr = Math.min(2, window.devicePixelRatio || 1); ctx.setTransform(dpr, 0, 0, dpr, 0, 0); draw(ctx, size.w, size.h); }, destroy: () => ro.disconnect()};
}

// An animation that runs while its figure is on the screen. tick(dt in seconds) returns false to stop.
// Under reduced motion the figure gets one call with a large dt, so it can jump to its final state.
// A run that leaves the screen resumes when the figure comes back; a run that ended (tick returned false) or was
// stopped does not, so a value the reader or a text button has set is not overwritten. start() runs it again.
export function animate(el, tick) {
  let frame = 0, last = 0, stopped = false, wanted = true;
  const run = now => {
    if (stopped) return;
    const dt = last ? Math.min(.1, (now - last) / 1000) : 0; last = now;
    if (!onScreen.has(el)) { frame = 0; last = 0; return; }
    if (tick(dt) === false) { frame = 0; wanted = false; return; }
    frame = requestAnimationFrame(run);
  };
  const start = () => {
    stopped = false; wanted = true;
    if (reducedMotion) { wanted = false; tick(1e6); return; }
    if (!frame) { last = 0; frame = requestAnimationFrame(run); }
  };
  el.addEventListener('onscreen', () => { if (wanted) start(); });
  return {start, stop: () => { stopped = true; wanted = false; cancelAnimationFrame(frame); frame = 0; }, get running() { return frame !== 0; }};
}

// A labelled slider with a live value. Returns the input.
export function slider(parent, {label, min, max, step, value, format = v => v, play = 0, oninput}) {
  const wrap = document.createElement('div'); wrap.className = 'fig-slider';
  const id = `s${Math.random().toString(36).slice(2, 8)}`;
  wrap.innerHTML = `<div class="control-heading"><label for="${id}">${label}</label><output for="${id}"></output></div><input id="${id}" type="range" min="${min}" max="${max}" step="${step}" value="${value}"${play ? ` data-play="${play}"` : ''}>`;
  parent.append(wrap);
  const input = wrap.querySelector('input'), out = wrap.querySelector('output');
  const show = () => { out.innerHTML = format(Number(input.value)); };
  input.addEventListener('input', () => { show(); oninput?.(Number(input.value)); });
  input.setValue = v => { input.value = v; show(); };
  show();
  return input;
}

// A row of buttons of which one is pressed. choices = [[value, label], …].
export function choice(parent, choices, value, onpick, label = '') {
  const group = document.createElement('div'); group.className = 'fig-buttons'; group.setAttribute('role', 'group');
  if (label) group.setAttribute('aria-label', label);
  for (const [v, text] of choices) {
    const b = document.createElement('button'); b.type = 'button'; b.innerHTML = text; b.dataset.value = v;
    b.addEventListener('click', () => { group.select(v); onpick(v); });
    group.append(b);
  }
  group.select = v => { for (const b of group.children) b.setAttribute('aria-pressed', String(b.dataset.value === String(v))); };
  group.select(value);
  parent.append(group);
  return group;
}

// Read-outs under a figure: readout(parent, [['key', 'label'], …]) → {key: output}.
export function readout(parent, items) {
  const box = document.createElement('div'); box.className = 'fig-readout'; box.setAttribute('aria-live', 'polite');
  const outs = {};
  for (const [key, label] of items) { const s = document.createElement('span'); s.innerHTML = `${label}<output></output>`; outs[key] = s.querySelector('output'); box.append(s); }
  parent.append(box);
  return outs;
}

// Small drawing helpers for plots in CSS pixels.
export function axes(ctx, box, {x0, x1, y0, y1}) {
  const X = x => box.l + (x - x0) / (x1 - x0) * (box.r - box.l), Y = y => box.b - (y - y0) / (y1 - y0) * (box.b - box.t);
  return {X, Y, invX: px => x0 + (px - box.l) / (box.r - box.l) * (x1 - x0), invY: py => y0 + (box.b - py) / (box.b - box.t) * (y1 - y0)};
}
export function label(ctx, text, x, y, {align = 'left', base = 'alphabetic', colour = MUTED, size = 12, font = SANS, weight = ''} = {}) {
  ctx.font = `${weight} ${size}px ${font}`; ctx.fillStyle = colour; ctx.textAlign = align; ctx.textBaseline = base; ctx.fillText(text, x, y);
}

// Build a figure once; every caller gets the same promise of its api.
const building = new WeakMap();
function startFigure(el) {
  if (building.has(el)) return building.get(el);
  const name = el.dataset.fig;
  const ready = import(`./${document.body.dataset.figs || 'figs'}/${name}.mjs`).then(async ({build}) => {
    const api = await build(el, JSON.parse(el.dataset.opts || '{}')) || {};
    apis.set(el, api);
    playable(el);
    $$('[data-hl]', el).forEach(t => { if (!t.hasAttribute('tabindex')) t.tabIndex = 0; });
    el.dataset.built = 'true';
    if (onScreen.has(el)) el.dispatchEvent(new Event('onscreen'));
    return api;
  }).catch(error => { el.dataset.built = 'error'; console.error(`figure ${name}:`, error); return null; });
  building.set(el, ready);
  return ready;
}

// Stop the play buttons of a figure's sliders (a text button, a hand on the canvas, or the figure leaving the screen).
const stopPlay = el => el.querySelectorAll('input[type=range][data-play]').forEach(i => i.dispatchEvent(new Event('playstop')));

export function startArticle() {
  const watch = new IntersectionObserver(entries => entries.forEach(e => {
    const el = e.target;
    if (e.isIntersecting) { onScreen.add(el); if (!building.has(el)) startFigure(el); else el.dispatchEvent(new Event('onscreen')); }
    else {
      onScreen.delete(el);
      stopPlay(el);
      el.dispatchEvent(new Event('offscreen'));
    }
  }), {rootMargin: '200px'});
  $$('figure.live').forEach(el => watch.observe(el));

  // Values in the text: set the figure (building it first if the reader has not reached it yet),
  // and bring it into view if it is far away.
  document.addEventListener('click', async e => {
    const b = e.target.closest('button.set'); if (!b) return;
    const el = document.getElementById(b.dataset.for);
    const api = el && (apis.get(el) || await startFigure(el));
    if (!api?.set) return;
    stopPlay(el);
    api.set(JSON.parse(b.dataset.set));
    $$(`button.set[data-for="${b.dataset.for}"]`).forEach(o => o.setAttribute('aria-pressed', String(o === b)));
    const r = el.getBoundingClientRect();
    if (r.bottom < 60 || r.top > window.innerHeight - 60) el.scrollIntoView({behavior: reducedMotion ? 'instant' : 'smooth', block: 'center'});
  });

  // Manual use of a figure's own controls clears any pressed text-preset button pointing at that figure. A hand on
  // the canvas also stops the figure's play buttons. Figures that change on hover alone send an 'input' event.
  const clearPressed = e => {
    const fig = e.target.closest?.('figure.live[id]'); if (!fig) return;
    if (e.type === 'click' && !e.target.closest?.('.fig-buttons button, .fig-step')) return;
    if (e.type === 'pointerdown') { if (!e.target.closest?.('canvas')) return; stopPlay(fig); }
    $$(`button.set[data-for="${fig.id}"][aria-pressed="true"]`).forEach(o => o.setAttribute('aria-pressed', 'false'));
  };
  document.addEventListener('input', clearPressed);
  document.addEventListener('click', clearPressed);
  document.addEventListener('pointerdown', clearPressed);

  // Symbols: point at one in the text, and every figure of the chapter shows the same thing.
  const light = (term, on) => {
    const chapter = term.closest('.chapter, .opening') || document, key = term.dataset.hl;
    $$(`[data-hl="${key}"]`, chapter).forEach(t => t.classList.toggle('is-lit', on));
    $$('figure.live', chapter).forEach(f => apis.get(f)?.highlight?.(on ? key : null));
  };
  for (const [type, on] of [['pointerover', true], ['pointerout', false], ['focusin', true], ['focusout', false]])
    document.addEventListener(type, e => { const t = e.target.closest?.('[data-hl]'); if (t) light(t, on); });
  $$('[data-hl]').forEach(t => { if (!t.hasAttribute('tabindex')) t.tabIndex = 0; });

  trackReading($$('.article > .opening, .article > .chapter'));
  document.documentElement.dataset.ready = 'true';
}
