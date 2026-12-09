// "A curve rough at every scale", figure 3: the zoom. The window from −b^(−z) to b^(−z) is stretched to the width of
// the frame, and its heights by a^(−z). The first waves fade out as the zoom passes them (at a whole zoom k the first
// k waves are gone). Then W(x) = cos πx + a·W(bx) makes the picture at every whole z the picture at z = 0, drawn in
// grey behind. Controls: the zoom z (with ▷) and the ratio b.
import {canvasIn, animate, slider, choice, readout, label, K, INK, MUTED, LINE, SERIF} from '../../article.mjs';
import {shown, halfWidth, heightScale, partialSum} from '../engine-rough.mjs';
import {plotRange} from './rough.mjs';

const A = .7, N = 16, Z_MAX = 2, SPEED = .22;        // zoom steps per second in the opening animation

export function build(el, {b = 3, z = 0} = {}) {
  const state = {b, z, strip: true, lit: null, opened: false};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);
  const fmt = v => v >= .1 ? v.toFixed(3) : v.toPrecision(3);
  // the smooth low-frequency waves removed at zoom z, anchored to 0 at the centre x = 0
  const smoothAt = (b, z, x) => shown(A, b, N, z, false, x) - shown(A, b, N, z, true, x);

  const fig = canvasIn(el.querySelector('.fig-canvas'), .62, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const {b, z, strip} = state, half = halfWidth(b, z), hs = heightScale(A, z), top = 1 / (1 - A) * 1.12, tight = w < 520;
    const l = 36, r = w - 12, T = tight ? 40 : 26, Bm = h - 26, Y = v => (T + Bm) / 2 - v / top * (Bm - T) / 2, X = u => l + (u + 1) / 2 * (r - l);
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(l, T, r - l, Bm - T);
    ctx.beginPath(); ctx.moveTo(l, Y(0)); ctx.lineTo(r, Y(0)); ctx.stroke();
    // the picture at z = 0, in grey behind
    plotRange(ctx, u => partialSum(A, b, N, u), -1, 1, l, r, Y, {colour: '#b9bcb8', width: 1.2});
    // the zoomed window, stretched by b^z across and a^(−z) up (anchored vertically at x = 0 when keeping first waves)
    const offset = strip ? 0 : smoothAt(b, z, 0);
    ctx.save(); ctx.beginPath(); ctx.rect(l, T, r - l, Bm - T); ctx.clip();
    if (!strip && z > .005) {
      ctx.strokeStyle = K[1]; ctx.lineWidth = 1.6; ctx.setLineDash([5, 4]); ctx.beginPath();
      for (let i = 0; i <= 160; i++) {
        const u = -1 + 2 * i / 160, y = (smoothAt(b, z, u * half) - offset) / hs;
        i ? ctx.lineTo(X(u), Y(y)) : ctx.moveTo(X(u), Y(y));
      }
      ctx.stroke(); ctx.setLineDash([]);
    }
    plotRange(ctx, u => (shown(A, b, N, z, strip, u * half) - offset) / hs, -1, 1, l, r, Y, {colour: K[0], width: state.lit === 'W' ? 2.2 : 1.4});
    ctx.restore();
    // the centre of the zoom: the point that x ↦ bx keeps in place
    ctx.fillStyle = K[3]; ctx.beginPath(); ctx.arc(X(0), Bm, state.lit === 'zero' ? 6 : 4, 0, 7); ctx.fill();
    label(ctx, '0', X(0), h - 8, {align: 'center', colour: K[3]});
    label(ctx, `x = −${fmt(half)}`, l, h - 8, {colour: K[1]});
    label(ctx, `x = ${fmt(half)}`, r, h - 8, {align: 'right', colour: K[1]});
    label(ctx, `heights × ${(1 / hs).toFixed(3)}`, l + 6, T - 8, {colour: state.lit === 'a' ? K[1] : MUTED, weight: state.lit === 'a' ? 600 : ''});
    label(ctx, `window ÷ ${(1 / half).toFixed(z % 1 ? 2 : 0)}`, r - 6, T - 8, {align: 'right', colour: state.lit === 'b' ? K[1] : MUTED, weight: state.lit === 'b' ? 600 : ''});
    if (Math.abs(z - Math.round(z)) < .005) {
      const msg = z < .005 ? 'the whole picture' : strip ? `zoom ${Math.round(z)}: the same picture again` : `zoom ${Math.round(z)}: bent by the first waves`;
      label(ctx, msg, (l + r) / 2, tight ? T - 24 : T - 8, {align: 'center', colour: INK, font: SERIF, size: 14});
    }
  });

  const outs = readout(el, [['w', 'Window ±<i class="k2">b</i><sup>−<i>z</i></sup>'], ['k', 'Waves removed'], ['s', 'Heights stretched by <i class="k2">a</i><sup>−<i>z</i></sup>']]);
  const report = () => {
    outs.w.textContent = fmt(halfWidth(state.b, state.z));
    outs.k.textContent = state.strip ? String(Math.floor(state.z + 1e-9)) : '0 (kept)';
    outs.s.textContent = (1 / heightScale(A, state.z)).toFixed(3);
  };
  const controls = el.querySelector('.fig-controls');
  const zs = slider(controls, {label: 'Zoom <i>z</i>', min: 0, max: Z_MAX, step: .01, value: state.z, format: v => v.toFixed(2), play: 10,
    oninput: v => { open.stop(); state.z = v; report(); fig.redraw(); }});
  const picks = choice(controls, [[2, '<i>b</i> = 2'], [3, '3'], [5, '5']], state.b, v => { state.b = Number(v); report(); fig.redraw(); }, 'Ratio b');
  const stripPicks = choice(controls, [['strip', 'Remove first waves'], ['keep', 'Keep first waves']], 'strip', v => { state.strip = v === 'strip'; report(); fig.redraw(); }, 'First waves');
  // the opening animation: one zoom step, from z = 0 to z = 1
  const open = animate(el, dt => { state.z = Math.min(1, state.z + dt * SPEED); zs.setValue(state.z); report(); fig.redraw(); return state.z < 1; });
  el.addEventListener('onscreen', () => { if (!state.opened) { state.opened = true; state.z = 0; open.start(); } });
  report();

  const caption = el.querySelector('figcaption'); if (caption) el.append(caption);     // the caption under the controls
  return {
    set(o) {
      open.stop(); state.opened = true;
      if (o.b !== undefined) { state.b = o.b; picks.select(o.b); }
      if (o.z !== undefined) { state.z = o.z; zs.setValue(o.z); }
      const nextStrip = o.strip !== undefined ? o.strip : true;
      state.strip = nextStrip; stripPicks.select(nextStrip ? 'strip' : 'keep');
      report(); fig.redraw();
    },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
