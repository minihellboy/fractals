// "The St. Petersburg game": why the mean is infinite. Top: the terms of the expectation of the capped game
// min(2^J, 2^m), one bar per toss index j = 1 … m (blue, each 2^−j · 2^j = 1), and one bar for all games that hit
// the cap (ochre, 2^−m · 2^m = 1). Bottom: the running sum of the terms (green), which ends at m + 1.
import {canvasIn, slider, readout, label, K, MUTED, SERIF, SANS} from '../../article.mjs';
import {cappedTerms, cappedExpectation} from '../engine-petersburg.mjs';
import {grid, group, pow2} from './petersburg.mjs';

// the term of toss j as probability · payout, written out while the numbers are short
const termText = j => j <= 13 ? `1/${2 ** j}·${2 ** j}` : `2⁻${pow2(j).slice(1)}·${pow2(j)}`;

export function build(el, {m = 10} = {}) {
  const state = {m, lit: null};
  el.insertAdjacentHTML('afterbegin', `<div class="fig-canvas"></div>`);
  el.insertAdjacentHTML('beforeend', `<div class="fig-controls"></div>`);

  const fig = canvasIn(el.querySelector('.fig-canvas'), el.clientWidth < 520 ? .9 : .64, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const terms = cappedTerms(state.m), slots = terms.length, lit = state.lit, small = w < 480;
    const top = {l: 40, r: w - 12, t: 12, b: Math.round(h * .5)}, bottom = {l: 40, r: w - 12, t: Math.round(h * .5) + 46, b: h - 26};
    const sw = (top.r - top.l) / slots, X = i => top.l + (i + .5) * sw;
    // top: the terms, each of height 1
    const Yt = v => top.b - v / 1.25 * (top.b - top.t);
    grid(ctx, top, [], [[Yt(0), '0'], [Yt(1), '1']], {size: 11});
    label(ctx, 'term of the expectation: P(J = j) · 2ʲ', top.l + 6, top.t + 13, {size: 11.5, colour: MUTED});
    terms.forEach((t, i) => {
      const tail = t.tail, c = tail ? K[1] : K[0];
      ctx.fillStyle = c; ctx.globalAlpha = lit === (tail ? 'm' : 'j') ? 1 : lit ? .45 : .85;
      ctx.fillRect(X(i) - sw * .38, Yt(t.part), sw * .76, Yt(0) - Yt(t.part));
      ctx.globalAlpha = 1;
      // under each bar: its toss index, and when there is room, the probability × the payout
      const tailText = slots <= 10 && !small && sw >= 38 ? `J > ${state.m}` : `>${state.m}`;
      const tailLeft = top.r - tailText.length * 6.5 - 8;
      if (tail) label(ctx, tailText, top.r, top.b + 14, {align: 'right', size: 10.5, colour: K[1]});
      else if ((slots <= 16 ? (sw >= 22 || i % 2 === 0) : i % 5 === 4) && X(i) + 18 < tailLeft) {
        label(ctx, String(t.j), X(i), top.b + 14, {align: 'center', size: 10.5, colour: MUTED});
      }
      const text = termText(tail ? state.m : t.j);
      ctx.font = `${small ? 9.5 : 10.5}px ${SANS}`;
      if (ctx.measureText(text).width < sw - 4) label(ctx, text, X(i), Yt(t.part) - 6, {align: 'center', size: small ? 9.5 : 10.5, colour: tail ? K[1] : K[0]});
    });
    label(ctx, 'toss of the first head j →', top.r - 2, top.b + 30, {align: 'right', size: 11});
    // bottom: the running sum
    const total = cappedExpectation(state.m), ymax = Math.max(4, Math.ceil((total + 2) / 4) * 4);
    const Yb = v => bottom.b - v / ymax * (bottom.b - bottom.t);
    const ticks = []; for (let v = 0; v <= ymax; v += ymax > 16 ? 8 : ymax > 8 ? 4 : 2) ticks.push([Yb(v), String(v)]);
    grid(ctx, bottom, [], ticks, {size: 11});
    label(ctx, 'running sum of the terms', bottom.l + 6, bottom.t + 13, {size: 11.5, colour: K[2]});
    ctx.strokeStyle = K[2]; ctx.lineWidth = lit === 'E' ? 3.4 : 2.2; ctx.beginPath(); ctx.moveTo(bottom.l, Yb(0));
    let s = 0;
    terms.forEach((t, i) => { ctx.lineTo(X(i) - sw / 2, Yb(s)); s += t.part; ctx.lineTo(X(i) - sw / 2, Yb(s)); ctx.lineTo(X(i) + sw / 2, Yb(s)); });
    ctx.stroke();
    ctx.fillStyle = K[2]; ctx.beginPath(); ctx.arc(X(slots - 1) + sw / 2, Yb(total), 4.5, 0, 7); ctx.fill();
    label(ctx, `m + 1 = ${total}`, X(slots - 1) + sw / 2 - 4, Yb(total) - 10, {align: 'right', size: 12.5, colour: K[2], font: SERIF, weight: 500});
  });

  const outs = readout(el, [['cap', 'Largest payout 2<sup><i class="k2">m</i></sup>'], ['value', 'Capped expectation']]);
  const report = () => { outs.cap.textContent = group(2 ** state.m); outs.value.textContent = String(cappedExpectation(state.m)); el.dataset.m = state.m; };
  const s = slider(el.querySelector('.fig-controls'), {label: 'Cap <i class="k2">m</i>', min: 1, max: 30, step: 1, value: state.m,
    oninput: v => { state.m = v; report(); fig.redraw(); }});
  report();

  return {
    set(o) { if (o.m !== undefined) { state.m = o.m; s.setValue(o.m); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
