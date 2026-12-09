// Five functions and three rules. Each function obeys the two rules of a single point. The third rule, which the
// Assouad spectrum of a whole set obeys, separates them. Where it fails, the picture marks one pair η < θ and the
// parameter η/θ at which the three values contradict the rule. Pictures use d = 2.
import {canvasIn, choice, axes, label, K, INK, LINE, RED, SERIF} from '../../../../article.mjs';
import {EXAMPLES, checkRules, thirdRule, thirdSides} from '../engine.mjs';

const D = 2, ORDER = ['line', 'drop', 'wave', 'comb', 'flat'];
const mark = ok => ok ? '<b class="yes">✓ holds</b>' : '<b class="no">✗ fails</b>';

export function build(el, {pick = 'line'} = {}) {
  const state = {pick, lit: null};
  el.classList.add('gallery-figure');
  el.insertAdjacentHTML('afterbegin', '<div class="fig-controls"></div><div class="fig-canvas"></div>');
  el.insertAdjacentHTML('beforeend', '<div class="verdicts" aria-live="polite"></div>');
  const judge = () => {
    const example = EXAMPLES[state.pick], phi = example.phi(D), third = thirdRule(phi);
    return {phi, rules: checkRules(phi, D), third, witness: third.ok ? null : example.witness ? thirdSides(phi, ...example.witness) : third};
  };

  const fig = canvasIn(el.querySelector('.fig-canvas'), .46, (ctx, w, h) => {
    ctx.clearRect(0, 0, w, h);
    const B = {l: 40, r: w - 14, t: 16, b: h - 34}, A = axes(ctx, B, {x0: 0, x1: 1, y0: 0, y1: 2.14}), {phi, witness} = judge();
    ctx.strokeStyle = LINE; ctx.lineWidth = 1; ctx.strokeRect(B.l, B.t, B.r - B.l, B.b - B.t);
    ctx.beginPath(); for (const y of [1, 2]) { ctx.moveTo(B.l, A.Y(y)); ctx.lineTo(B.r, A.Y(y)); } ctx.stroke();
    for (const y of [0, 1, 2]) label(ctx, y === 2 ? '2 = d' : String(y), B.l - 6, A.Y(y) + 4, {align: 'right', size: 11});
    for (const x of [0, .25, .5, .75, 1]) label(ctx, String(x), A.X(x), B.b + 15, {align: 'center', size: 11});
    label(ctx, 'θ', B.r - 4, B.b - 8, {align: 'right', font: SERIF, size: 15, colour: INK});
    ctx.strokeStyle = K[0]; ctx.lineWidth = 2.6; ctx.beginPath();
    for (let i = 2; i <= 398; i++) { const t = i / 400; i > 2 ? ctx.lineTo(A.X(t), A.Y(phi(t))) : ctx.moveTo(A.X(t), A.Y(phi(t))); }
    ctx.stroke();
    if (witness) {
      const same = Math.abs(witness.eta / witness.theta - witness.theta) < .015;
      const points = same ? [[witness.eta, 'η'], [witness.theta, 'θ = η/θ']] : [[witness.eta, 'η'], [witness.eta / witness.theta, 'η/θ'], [witness.theta, 'θ']];
      ctx.strokeStyle = RED; ctx.fillStyle = RED; ctx.lineWidth = state.lit === 'third' ? 2.2 : 1.2;
      for (const [t, name] of points) {
        ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(A.X(t), B.b); ctx.lineTo(A.X(t), A.Y(phi(t))); ctx.stroke(); ctx.setLineDash([]);
        ctx.beginPath(); ctx.arc(A.X(t), A.Y(phi(t)), 5, 0, 7); ctx.fill();
        label(ctx, name, A.X(t), A.Y(phi(t)) - 10, {align: 'center', colour: RED, font: SERIF, size: 15});
      }
    }
  });

  const box = el.querySelector('.verdicts');
  const report = () => {
    const {rules, third, witness} = judge();
    const detail = witness
      ? `At <i>η</i> = ${witness.eta.toFixed(2)} and <i>θ</i> = ${witness.theta.toFixed(2)} the left side is ${witness.left.toFixed(2)} and the right side is ${witness.right.toFixed(2)}.`
      : `It holds at all ${third.pairs.toLocaleString('en-US')} tested pairs.`;
    box.innerHTML = `<p><span>Rule 1</span>${mark(rules.rule1)}</p><p><span>Rule 2</span>${mark(rules.rule2)}</p><p><span>Third rule</span>${mark(third.ok)} <small>${detail}</small></p>`
      + `<p class="sum">${third.ok ? 'The spectrum of a set at one point: yes. The Assouad spectrum of a whole set: this test does not exclude it.' : 'The spectrum of a set at one point: yes. The Assouad spectrum of a whole set: no.'}</p>`;
  };
  const picks = choice(el.querySelector('.fig-controls'), ORDER.map(key => [key, EXAMPLES[key].name]), state.pick, key => { state.pick = key; report(); fig.redraw(); }, 'Function');
  report();
  return {
    set(o) { if (o.pick !== undefined) { state.pick = o.pick; picks.select(o.pick); report(); fig.redraw(); } },
    highlight(key) { state.lit = key; fig.redraw(); }
  };
}
