import {$, $$, trackReading, PAPER, BLUE, OCHRE} from '../../../book.mjs';
import {exhibit, pressed, playable, MUTED, LINE} from '../../../exhibit.mjs';
import {tiltClasses, cantorPoints} from '../deeper/engine.mjs';

const INK = '#20262a', VIOLET = '#70548b';
const gcd = (a, b) => b ? gcd(b, a % b) : a;
// Rational directions θ/180° = p/q in [0, 1), q ≤ Q, as [x, q].
const rationals = Q => { const out = []; for (let q = 1; q <= Q; q++) for (let p = 0; p < q; p++) if (gcd(p, q) === 1) out.push([p / q, q]); return out; };

// Four example functions. Each says its value at an irrational direction (a function of x = θ/180°),
// its value at a rational direction p/q, and whether its upper level sets are Gδ sets, with the reason.
const EXAMPLES = {
  step: {
    irr: x => (x >= .3 && x <= .55 ? 1 : .4), rat: (x, q) => (x >= .3 && x <= .55 ? 1 : .4),
    verdict: s => s <= .4
      ? 'The band is every direction: an open set, so a G<sub>δ</sub> set.'
      : 'The band is a closed arc. A closed set on the circle is a G<sub>δ</sub> set.',
    result: '<b>A profile.</b> The function jumps up on a closed arc, so it is upper semicontinuous. Fraser and Käenmäki already built such sets.'
  },
  irrational: {
    irr: () => 1, rat: () => 0,
    verdict: () => 'The band is the irrational directions: the complement of a countable set, so a G<sub>δ</sub> set.',
    result: '<b>A profile.</b> The function jumps down at every rational direction, so the method of Fraser and Käenmäki cannot build it. An earlier note of this project did.'
  },
  thomae: {
    irr: () => 1, rat: (x, q) => 1 - 1 / q,
    verdict: s => s >= .995 ? 'The band is the irrational directions: the complement of a countable set, so a G<sub>δ</sub> set.' : `The band misses only the rational directions with denominator q &lt; ${(1 / (1 - s)).toFixed(2)}: finitely many points. Its complement is closed, so the band is open, a G<sub>δ</sub> set.`,
    result: '<b>A profile.</b> This function is 1 minus Thomae’s function. It is of Baire class 1 and was not covered by earlier results.'
  },
  rational: {
    irr: () => 0, rat: () => 1,
    verdict: () => 'The band is the rational directions: countable and dense. By Baire’s theorem it is not a G<sub>δ</sub> set.',
    result: '<b>Not a profile.</b> The function is of Baire class 2, so “every Baire 2 function” is not the answer to Fraser’s question.'
  }
};
const RATS = rationals(40);
let example = 'step';

function drawExample() {
  const canvas = $('#ex-canvas'), c = canvas.getContext('2d'), W = canvas.width, H = canvas.height;
  const s = +$('#ex-s').value, ex = EXAMPLES[example];
  $('#ex-s-value').textContent = s.toFixed(2);
  const L = 54, R = W - 18, top = 22, bottom = 228, band = 262;
  const X = x => L + x * (R - L), Y = v => bottom - v * (bottom - top);
  c.fillStyle = PAPER; c.fillRect(0, 0, W, H);
  c.font = '13px system-ui'; c.fillStyle = MUTED; c.strokeStyle = LINE; c.lineWidth = 1;
  for (const v of [0, .5, 1]) { c.beginPath(); c.moveTo(L, Y(v)); c.lineTo(R, Y(v)); c.stroke(); c.textAlign = 'right'; c.fillText(v.toFixed(1), L - 8, Y(v) + 4); }
  c.textAlign = 'center';
  for (const d of [0, 45, 90, 135, 180]) c.fillText(`${d}°`, X(d / 180), H - 10);
  // the level s
  c.strokeStyle = OCHRE; c.setLineDash([5, 4]); c.beginPath(); c.moveTo(L, Y(s)); c.lineTo(R, Y(s)); c.stroke(); c.setLineDash([]);
  c.fillStyle = OCHRE; c.textAlign = 'left'; c.fillText('s', R - 12, Y(s) - 6);
  // value at irrational directions: a line (they are dense)
  c.strokeStyle = BLUE; c.lineWidth = 2.5; c.beginPath();
  let last = null;
  for (let i = 0; i <= 720; i++) {
    const x = i / 720, v = ex.irr(x);
    if (last !== null && Math.abs(v - last) > 1e-9) c.lineTo(X(x), Y(last));
    i ? c.lineTo(X(x), Y(v)) : c.moveTo(X(x), Y(v)); last = v;
  }
  c.stroke();
  // value at rational directions: dots, larger for small denominators
  for (const [x, q] of RATS) {
    const v = ex.rat(x, q);
    c.fillStyle = INK; c.beginPath(); c.arc(X(x), Y(v), Math.max(1.4, 4.2 - q / 10), 0, 2 * Math.PI); c.fill();
  }
  // the band {φ ≥ s}
  c.fillStyle = MUTED; c.textAlign = 'right'; c.fillText('φ ≥ s', L - 8, band + 12);
  c.fillStyle = 'rgba(49,94,180,.10)'; c.fillRect(L, band, R - L, 16);
  c.fillStyle = BLUE;
  if (example === 'rational') for (const [x, q] of RATS) { if (ex.rat(x, q) >= s) c.fillRect(X(x) - 1, band, 2, 16); }
  else {
    for (let i = 0; i < 720; i++) { const x = (i + .5) / 720; if (ex.irr(x) >= s) c.fillRect(X(i / 720), band, (R - L) / 720 + .6, 16); }
    // rational holes in the band
    c.fillStyle = PAPER;
    for (const [x, q] of RATS) if (ex.rat(x, q) < s && ex.irr(x) >= s) c.fillRect(X(x) - 1, band, 2, 16);
  }
  $('#ex-verdict').innerHTML = `${ex.verdict(s)} ${ex.result}`;
}

exhibit('#fig-examples', () => {
  const buttons = $$('[data-example]');
  buttons.forEach(b => b.addEventListener('click', () => { example = b.dataset.example; pressed(buttons, x => x === b); drawExample(); }));
  $('#ex-s').addEventListener('input', drawExample);
  drawExample();
});

// ---------------------------------------------------------------- a block at a tilt
function tiltFromSlider(v) { // 0 -> 0°, 1000 -> 90°, logarithmic in between
  if (v <= 0) return 0;
  const lo = -60, hi = Math.log10(Math.PI / 2);
  return v >= 1000 ? Math.PI / 2 : Math.min(Math.PI / 2, 10 ** (lo + (hi - lo) * v / 1000));
}
function drawBlock() {
  const s = +$('#block-s').value, n = +$('#block-n').value, tilt = tiltFromSlider(+$('#block-tilt').value);
  $('#block-s-value').textContent = s.toFixed(2);
  $('#block-n-value').textContent = `${n} · ${2 ** n} points`;
  $('#block-tilt-value').textContent = tilt === 0 ? '0° · aligned' : tilt > .01 ? `${(tilt * 180 / Math.PI).toFixed(1)}°` : `${(tilt * 180 / Math.PI).toExponential(1)}°`;
  const canvas = $('#block-canvas'), c = canvas.getContext('2d'), left = 185, right = 870, y = cantorPoints(s, n);
  c.fillStyle = PAPER; c.fillRect(0, 0, canvas.width, canvas.height);
  c.font = '16px system-ui'; c.fillStyle = MUTED; c.fillText('Cantor coordinate', 10, 52);
  c.strokeStyle = LINE; c.lineWidth = 1; c.beginPath(); c.moveTo(left, 47); c.lineTo(right, 47); c.stroke();
  c.fillStyle = OCHRE;
  for (const v of y) { c.beginPath(); c.arc(left + v * (right - left), 47, 3.5, 0, 2 * Math.PI); c.fill(); }
  const r = tiltClasses(s, n, tilt, 0), w = (right - left) / r.count;
  c.fillStyle = MUTED; c.fillText('Each point', 10, 122); c.fillText('at this tilt', 10, 142);
  r.classes.forEach((cl, j) => { c.fillStyle = cl === 'cantor' ? OCHRE : cl === 'lacunary' ? BLUE : VIOLET; c.fillRect(left + j * w, 100, Math.max(1, w - (w > 6 ? 2 : 0)), 50); });
  c.fillStyle = MUTED; c.font = '13px system-ui';
  c.fillText('largest height', left, 172); c.textAlign = 'right'; c.fillText('smallest height', right, 172); c.textAlign = 'left';
  const cantor = r.count - r.lacunary - r.between;
  $('#block-reading').textContent = `${cantor} point${cantor === 1 ? '' : 's'} placed like the Cantor set (ochre) · ${r.between} in between (violet) · ${r.lacunary} spread out by the heights (blue).`;
}
exhibit('#fig-block', () => {
  for (const id of ['#block-s', '#block-n', '#block-tilt']) $(id).addEventListener('input', drawBlock);
  $('#block-aligned').addEventListener('click', () => { $('#block-tilt').value = 0; drawBlock(); });
  $('#block-away').addEventListener('click', () => { $('#block-tilt').value = 1000; drawBlock(); });
  drawBlock();
});

trackReading($$('.atlas .opening, .atlas .chapter'));
playable();
