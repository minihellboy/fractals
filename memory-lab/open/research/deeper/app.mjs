import {CERTIFIED, touching, difference, unfold, crossings, bounds, tiltClasses, cantorPoints} from './engine.mjs';
const $ = id => document.getElementById(id);
const ink = '#292b28', blue = '#285b70', ochre = '#ad7728', violet = '#70548b', grey = '#d2cec4', soft = '#655f58';
function clear(canvas) {
  const c = canvas.getContext('2d');
  c.clearRect(0, 0, canvas.width, canvas.height);
  c.font = '16px system-ui'; c.fillStyle = soft; c.lineWidth = 1;
  return c;
}

// ---------------------------------------------------------------- figure 1: a block at a tilt
function tiltFromSlider(v) {            // 0 -> 0 degrees, 1000 -> 90 degrees, logarithmic between
  if (v <= 0) return 0;
  const lo = -60, hi = Math.log10(Math.PI / 2);
  return v >= 1000 ? Math.PI / 2 : Math.min(Math.PI / 2, 10 ** (lo + (hi - lo) * v / 1000));
}
function block() {
  const s = +$('block-s').value, n = +$('block-n').value, tilt = tiltFromSlider(+$('block-tilt').value);
  $('block-s-value').textContent = s.toFixed(2);
  $('block-n-value').textContent = `${n} · ${2 ** n} points`;
  $('block-tilt-value').textContent = tilt === 0 ? '0° · aligned' : tilt > 0.01 ? `${(tilt * 180 / Math.PI).toFixed(1)}°` : `${(tilt * 180 / Math.PI).toExponential(1)}°`;
  const c = clear($('block-canvas')), left = 185, right = 870, y = cantorPoints(s, n);
  // row 1: the finite Cantor set
  c.fillText('Cantor coordinate', 10, 52);
  c.strokeStyle = grey; c.beginPath(); c.moveTo(left, 47); c.lineTo(right, 47); c.stroke();
  c.fillStyle = ochre;
  for (const v of y) { c.beginPath(); c.arc(left + v * (right - left), 47, 3.5, 0, 2 * Math.PI); c.fill(); }
  // row 2: one cell for every point, in the order of the heights (largest height first)
  const r = tiltClasses(s, n, tilt, 0);
  c.fillStyle = soft; c.fillText('Each point', 10, 122); c.fillText('at this tilt', 10, 142);
  const w = (right - left) / r.count;
  r.classes.forEach((cl, j) => {
    c.fillStyle = cl === 'cantor' ? ochre : cl === 'lacunary' ? blue : violet;
    c.fillRect(left + j * w, 100, Math.max(1, w - (w > 6 ? 2 : 0)), 50);
  });
  c.fillStyle = soft; c.font = '13px system-ui';
  c.fillText('largest height', left, 172); c.textAlign = 'right'; c.fillText('smallest height', right, 172); c.textAlign = 'left';
  const cantor = r.count - r.lacunary - r.between;
  $('block-reading').textContent = `${r.lacunary} point${r.lacunary === 1 ? '' : 's'} spread out like the heights (blue) · ${r.between} in between (violet) · ${cantor} placed like the Cantor set (ochre).`;
}

// ---------------------------------------------------------------- figure 2: four crossings
let mode = 'certified';
function pressures() {
  const eps = +$('cross-eps').value / 100;
  const par = mode === 'certified' ? CERTIFIED : mode === 'touch' ? touching() : unfold(eps);
  $('cross-eps-value').textContent = mode === 'unfold' ? eps.toFixed(2) : '—';
  for (const b of document.querySelectorAll('[data-mode]')) b.setAttribute('aria-pressed', String(b.dataset.mode === mode));
  const tmax = mode === 'certified' ? 5 : mode === 'touch' ? 3 : 5.6 * eps;
  const zeros = crossings(par, tmax, 4000);
  const c = clear($('cross-canvas')), l = 55, r = 870, mid = 150, amp = 105, N = 900;
  const vals = Array.from({length: N + 1}, (_, i) => difference(par, tmax * (i + 0.5) / (N + 1)));
  const root4 = v => Math.sign(v) * Math.abs(v) ** 0.25, top = Math.max(...vals.map(v => Math.abs(root4(v))), 1e-9);
  const xx = t => l + t / tmax * (r - l), yy = v => mid - root4(v) / top * amp;
  c.strokeStyle = grey; c.beginPath(); c.moveTo(l, mid); c.lineTo(r, mid); c.stroke();
  c.fillText('two-map column lower', l + 6, mid + amp + 14); c.fillText('three-map column lower', l + 6, mid - amp - 4);
  c.strokeStyle = ink; c.lineWidth = 2.5; c.beginPath();
  vals.forEach((v, i) => { const t = tmax * (i + 0.5) / (N + 1); i ? c.lineTo(xx(t), yy(v)) : c.moveTo(xx(t), yy(v)); });
  c.stroke();
  c.fillStyle = ochre;
  for (const z of zeros) { c.beginPath(); c.arc(xx(z), mid, 5, 0, 2 * Math.PI); c.fill(); }
  // strip: which column is the lower one
  vals.forEach((v, i) => { c.fillStyle = v < 0 ? blue : violet; c.fillRect(l + i * (r - l) / (N + 1), 285, (r - l) / (N + 1) + 1, 16); });
  c.fillStyle = soft; c.font = '13px system-ui'; c.fillText('t = 0', l, 320); c.textAlign = 'right'; c.fillText(`t = ${tmax.toFixed(2)}`, r, 320); c.textAlign = 'left';
  const parts = zeros.length + 1;
  $('cross-reading').textContent = mode === 'touch'
    ? `The two pressures touch at t = 0 to order four and do not cross: α = ${par.alpha.toFixed(4)}, p = ${par.p.toFixed(4)}, q = ${par.q.toFixed(4)}, d = ${par.d.toFixed(4)}.`
    : `${zeros.length} crossings at t = ${zeros.map(z => z.toFixed(3)).join(', ')} · ${parts} parts · ${2 * parts} transitions · α = ${par.alpha.toFixed(4)}, p = ${par.p.toFixed(4)}, q = ${par.q.toFixed(4)}, d = ${par.d.toFixed(5)}.`;
}

// ---------------------------------------------------------------- bounds
function table() {
  const n = +$('bound-n').value, b = bounds(n);
  $('bound-n-value').textContent = String(n);
  $('bound-lower').textContent = String(b.lower);
  $('bound-upper').textContent = String(b.upper);
  $('bound-note').textContent = n <= 5 ? 'The two bounds agree: the value is known.' : n === 6 ? 'The value is 10, 12 or 14.' : `The gap is ${b.upper - b.lower}. The lower bound is ${n <= 9 ? 'certified by an explicit carpet' : 'from Theorem 4'}.`;
}

for (const id of ['block-s', 'block-n', 'block-tilt']) $(id).addEventListener('input', block);
$('block-aligned').addEventListener('click', () => { $('block-tilt').value = 0; block(); });
$('block-away').addEventListener('click', () => { $('block-tilt').value = 1000; block(); });
for (const b of document.querySelectorAll('[data-mode]')) b.addEventListener('click', () => { mode = b.dataset.mode; pressures(); });
$('cross-eps').addEventListener('input', () => { mode = 'unfold'; pressures(); });
$('bound-n').addEventListener('input', table);
block(); pressures(); table();
document.documentElement.dataset.ready = 'true';
