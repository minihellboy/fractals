import {palette, followPalette} from '/experiments/palette.mjs';
import {exactChebyshevMetrics} from '/julia/engine.mjs';

const $ = s => document.querySelector(s);

const c1 = $('#plot-chebyshev'), g1 = c1.getContext('2d');
const c2 = $('#plot-jacobian'), g2 = c2.getContext('2d');
const sX = $('#slit-x'), sT = $('#quat-angle');

function drawChebyshev() {
  const pal = palette();
  const W = c1.width, H = c1.height;
  const pad = {l: 58, r: 22, t: 24, b: 42};
  const pw = W - pad.l - pad.r, ph = H - pad.t - pad.b;

  g1.fillStyle = pal.paper || '#faf9f6';
  g1.fillRect(0, 0, W, H);

  const xMin = 2.0, xMax = 4.0, yMin = 0.0, yMax = 1.6;
  const tx = x => pad.l + (x - xMin) / (xMax - xMin) * pw;
  const ty = y => pad.t + (1 - (y - yMin) / (yMax - yMin)) * ph;

  // Grid & axes
  g1.strokeStyle = pal.line || '#ccc'; g1.lineWidth = 1;
  g1.beginPath();
  g1.moveTo(pad.l, pad.t); g1.lineTo(pad.l, H - pad.b); g1.lineTo(W - pad.r, H - pad.b);
  g1.stroke();

  g1.font = '12px GeistMono, monospace'; g1.fillStyle = pal.ink || '#222';
  for (const y of [0.25, 0.5, 1.0, 1.5]) {
    const py = ty(y);
    g1.strokeStyle = y === 1.0 ? (pal.ink || '#222') : (pal.line || '#ddd');
    g1.setLineDash(y === 1.0 ? [6, 4] : [2, 4]);
    g1.beginPath(); g1.moveTo(pad.l, py); g1.lineTo(W - pad.r, py); g1.stroke();
    g1.setLineDash([]);
    g1.textAlign = 'right'; g1.fillText(y.toFixed(2), pad.l - 8, py + 4);
  }
  g1.textAlign = 'center';
  for (const x of [2.0, 2.5, 3.0, 3.5, 4.0]) {
    const px = tx(x);
    g1.fillText(x.toFixed(1), px, H - pad.b + 18);
  }
  g1.fillText('real coordinate x > 2 (c = −2)', pad.l + pw / 2, H - 8);

  // Shaded unsafe overshoot region (ratio > 1)
  g1.fillStyle = 'rgba(161,76,35,0.07)';
  g1.fillRect(pad.l, pad.t, pw, ty(1.0) - pad.t);
  g1.fillStyle = pal.ochre || '#a14c23'; g1.textAlign = 'left';
  g1.fillText('Too large: the estimate exceeds the true distance', pad.l + 10, pad.t + 16);

  // Plot strict Koebe ratio (blue) and textbook half ratio (ochre)
  const plotCurve = (fn, color) => {
    g1.strokeStyle = color; g1.lineWidth = 2.4; g1.beginPath();
    for (let i = 0; i <= 200; i++) {
      const x = 2.002 + (xMax - 2.002) * (i / 200);
      const y = fn(exactChebyshevMetrics(x));
      const px = tx(x), py = ty(Math.min(yMax, y));
      if (i === 0) g1.moveTo(px, py); else g1.lineTo(px, py);
    }
    g1.stroke();
  };
  plotCurve(m => m.koebeRatio, pal.blue || '#2d57a6');
  plotCurve(m => m.halfRatio, pal.ochre || '#a14c23');

  // Inspect marker at slider x
  const x = Number(sX.value);
  const m = exactChebyshevMetrics(x);
  const mx = tx(x);
  g1.strokeStyle = pal.ink || '#222'; g1.lineWidth = 1.2; g1.setLineDash([3, 3]);
  g1.beginPath(); g1.moveTo(mx, pad.t); g1.lineTo(mx, H - pad.b); g1.stroke();
  g1.setLineDash([]);

  for (const [val, col] of [[m.koebeRatio, pal.blue || '#2d57a6'], [m.halfRatio, pal.ochre || '#a14c23']]) {
    g1.fillStyle = col; g1.beginPath(); g1.arc(mx, ty(val), 5, 0, 2 * Math.PI); g1.fill();
  }

  // Curve legend
  g1.textAlign = 'right';
  g1.fillStyle = pal.ochre || '#a14c23'; g1.fillText('½ G/|∇G| / dist = (G/2)/tanh(G/2)', W - pad.r - 6, ty(m.halfRatio) - 10);
  g1.fillStyle = pal.blue || '#2d57a6'; g1.fillText('Koebe lower bound / dist = (1+e⁻ᴳ)²/4', W - pad.r - 6, ty(0.45));

  $('#slit-x-val').textContent = `x = ${x.toFixed(2)} (G = ${m.G.toFixed(3)})`;
  $('#c-truth').textContent = m.truth.toFixed(4);
  $('#c-koebe').textContent = m.koebeLo.toFixed(4);
  $('#c-half').textContent = m.deHalf.toFixed(4);
  $('#c-ratio').textContent = `${m.halfRatio.toFixed(4)}×`;
}

function drawJacobian() {
  const pal = palette();
  const W = c2.width, H = c2.height;
  const pad = {l: 58, r: 22, t: 24, b: 42};
  const pw = W - pad.l - pad.r, ph = H - pad.t - pad.b;

  g2.fillStyle = pal.paper || '#faf9f6';
  g2.fillRect(0, 0, W, H);

  const tx = deg => pad.l + (deg / 90) * pw;
  const ty = val => pad.t + (1 - val / 2.4) * ph;

  g2.strokeStyle = pal.line || '#ccc'; g2.lineWidth = 1;
  g2.beginPath();
  g2.moveTo(pad.l, pad.t); g2.lineTo(pad.l, H - pad.b); g2.lineTo(W - pad.r, H - pad.b);
  g2.stroke();

  g2.font = '12px GeistMono, monospace'; g2.fillStyle = pal.ink || '#222';
  for (const y of [0, 0.5, 1.0, 1.5, 2.0]) {
    const py = ty(y);
    g2.strokeStyle = pal.line || '#ddd'; g2.setLineDash([2, 4]);
    g2.beginPath(); g2.moveTo(pad.l, py); g2.lineTo(W - pad.r, py); g2.stroke();
    g2.setLineDash([]);
    g2.textAlign = 'right'; g2.fillText(y.toFixed(1), pad.l - 8, py + 4);
  }
  g2.textAlign = 'center';
  for (const d of [0, 30, 45, 60, 90]) g2.fillText(`${d}°`, tx(d), H - pad.b + 18);
  g2.fillText('angle θ of unit quaternion q from real axis (Re q = cos θ)', pad.l + pw / 2, H - 8);

  // Tangent singular value: constant 2|q| = 2 (also complex squaring)
  g2.strokeStyle = pal.blue || '#2d57a6'; g2.lineWidth = 2.4;
  g2.beginPath(); g2.moveTo(tx(0), ty(2)); g2.lineTo(tx(90), ty(2)); g2.stroke();

  // Orthogonal singular value: 2|Re q| = 2 cos θ
  g2.strokeStyle = pal.ochre || '#a14c23'; g2.lineWidth = 2.4;
  g2.beginPath();
  for (let d = 0; d <= 90; d++) {
    const px = tx(d), py = ty(2 * Math.cos(d * Math.PI / 180));
    if (d === 0) g2.moveTo(px, py); else g2.lineTo(px, py);
  }
  g2.stroke();

  // Marker at slider θ
  const deg = Number(sT.value), rad = deg * Math.PI / 180;
  const sOrth = 2 * Math.cos(rad), cond = 1 / Math.max(1e-6, Math.cos(rad));
  const mx = tx(deg);
  g2.strokeStyle = pal.ink || '#222'; g2.lineWidth = 1.2; g2.setLineDash([3, 3]);
  g2.beginPath(); g2.moveTo(mx, pad.t); g2.lineTo(mx, H - pad.b); g2.stroke();
  g2.setLineDash([]);
  g2.fillStyle = pal.blue || '#2d57a6'; g2.beginPath(); g2.arc(mx, ty(2), 5, 0, 2 * Math.PI); g2.fill();
  g2.fillStyle = pal.ochre || '#a14c23'; g2.beginPath(); g2.arc(mx, ty(sOrth), 5, 0, 2 * Math.PI); g2.fill();

  g2.textAlign = 'left';
  g2.fillStyle = pal.blue || '#2d57a6'; g2.fillText('σ₁ = σ₂ = 2|q| = 2.00 (the same in ℂ)', pad.l + 10, ty(2.14));
  g2.fillStyle = pal.ochre || '#a14c23'; g2.fillText(`σ₃ = σ₄ = 2|Re q| = ${sOrth.toFixed(3)} · stretch ratio = ${cond.toFixed(2)}`, pad.l + 10, ty(0.26));

  $('#quat-angle-val').textContent = `θ = ${deg}° · stretch ratio 1/cos θ = ${cond.toFixed(2)}`;
}

function drawAll() { drawChebyshev(); drawJacobian(); }
sX.addEventListener('input', drawChebyshev);
sT.addEventListener('input', drawJacobian);
followPalette(drawAll);
