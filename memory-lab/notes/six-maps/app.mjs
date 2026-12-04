import {CERTIFIED, difference, crossings} from '../../open/research/deeper/engine.mjs';
import {palette, followPalette} from '../../experiments/palette.mjs';
const canvas = document.querySelector('canvas'), ctx = canvas.getContext('2d');
const left = 0.5, right = 4.25, inset = 58, baseline = 151;
const x = t => inset + (t - left) / (right - left) * (canvas.width - inset * 2);
const y = f => baseline - 96000 * f;
followPalette(() => {
  const c = palette();
  ctx.fillStyle = c.paper; ctx.fillRect(0, 0, canvas.width, canvas.height);
  ctx.strokeStyle = c.line; ctx.beginPath(); ctx.moveTo(inset, baseline); ctx.lineTo(x(right), baseline); ctx.stroke();
  ctx.strokeStyle = c.blue; ctx.lineWidth = 2.5; ctx.beginPath();
  for (let i=0; i<=640; i++) {
    const t = left + (right-left)*i/640, ordinate = y(difference(CERTIFIED, t));
    if (i) ctx.lineTo(x(t), ordinate); else ctx.moveTo(x(t), ordinate);
  }
  ctx.stroke(); ctx.fillStyle = c.ochre;
  for (const t of crossings(CERTIFIED, right)) {
    ctx.beginPath(); ctx.arc(x(t), baseline, 5, 0, 2*Math.PI); ctx.fill();
  }
  ctx.fillStyle = c.ink; ctx.font = '17px system-ui';
  ctx.fillText('Pressure difference', inset, 24);
  for (const t of [0.5,1,2,3,4]) {
    ctx.fillRect(x(t), baseline, 1, 5);
    ctx.fillText(String(t), x(t)-5, 246);
  }
  ctx.fillText('t', x(right), 246);
  ctx.fillText('0', inset-18, baseline+5);
});
