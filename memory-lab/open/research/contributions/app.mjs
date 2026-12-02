import {transitionBounds,pressure} from './engine.mjs';
const $=id=>document.getElementById(id);
function setup(id){const c=$(id),ctx=c.getContext('2d');ctx.clearRect(0,0,c.width,c.height);ctx.font='15px sans-serif';ctx.fillStyle='#655f58';return [ctx,c.width,c.height];}
function line(ctx,points,color,width=2){ctx.beginPath();points.forEach(([x,y],i)=>i?ctx.lineTo(x,y):ctx.moveTo(x,y));ctx.strokeStyle=color;ctx.lineWidth=width;ctx.stroke();}
function drawBounds(){const n=Number($('map-count').value),b=transitionBounds(n);$('map-count-value').textContent=n;for(const key of ['lower','upper','corners'])$('bound-'+key).textContent=b[key];
  const [ctx,w,h]=setup('bounds-canvas'),x=v=>55+(v-3)/37*(w-90),max=transitionBounds(40).upper,y=v=>h-40-v/max*(h-70);
  line(ctx,[[55,20],[55,h-40],[w-35,h-40]],'#aaa49a',1);ctx.fillText('Number of transitions',60,18);ctx.fillText('N = 40',w-83,h-12);ctx.fillText('3',50,h-12);
  for(const [key,color] of [['upper','#285b70'],['lower','#b77a25']]){line(ctx,Array.from({length:38},(_,i)=>[x(i+3),y(transitionBounds(i+3)[key])]),color,2.5);ctx.fillStyle=color;ctx.beginPath();ctx.arc(x(n),y(b[key]),5,0,Math.PI*2);ctx.fill();}
  ctx.fillStyle='#285b70';ctx.fillText('Upper bound',w-190,48);ctx.fillStyle='#98631c';ctx.fillText('Constructive lower bound',w-235,h-58);
  $('bounds-canvas').setAttribute('aria-label',`At N=${n}, ${b.lower} ≤ f(N) ≤ ${b.upper}; exact maximum corners ${b.corners}.`);
}
function drawPressure(){const s=Number($('pressure-split').value);$('pressure-split-value').textContent=s.toFixed(2);const [ctx,w,h]=setup('pressure-canvas'),x=t=>50+t/.7*(w-80),y=v=>h-40-(v+1.05)/1.2*(h-65),p=[.1,.35];
  line(ctx,[[50,20],[50,h-40],[w-30,h-40]],'#aaa49a',1);line(ctx,[[50,y(0)],[w-30,y(0)]],'#bbb5ac',1);ctx.fillText('Pressure ψ(t)',55,18);ctx.fillText('t = 0.7',w-84,h-10);
  p.forEach((v,j)=>line(ctx,Array.from({length:201},(_,i)=>[x(i*.0035),y(pressure(v,i*.0035,s))]),j?'#b77a25':'#4c91ad',2));
  line(ctx,Array.from({length:201},(_,i)=>[x(i*.0035),y(Math.min(...p.map(v=>pressure(v,i*.0035,s))))]),'#252d31',4);
  $('pressure-description').textContent=s===0?'Equal heights: two affine pressure pieces, giving two first-order corners.':'Unequal heights: two strictly concave pieces; the construction gives four second-order transitions.';
}
$('map-count').addEventListener('input',drawBounds);$('pressure-split').addEventListener('input',drawPressure);drawBounds();drawPressure();document.documentElement.dataset.ready='true';
