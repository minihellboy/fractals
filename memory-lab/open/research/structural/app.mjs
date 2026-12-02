import {finiteBlock,angleFromSlider,tangentDents} from './engine.mjs';
const $=id=>document.getElementById(id);
const colors=['#285b70','#ad7728','#70548b','#397c65','#b14e4b','#57709e','#7a6a36','#965d80','#4e8587'];
function clear(canvas){const c=canvas.getContext('2d');c.clearRect(0,0,canvas.width,canvas.height);c.font='16px system-ui';c.fillStyle='#655f58';return c;}
function block(){
  const n=+$('block-n').value,angle=angleFromSlider(n,+$('block-angle').value),b=finiteBlock(n,angle);
  $('block-n-value').textContent=String(n);
  $('block-angle-value').textContent=angle===0?'0° · grid direction':`${(angle*180/Math.PI).toPrecision(3)}°`;
  const c=clear($('block-canvas')),left=180,right=865;
  [['Short grid coordinate',b.grid,colors[1]],['Lacunary heights',b.lacunary,colors[0]],['Projected positions',b.projected,colors[2]]].forEach(([name,values,color],i)=>{
    const y=55+90*i,lo=Math.min(...values),hi=Math.max(...values);
    c.fillStyle='#504b43';c.fillText(name,12,y+5);c.strokeStyle='#d2cec4';c.lineWidth=1;c.beginPath();c.moveTo(left,y);c.lineTo(right,y);c.stroke();
    c.fillStyle=color;for(const v of values){const x=left+(v-lo)/(hi-lo)*(right-left);c.beginPath();c.arc(x,y,4,0,2*Math.PI);c.fill();}
  });
  const guaranteed=Math.abs(angle)<b.epsilon/(100*n);
  $('block-reading').textContent=`${n} points · ε = ${b.epsilon.toExponential(3)} · smallest projected gap / diameter = ${(b.minGap/b.diameter).toPrecision(3)}. ${guaranteed?'Inside the proved grid-alignment window.':'Outside the guaranteed grid window; the transition shown is a finite-block calculation.'}`;
}
function envelope(){
  const k=+$('column-count').value,{s,base,lines,pieces,transitions}=tangentDents(k),c=clear($('envelope-canvas'));
  $('column-count-value').textContent=String(k);
  const l=45,r=865,top=45,bottom=215,scale=Math.max(...lines.map(x=>x.eta),.0000001)*2.5;
  const xx=t=>l+t/s*(r-l), yy=d=>130-d/scale*85;
  c.fillStyle='#655f58';c.fillText('Pressure − base (magnified)',l,23);
  c.save();c.beginPath();c.rect(l,top,r-l,bottom-top);c.clip();
  c.strokeStyle=colors[0];c.lineWidth=2;c.beginPath();c.moveTo(l,yy(0));c.lineTo(r,yy(0));c.stroke();
  lines.forEach((line,i)=>{c.strokeStyle=colors[(i+1)%colors.length];c.lineWidth=2;c.beginPath();for(let j=0;j<=1000;j++){const t=s*j/1000,y=yy(line.value(t)-base(t));j?c.lineTo(xx(t),y):c.moveTo(xx(t),y);}c.stroke();});
  c.strokeStyle='#292b28';c.lineWidth=3;c.beginPath();for(let j=0;j<=1000;j++){const t=s*j/1000,d=Math.min(0,...lines.map(line=>line.value(t)-base(t)));j?c.lineTo(xx(t),yy(d)):c.moveTo(xx(t),yy(d));}c.stroke();c.restore();
  for(let j=0;j<1000;j++){const t=s*(j+.5)/1000,values=[base(t),...lines.map(line=>line.value(t))],idx=values.indexOf(Math.min(...values));c.fillStyle=colors[idx%colors.length];c.fillRect(xx(s*j/1000),240,(r-l)/1000+1,18);}
  const word=['base'];for(let i=1;i<k;i++)word.push(String(i),'base');
  c.fillStyle='#504b43';c.fillText(k<=5?word.join(' → '):`${pieces} successive pieces: base, 1, base, 2, …, ${k-1}, base`,l,288);
  $('envelope-reading').textContent=`${k} active columns · ${pieces} pressure pieces · ${transitions} transitions after splitting equal heights · ${2*k+1} total maps with one inactive map.`;
}
let animation=null,last=0;
function stop(){if(animation!==null)cancelAnimationFrame(animation);animation=null;$('block-play').textContent='Animate angle';$('block-play').setAttribute('aria-pressed','false');}
function frame(t){if(t-last>35){const next=+$('block-angle').value+4;if(next>1000){stop();return;}$('block-angle').value=next;block();last=t;}animation=requestAnimationFrame(frame);}
$('block-play').addEventListener('click',()=>{if(animation!==null){stop();return;}if(+$('block-angle').value>=1000)$('block-angle').value=0;$('block-play').textContent='Pause angle';$('block-play').setAttribute('aria-pressed','true');animation=requestAnimationFrame(frame);});
for(const id of ['block-n','block-angle'])$(id).addEventListener('input',()=>{stop();block();});
$('block-aligned').addEventListener('click',()=>{stop();$('block-angle').value=0;block();});
$('block-away').addEventListener('click',()=>{stop();$('block-angle').value=1000;block();});
$('column-count').addEventListener('input',envelope);
document.addEventListener('visibilitychange',()=>{if(document.hidden)stop();});
block();envelope();document.documentElement.dataset.ready='true';
