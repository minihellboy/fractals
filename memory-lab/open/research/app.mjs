import {$, $$, PAPER, BLUE, OCHRE} from '../../book.mjs';
import {exhibit, playable, plot, LINE, MUTED} from '../../exhibit.mjs';
import {dimensionEvidence, GAP_PARAMETER, occupationFamily, claimedSegmentBound} from './engine.mjs';

const cards = $$('.question');
function filter() {
  const term = $('#research-search').value.trim().toLocaleLowerCase(), topic = $('#research-topic').value, status = $('#research-status').value;
  let count = 0;
  for (const card of cards) {
    card.hidden = Boolean((topic && card.dataset.topic !== topic) || (status && card.dataset.status !== status) || (term && !card.textContent.toLocaleLowerCase().includes(term)));
    if (!card.hidden) count++;
  }
  $('#research-count').textContent = `${count} of ${cards.length} questions`;
  $('#research-empty').hidden = count !== 0;
}
for (const id of ['research-search', 'research-topic', 'research-status']) $('#'+id).addEventListener('input', filter);
$('#research-reset').addEventListener('click', () => { for (const id of ['research-search', 'research-topic', 'research-status']) $('#'+id).value = ''; filter(); });
filter();

exhibit('#fig-evidence', () => {
  const canvas = $('#evidence-canvas'), ctx = canvas.getContext('2d'), input = $('#evidence-a');
  let a = .7, exactGap = false, sweep = null;
  const draw = () => {
    const W = canvas.width, H = canvas.height, L = 55, R = 18, T = 25, B = 45, px = v => L + (v - .35) / .63 * (W - L - R), py = v => H - B - (v - 1) * (H - T - B);
    ctx.fillStyle = PAPER; ctx.fillRect(0, 0, W, H);
    ctx.fillStyle = 'rgba(49,94,180,.13)'; ctx.beginPath(); ctx.moveTo(px(.5), py(2));ctx.lineTo(px(.98),py(2));
    for (let i = 98; i >= 50; i--) ctx.lineTo(px(i / 100),py(2+Math.log2(i/100)));
    ctx.closePath();ctx.fill();
    ctx.font = '16px Geist, sans-serif'; ctx.fillStyle=MUTED;ctx.textAlign='right';
    for (const y of [1,1.25,1.5,1.75,2]) {ctx.fillText(y.toFixed(2),L-9,py(y)+5);ctx.strokeStyle=LINE;ctx.beginPath();ctx.moveTo(L,py(y));ctx.lineTo(W-R,py(y));ctx.stroke();}
    ctx.textAlign='center';for(const x of [.4,.5,.6,.7,.8,.9])ctx.fillText(x.toFixed(1),px(x),H-20);
    ctx.fillText('amplitude a · base 2',W/2,H-1);
    ctx.strokeStyle=BLUE;ctx.lineWidth=3;ctx.beginPath();
    for(let i=35;i<=98;i++){const x=i/100,y=x<=.5?1:2+Math.log2(x);ctx[i===35?'moveTo':'lineTo'](px(x),py(y));}ctx.stroke();
    ctx.fillStyle=MUTED;ctx.font='15px Geist, sans-serif';ctx.fillText('possible range · upper edge excluded',px(.73),py(1.9));
    if(sweep && $('#evidence-numerics').checked){ctx.strokeStyle=OCHRE;ctx.lineWidth=1.6;ctx.setLineDash([4,3]);ctx.beginPath();sweep.bounds.forEach((v,i)=>ctx[i?'lineTo':'moveTo'](px(sweep.from+i*sweep.step),py(v)));ctx.stroke();ctx.setLineDash([]);}
    for(const [x,y] of [[GAP_PARAMETER,8/7],[.7,1.58]]){ctx.strokeStyle=OCHRE;ctx.lineWidth=3;ctx.beginPath();ctx.moveTo(px(x)-7,py(y));ctx.lineTo(px(x)+7,py(y));ctx.stroke();}
    const evidence=dimensionEvidence(a,exactGap);ctx.strokeStyle=OCHRE;ctx.lineWidth=2;ctx.beginPath();ctx.moveTo(px(a),py(evidence.lower));ctx.lineTo(px(a),py(evidence.upper));ctx.stroke();
    for(const y of [evidence.lower,evidence.upper]){ctx.beginPath();ctx.arc(px(a),py(y),5,0,2*Math.PI);ctx.fillStyle=y===2?PAPER:OCHRE;ctx.fill();ctx.stroke();}
    $('#evidence-a-value').textContent=exactGap?`algebraic a ≈ ${a.toFixed(6)}`:a.toFixed(3);
    $('#evidence-box').textContent=evidence.box.toFixed(4);
    $('#evidence-range').textContent=evidence.lower===evidence.upper?'A = 1':`${evidence.lower.toFixed(4)} ≤ A ${evidence.upper===2?'<':'≤'} ${evidence.upper.toFixed(4)}`;
    $('#evidence-status').textContent=evidence.status;$('#evidence-note').textContent=evidence.note;
    $$('#fig-evidence [data-parameter]').forEach(b=>b.setAttribute('aria-pressed',b.dataset.parameter==='gap'?exactGap:!exactGap&&Number(b.dataset.parameter)===a));
  };
  input.addEventListener('input',()=>{a=Number(input.value);exactGap=false;draw();});
  $$('#fig-evidence [data-parameter]').forEach(b=>b.addEventListener('click',()=>{input.dispatchEvent(new Event('playstop'));exactGap=b.dataset.parameter==='gap';a=exactGap?GAP_PARAMETER:Number(b.dataset.parameter);input.value=a;draw();}));
  $('#evidence-numerics').addEventListener('change',async()=>{
    if(!sweep){try{const response=await fetch('../takagi-sweep.json');if(!response.ok)throw new Error();const data=await response.json();sweep={from:data.from,step:data.step,bounds:data.bounds};}catch{ $('#evidence-numerics').checked=false;$('#evidence-load').textContent='The numerical table could not be loaded. The source-backed band remains available.'; }}draw();
  });
  draw();
});

exhibit('#fig-uniform',()=>{
  const canvas=$('#uniform-canvas'),ctx=canvas.getContext('2d');let family;
  const draw=()=>{
    const selected=Number($('#uniform-tilt').value),p=family.profiles[selected],W=canvas.width,H=canvas.height,L=54,T=20,B=36,iw=W-L-16,ih=H-T-B;
    ctx.fillStyle=PAPER;ctx.fillRect(0,0,W,H);
    for(let row=0;row<family.rows;row++)for(let b=0;b<family.bins;b++){
      const strength=Math.log1p(family.profiles[row].density[b])/Math.log1p(family.peak);
      ctx.fillStyle=`rgba(49,94,180,${strength})`;ctx.fillRect(L+b*iw/family.bins,T+row*ih/family.rows,iw/family.bins+.5,ih/family.rows+.5);
    }
    ctx.strokeStyle=OCHRE;ctx.lineWidth=2;ctx.strokeRect(L,T+selected*ih/family.rows,iw,ih/family.rows);
    ctx.fillStyle=MUTED;ctx.font='15px Geist, sans-serif';ctx.textAlign='right';
    for(const [row,label]of [[0,-family.reach],[20,0],[40,family.reach]])ctx.fillText(label.toFixed(2),L-7,T+(row+.5)*ih/family.rows+5);
    ctx.textAlign='center';for(let k=0;k<=4;k++)ctx.fillText((family.min+(family.max-family.min)*k/4).toFixed(1),L+iw*k/4,H-14);
    const points=[...p.density].map((v,i)=>[family.min+(i+.5)*family.dy,v]);
    plot($('#uniform-profile'),[],{curves:[{points}],xrange:[family.min,family.max],yrange:[0,family.peak*1.1],xlabel:'height y',ylabel:'estimated density',yticks:[{at:0,label:'0'},{at:family.peak,label:family.peak.toFixed(1)}]});
    $('#uniform-a-value').textContent=Number($('#uniform-a').value).toFixed(2);$('#uniform-tilt-value').textContent=p.tilt.toFixed(3);
    $('#uniform-resolution-value').textContent=`${family.bins} height bins · ${family.rows} tilts · ${family.samples.toLocaleString('en')} samples per row`;
    $('#uniform-one').textContent=p.l2.toFixed(3);$('#uniform-all').textContent=family.maxL2.toFixed(3);$('#uniform-peak').textContent=family.peak.toFixed(3);
    $('#uniform-description').textContent=`Selected tilt ${p.tilt.toFixed(3)} has estimated L² norm ${p.l2.toFixed(3)}. The largest across ${family.rows} sampled tilts is ${family.maxL2.toFixed(3)}. Finite sampling cannot bound every tilt or finer scale.`;
  };
  const compute=()=>{family=occupationFamily(Number($('#uniform-a').value),2**Number($('#uniform-resolution').value));draw();};
  $('#uniform-a').addEventListener('input',compute);$('#uniform-resolution').addEventListener('input',compute);$('#uniform-tilt').addEventListener('input',draw);compute();
});

exhibit('#fig-audit',()=>{
  const draw=()=>{const theta=Number($('#audit-theta').value);$('#audit-theta-value').textContent=theta.toFixed(2);$('#audit-false').textContent=claimedSegmentBound(theta).toFixed(4);
    plot($('#audit-plot'),[{x:theta,y:1,colour:BLUE},{x:theta,y:claimedSegmentBound(theta),colour:OCHRE}],{curves:[{points:[[0,1],[.49,1]],colour:BLUE},{points:Array.from({length:50},(_,i)=>[i/100,claimedSegmentBound(i/100)]),colour:OCHRE}],xrange:[0,.5],yrange:[.95,1.55],xlabel:'scale parameter θ',ylabel:'spectrum',xticks:[{at:0,label:'0'},{at:.25,label:'¼'},{at:.5,label:'½'}],yticks:[{at:1,label:'1'},{at:1.5,label:'1.5'}]});};
  $('#audit-theta').addEventListener('input',draw);draw();
});

playable();document.documentElement.dataset.ready='true';
