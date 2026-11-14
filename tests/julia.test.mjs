import test from 'node:test';
import assert from 'node:assert/strict';
import {add, sub, mul, scale, abs, arg, polar, pow, sqrt, roots, step, escapeRadius, orbit, escapeStep, sample, shade, INK, SHEET, fixedPoints, cardioid, inCardioid, inPeriod2Disc, criticalFate, centre, backwardOrbit, ruelle, landing} from '../memory-lab/julia/engine.mjs';
import {presets, bulbCentre} from '../memory-lab/julia/presets.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near=(x,y,tol=1e-9)=>assert.ok(Math.abs(x-y)<tol,`${x} ≠ ${y}`);
const close=(a,b,tol=1e-9)=>assert.ok(abs(sub(a,b))<tol,`${a} ≠ ${b}`);
const c0=id=>presets.find(p=>p.id===id).c;
test('square roots and d-th roots undo powers',()=>{
 const random=seededRandom(3);
 for(let k=0;k<200;k++){const a=[4*random()-2,4*random()-2];const r=sqrt(a);close(mul(r,r),a,1e-12);assert.ok(r[0]>=0);
  for(const d of [2,3,5]){const list=roots(a,d);assert.equal(list.length,d);for(const w of list)close(pow(w,d),a,1e-11);}}
 close(sqrt([-4,0]),[0,2]);close(sqrt([0,0]),[0,0]);
});
test('escape lemma: beyond max(2, |c|) every step moves outwards',()=>{
 const random=seededRandom(5);
 for(let k=0;k<2000;k++){
  const c=polar(3*random(),7*random()),R=Math.max(2,abs(c));near(escapeRadius(c),R);
  const z=polar(R*(1+1e-6+2*random()),7*random()),w=step(z,c);
  assert.ok(abs(w)>abs(z),`|f(z)| = ${abs(w)} ≤ |z| = ${abs(z)}`);assert.ok(abs(w)>=abs(z)*(abs(z)-1)-1e-9);
  assert.equal(escapeStep(z,c),0);
 }
 // The same argument for z^d + c gives the radius max(|c|, 2^(1/(d−1))).
 near(escapeRadius([0,0],3),Math.SQRT2);near(escapeRadius([0,0],5),2**.25);
 for(let k=0;k<500;k++){const d=3+Math.floor(3*random()),c=polar(2*random(),7*random()),z=polar(escapeRadius(c,d)*(1+1e-6+random()),7*random());assert.ok(abs(step(z,c,d))>abs(z));}
});
test('orbits and escape steps',()=>{
 assert.deepEqual(orbit([0,0],[0,1],4),[[0,0],[0,1],[-1,1],[0,-1],[-1,1]]);
 assert.equal(escapeStep([0,0],[1,0]),3);            // 0, 1, 2, 5: first beyond radius 2 at step 3
 assert.equal(escapeStep([0,0],[-1,0],5000),null);   // 0, −1, 0, −1, …
 assert.equal(escapeStep([3,0],[0,0]),0);
});
test('fixed points solve z² − z + c = 0 and β never attracts',()=>{
 const random=seededRandom(9);
 for(let k=0;k<500;k++){
  const c=[4*random()-2,4*random()-2],f=fixedPoints(c);
  close(step(f.alpha,c),f.alpha,1e-11);close(step(f.beta,c),f.beta,1e-11);close(add(f.alpha,f.beta),[1,0],1e-12);close(mul(f.alpha,f.beta),c,1e-11);
  close(f.lambdaBeta,scale(f.beta,2));assert.ok(abs(f.lambdaBeta)>=1-1e-12);assert.ok(abs(f.lambdaBeta)>=abs(f.lambdaAlpha)-1e-12);
  // α attracts exactly inside the main cardioid.
  if(Math.abs(abs(f.lambdaAlpha)-1)>1e-6)assert.equal(abs(f.lambdaAlpha)<1,inCardioid(c));
 }
 const b=fixedPoints([-1,0]);near(b.beta[0],(1+Math.sqrt(5))/2);near(b.lambdaBeta[0],1+Math.sqrt(5));near(b.lambdaBeta[1],0);
});
test('the cardioid is parametrised by the multiplier of α',()=>{
 const random=seededRandom(11);
 for(let k=0;k<60;k++){
  const mu=polar(.05+.85*random(),7*random()),c=cardioid(mu),fate=criticalFate(c,{maxIter:20000});
  assert.ok(inCardioid(c));close(fixedPoints(c).lambdaAlpha,mu,1e-10);
  assert.equal(fate.type,'cycle');assert.equal(fate.period,1);close(fate.multiplier,mu,1e-6);
 }
 close(cardioid([1,0]),[.25,0]);close(cardioid([-1,0]),[-.75,0]);
 assert.ok(!inCardioid([.3,0]));assert.ok(!inCardioid([-1,0]));assert.ok(inCardioid([0,0]));
});
test('in the disc |c + 1| < ¼ a 2-cycle attracts, with multiplier 4(c + 1)',()=>{
 const random=seededRandom(13);
 for(let k=0;k<60;k++){
  const c=add([-1,0],polar(.23*random(),7*random())),fate=criticalFate(c,{maxIter:20000});
  assert.ok(inPeriod2Disc(c));assert.equal(fate.period,2);close(fate.multiplier,scale(add(c,[1,0]),4),1e-6);
 }
 assert.ok(!inPeriod2Disc([-1.3,0]));
});
test('the bulb at internal angle p/q has period q, and its centre is superattracting',()=>{
 for(const [p,q] of [[1,2],[1,3],[2,3],[1,4],[1,5],[2,5],[1,6],[3,7]]){
  const c=bulbCentre(p,q),fate=criticalFate(c);
  assert.equal(fate.type,'cycle');assert.equal(fate.period,q,`${p}/${q}`);assert.ok(fate.abs<1e-6);
  close(orbit([0,0],c,q).at(-1),[0,0],1e-12);
  // Just beyond the root point c(e^{2πip/q}) the q-cycle already attracts.
  assert.equal(criticalFate(cardioid(polar(1.04,2*Math.PI*p/q)),{maxIter:20000}).period,q);
 }
 close(bulbCentre(1,2),[-1,0],1e-12);close(bulbCentre(1,3),[-.1225611669,.7448617666],1e-9);close(bulbCentre(1,4),[.2822713908,.5300606176],1e-9);
});
test('the airplane is the real root of c³ + 2c² + c + 1',()=>{
 const c=centre([-1.75,0],3);near(c[1],0);near(c[0]**3+2*c[0]**2+c[0]+1,0,1e-12);near(c[0],-1.7548776662,1e-9);
 close(c,c0('airplane'),1e-12);assert.equal(criticalFate(c).period,3);
});
test('every preset has the fate its note claims',()=>{
 const fate=id=>criticalFate(c0(id));
 assert.equal(fate('circle').period,1);assert.equal(fate('spiral').period,1);near(fate('spiral').abs,.86,1e-6);
 assert.equal(fate('basilica').period,2);assert.equal(fate('rabbit').period,3);assert.equal(fate('kink').period,4);assert.equal(fate('airplane').period,3);
 for(const id of ['dendrite','cauliflower','sanmarco','siegel'])assert.equal(fate(id).type,'bounded',id);
 for(const id of ['dust','filigree'])assert.equal(fate(id).type,'escapes',id);
 near(abs(fixedPoints(c0('siegel')).lambdaAlpha),1,1e-12);near(arg(fixedPoints(c0('siegel')).lambdaAlpha)/(2*Math.PI)+1,(Math.sqrt(5)-1)/2,1e-12);
 // The rabbit's α repels with a turn of very nearly one third.
 const rabbit=fixedPoints(c0('rabbit'));assert.ok(abs(rabbit.lambdaAlpha)>1);near(arg(rabbit.lambdaAlpha)/(2*Math.PI),1/3,2e-3);
});
test('Misiurewicz points are bounded without an attracting cycle',()=>{
 const o=orbit([0,0],[0,1],6);assert.deepEqual(o[2],[-1,1]);assert.deepEqual(o[3],[0,-1]);assert.deepEqual(o[4],[-1,1]);
 // The cycle {−1 + i, −i} repels: its multiplier is 4(−1 + i)(−i) = 4 + 4i.
 close(mul(scale([-1,1],2),scale([0,-1],2)),[4,4]);
 assert.equal(criticalFate([0,1]).type,'bounded');assert.equal(criticalFate([-2,0]).type,'bounded');
});
test('period doubling along the real axis',()=>{
 for(const [c,period] of [[0,1],[-.7,1],[-.8,2],[-1.2,2],[-1.3,4],[-1.36,4],[-1.38,8]])assert.equal(criticalFate([c,0],{maxIter:60000}).period,period,`c = ${c}`);
 assert.equal(criticalFate([.26,0]).type,'escapes');assert.equal(criticalFate([-2.01,0]).type,'escapes');
});
test('the periods double at −¾ and −5/4, and the centres of period 2ⁿ approach the Feigenbaum point at the rate δ',()=>{
 // The text quotes δ = 4.6692… and the limit c = −1.401155…; both follow from the centres that Newton's method finds.
 const centres=[0,-1];let ratio=4.6;
 for(let n=2;n<=10;n++){const guess=centres[n-1]+(centres[n-1]-centres[n-2])/ratio,c=centre([guess,0],2**n);near(c[1],0);ratio=(centres[n-1]-centres[n-2])/(c[0]-centres[n-1]);centres.push(c[0]);
  assert.equal(criticalFate(c,{maxIter:60000,maxPeriod:2048}).period,2**n,`period ${2**n}`);}
 near(ratio,4.6692,2e-4);near(centres[10]+(centres[10]-centres[9])/(ratio-1),-1.401155,1e-6);near(centres[2],-1.3107026413,1e-9);
 for(const [c,period] of [[-.74,1],[-.76,2],[-1.24,2],[-1.26,4]])assert.equal(criticalFate([c,0],{maxIter:200000}).period,period,`c = ${c}`);
});
test('the multiplier μ of α chooses c: inside the unit disc α attracts, beyond it at p/q of a turn a q-cycle does',()=>{
 for(const turn of [.05,.2,.334,.5,.77])for(const length of [.5,.8,.96]){const c=cardioid(polar(length,2*Math.PI*turn));assert.ok(inCardioid(c));close(fixedPoints(c).lambdaAlpha,polar(length,2*Math.PI*turn),1e-10);}
 // the values that the figure of chapter 6 starts from and that its text suggests
 assert.equal(criticalFate(cardioid(polar(1.04,2*Math.PI*.334)),{maxIter:3000}).period,3);assert.equal(criticalFate(cardioid(polar(1.04,Math.PI)),{maxIter:3000}).period,2);
 assert.equal(criticalFate(cardioid(polar(1.04,2*Math.PI*.29)),{maxIter:3000}).type,'escapes');
 // μ and 2 − μ give the same c, so a μ just outside the unit disc near a turn of 0 is inside the cardioid again
 close(cardioid([1.04,0]),cardioid([.96,0]),1e-12);assert.ok(inCardioid(cardioid([1.04,0])));
});
test('slow escapes count π: past the cusp and above the valley at −¾',()=>{
 for(const e of [1e-4,1e-5,1e-6])near(escapeStep([0,0],[.25+e,0],1e7)*Math.sqrt(e),Math.PI,.03);
 for(const e of [1e-3,1e-4,1e-5])near(escapeStep([0,0],[-.75,e],1e7)*e,Math.PI,.02);
});
test('the backward orbit inverts the map and settles on the Julia set',()=>{
 for(const id of ['basilica','rabbit','dust','spiral']){
  const c=c0(id),start=[1.25,1.05],points=backwardOrbit(c,400,{start,seed:4});
  let previous=start;
  for(let k=0;k<400;k++){const z=[points[2*k],points[2*k+1]];close(step(z,c),previous,1e-10);previous=z;}
  // After a few steps the points are on J to rounding error: they do not escape, and sit within the escape radius.
  for(let k=30;k<400;k++){const z=[points[2*k],points[2*k+1]];assert.ok(abs(z)<=escapeRadius(c));assert.ok(!sample(z,{c,maxIter:20}).escaped,`${id}: point ${k} escapes`);}
 }
 // For c = 0 the Julia set is the unit circle, reached at a geometric rate from any start but 0.
 const circle=backwardOrbit([0,0],80,{start:[3,-2]});
 for(let k=0;k<80;k++)near(Math.hypot(circle[2*k],circle[2*k+1]),Math.hypot(3,-2)**(.5**(k+1)),1e-12);
 near(Math.hypot(circle[158],circle[159]),1,1e-12);
 // Three inverse branches for z³ + c.
 const cubic=backwardOrbit([.2,.3],50,{d:3});let w=[1,1];for(let k=0;k<50;k++){const z=[cubic[2*k],cubic[2*k+1]];close(step(z,[.2,.3],3),w,1e-10);w=z;}
});
test('near a repelling fixed point the picture scales by the multiplier',()=>{
 // Distance to J at β + h is |λ| times the distance at β + h/λ, the closer to β the more exactly.
 for(const id of ['basilica','rabbit','dendrite']){
  const c=c0(id),{beta,lambdaBeta:l}=fixedPoints(c),inv=[l[0]/(l[0]**2+l[1]**2),-l[1]/(l[0]**2+l[1]**2)];
  let worst=0;
  for(const t of [.3,1.1,2.4,4,5.2]){
   let h=polar(2e-3,t),errors=[];
   for(let level=0;level<3;level++){
    const a=sample(add(beta,h),{c,maxIter:2000}),b=sample(add(beta,mul(h,inv)),{c,maxIter:2000});
    if(a.escaped&&b.escaped&&a.de>0&&b.de>0)errors.push(Math.abs(a.de/b.de/abs(l)-1));
    h=mul(h,inv);
   }
   if(errors.length)worst=Math.max(worst,errors.at(-1));
  }
  assert.ok(worst<.02,`${id}: scaling off by ${worst}`);
 }
});
test('escape-time samples and their shading',()=>{
 assert.equal(sample([0,0],{c:[0,0]}).escaped,false);assert.deepEqual(shade(sample([0,0],{c:[0,0]}),.01),INK);
 const far=sample([1.6,1.2],{c:[0,0]});assert.ok(far.escaped);
 // For z², the distance from z to the unit circle is |z| − 1, and the estimate |z| ln|z| is close to it nearby.
 for(const r of [1.02,1.1,1.3]){const s=sample(polar(r,.7),{c:[0,0],maxIter:500});near(s.de,r*Math.log(r),1e-6);assert.ok(Math.abs(s.de/(r-1)-1)<.25);}
 const paper=shade(far,1e-4);assert.ok(paper.every((v,i)=>Math.abs(v-SHEET[i])<40));
 const edge=shade(sample(polar(1.0005,.3),{c:[0,0],maxIter:1000}),.01);assert.ok(edge.every((v,i)=>Math.abs(v-INK[i])<25));
 // On the map the pixel is c: 0 stays, 1 escapes, and the smooth count grows towards the boundary.
 assert.equal(sample([0,0],{mode:'mandel'}).escaped,false);assert.equal(sample([-1,0],{mode:'mandel'}).escaped,false);
 const out=[.5,.4,.3,.27].map(x=>sample([x,0],{mode:'mandel',maxIter:1000}));assert.ok(out.every(s=>s.escaped));
 for(let k=1;k<out.length;k++){assert.ok(out[k].nu>out[k-1].nu);assert.ok(out[k].de<out[k-1].de);}
});
test('other exponents: one critical point, d − 1 fold symmetry of the map',()=>{
 const random=seededRandom(21);
 for(const d of [3,4,5]){
  assert.equal(criticalFate([0,0],{d}).period,1);
  for(let k=0;k<40;k++){const c=polar(1.3*random(),7*random()),turned=mul(c,polar(1,2*Math.PI/(d-1)));assert.equal(criticalFate(c,{d,maxIter:400}).type==='escapes',criticalFate(turned,{d,maxIter:400}).type==='escapes');}
 }
});
test('Ruelle second-order dimension',()=>{near(ruelle([0,0]),1);near(ruelle([.1,0]),1+.01/(4*Math.log(2)));near(ruelle([0,.1]),ruelle([.1,0]));});
test('Ruelle for z^d + c: 4 log d in place of 4 log 2, and d = 2 unchanged', () => {
  near(ruelle([.06, .08], 2), ruelle([.06, .08])); near(ruelle([.06, .08]), 1 + .01 / (4 * Math.log(2)));
  for (const d of [3, 4, 5]) { near(ruelle([.1, 0], d), 1 + .01 / (4 * Math.log(d))); assert.ok(ruelle([.1, 0], d) < ruelle([.1, 0], d - 1)); near(ruelle([0, 0], d), 1); }
});
test('landing: the cycle on which the orbit of 0 lands at a Misiurewicz point, and its multiplier', () => {
  // c = i: 0, i, −1 + i, −i, −1 + i, … lands after 2 steps on a cycle of period 2 with multiplier 4 + 4i (Tan Lei's ratio)
  const atI = landing([0, 1]); assert.deepEqual([atI.preperiod, atI.period], [2, 2]); near(atI.multiplier[0], 4); near(atI.multiplier[1], 4);
  near(abs(atI.multiplier), 4 * Math.SQRT2); near(arg(atI.multiplier), Math.PI / 4);
  // c = −2: 0, −2, 2, 2, … lands on the fixed point 2, whose multiplier is 4
  const tip = landing([-2, 0]); assert.deepEqual([tip.preperiod, tip.period], [2, 1]); near(tip.multiplier[0], 4); near(tip.multiplier[1], 0);
  // not Misiurewicz points: a centre (0 is periodic), an escaping orbit, an attracting cycle that is only approached
  assert.equal(landing([0, 0]), null); assert.equal(landing([-1, 0]), null); assert.equal(landing([1, 0]), null); assert.equal(landing([-.5, .1]), null);
});

test('π at the root of the period-4 bulb on the real axis', () => {
 // Brockmoeller, Scherz and Srkalovic (arXiv:2505.07138) state the observation for c = −5/4 − t² + it: N·|t| → π/2.
 for (const t of [1e-3, 1e-4]) assert.ok(Math.abs(escapeStep([0, 0], [-1.25 - t * t, t], 1e7) * t - Math.PI / 2) < .02);
});
test('Tan Lei: the self-similarity ratio at c = i is the multiplier 4 + 4i of the cycle {−1 + i, −i}', () => {
 const c = [0, 1], path = orbit([0, 0], c, 5);   // 0, i, −1 + i, −i, −1 + i, −i
 assert.ok(abs(sub(path[2], [-1, 1])) < 1e-12 && abs(sub(path[3], [0, -1])) < 1e-12 && abs(sub(path[4], path[2])) < 1e-12);
 const rho = mul(scale(path[2], 2), scale(path[3], 2)); assert.ok(abs(sub(rho, [4, 4])) < 1e-12); assert.ok(Math.abs(abs(rho) - 4 * Math.SQRT2) < 1e-12 && Math.abs(arg(rho) - Math.PI / 4) < 1e-12);
});
