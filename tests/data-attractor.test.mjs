import test from 'node:test';
import assert from 'node:assert/strict';
import {M_MAX, RADII, FIT, LORENZ, henonSeries, lorenzStep, lorenzFixedPoints, lorenzSeries, whiteNoise, randomWalk, RECORDS, record, normalise, pairCounter, correlationSums, bruteCount, fitSlope, eckmannRuelleBound} from '../memory-lab/data/engine-attractor.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
const near=(x,y,tol)=>assert.ok(Math.abs(x-y)<tol,`${x} is not within ${tol} of ${y}`);
const slopes=(series,options)=>{const {closer,pairs}=correlationSums(series,options);return closer.map(c=>fitSlope(c,pairs).slope);};

test('the radii are 2^(k/4 − 12): 49 of them, and every fourth one is an exact power of two',()=>{
 assert.equal(RADII.length,49);assert.equal(RADII[0],2**-12);assert.equal(RADII[48],1);
 for(let k=0;k<49;k++){near(Math.log2(RADII[k]),k/4-12,1e-12);if(k%4===0)assert.equal(RADII[k],2**(k/4-12));if(k)assert.ok(RADII[k]>RADII[k-1]);}
 // the fit of the figure covers 13 radii, from about 1.1% to about 8.8% of the spread
 assert.equal([...RADII].filter(r=>r>=FIT.from*(1-1e-12)&&r<=FIT.to*(1+1e-12)).length,13);near(FIT.from,.01105,1e-5);near(FIT.to,.08839,1e-5);
});

test('the count in bins equals a count pair by pair, for every m, with and without the Theiler correction',()=>{
 const samples=[henonSeries(260),whiteNoise(260,3),randomWalk(260,5),lorenzSeries(260)];
 for(const series of samples)for(const [tau,window] of [[1,0],[3,0],[2,7]]){
  const {closer,pairs,n}=correlationSums(series,{tau,window});assert.equal(n,series.length-(M_MAX-1)*tau);
  for(const m of [1,2,3,6])for(const k of [0,9,22,27,34,40,47,48]){const brute=bruteCount(series,RADII[k],{tau,window,m});assert.equal(pairs,brute.pairs);assert.equal(closer[m-1][k],brute.closer,`m=${m}, r=2^${k/4-12}, tau=${tau}, window=${window}`);}
  // the number of pairs that are more than `window` steps apart in time
  assert.equal(pairs,(n-window-1)*(n-window)/2);
 }
});

test('the fraction of close pairs grows with r and falls with m',()=>{
 // the distance is the largest coordinate difference, so one more coordinate can only move two points apart
 for(const series of [henonSeries(600),whiteNoise(600,2),randomWalk(700,2)]){
  const {closer,pairs}=correlationSums(series,{tau:2});
  for(let m=0;m<M_MAX;m++)for(let k=0;k<49;k++){if(k)assert.ok(closer[m][k]>=closer[m][k-1]);if(m)assert.ok(closer[m][k]<=closer[m-1][k]);assert.ok(closer[m][k]<=pairs);}
  // every pair of different values of the scaled record is closer than 1, except the pair of the smallest and the largest value
  assert.ok(pairs-closer[0][48]<=1);
 }
});

test('a count made in slices is the same as a count made in one piece, and an unfinished count is a fair sample',()=>{
 const series=henonSeries(1505),whole=correlationSums(series,{tau:1,window:10}),counter=pairCounter(series,{tau:1,window:10});
 let fraction=0,steps=0,half=null;
 while(fraction<1){const next=counter.advance(1);assert.ok(next>=fraction);fraction=next;steps++;if(!half&&fraction>.3&&fraction<.8)half=counter.sums();}
 assert.ok(steps>3,'the count should take several slices');const sliced=counter.sums();
 assert.equal(sliced.pairs,whole.pairs);for(let m=0;m<M_MAX;m++)assert.deepEqual(sliced.closer[m],whole.closer[m]);
 assert.equal(counter.advance(1),1);assert.equal(counter.sums().pairs,whole.pairs,'a finished count does not count again');
 assert.ok(half&&half.pairs<whole.pairs);
 // C(r) from the unfinished count is close to the final value where there are many pairs
 for(const k of [28,32,36])near(half.closer[1][k]/half.pairs,whole.closer[1][k]/whole.pairs,.06*whole.closer[1][k]/whole.pairs);
});

test('points on a line give the slope 1 in every embedding dimension',()=>{
 // a record that rises steadily: its delay vectors lie on a straight line in every dimension
 const ramp=Float64Array.from({length:3000},(_,t)=>t);
 for(const s of slopes(ramp,{tau:4}))near(s,1,.03);
 // points drawn at random on a segment
 near(slopes(whiteNoise(3000,11),{tau:1})[0],1,.04);
});

test('uniform points in a square give the slope 2, and in a cube the slope 3, as far as the formula for the fit range allows',()=>{
 // For independent uniform numbers the chance that two delay vectors are closer than r is exactly (2r − r²)^m.
 const series=whiteNoise(4005,5),{closer,pairs}=correlationSums(series,{tau:1});
 for(const m of [1,2,3])for(const k of [30,36,40,44]){const r=RADII[k],exact=(2*r-r*r)**m;near(closer[m-1][k]/pairs,exact,.04*exact);}
 // the slope of that formula between the two ends of the fit range is a little below m
 const exactSlope=m=>m*Math.log((2*FIT.to-FIT.to**2)/(2*FIT.from-FIT.from**2))/Math.log(FIT.to/FIT.from);near(exactSlope(2),1.962,.001);near(exactSlope(3),2.943,.001);
 const s=slopes(series,{tau:1});near(s[1],2,.08);near(s[1],exactSlope(2),.06);near(s[2],3,.15);near(s[2],exactSlope(3),.12);
});

test('for white noise the slope grows with the embedding dimension',()=>{
 const s=slopes(whiteNoise(4005,7),{tau:1,window:10});
 for(let m=1;m<4;m++){near(s[m-1],m,.12*m);assert.ok(s[m]>s[m-1]+.7,`slope ${s[m]} for m=${m+1} after ${s[m-1]}`);}
 assert.ok(s[4]>4);
 // with 1,000 points the high dimensions have too few close pairs for a fit: the slope is not a number
 const few=correlationSums(whiteNoise(1005,7),{tau:1});assert.ok(Number.isNaN(fitSlope(few.closer[5],few.pairs).slope));assert.ok(fitSlope(few.closer[5],few.pairs).count<4);
});

test('the Hénon orbit stays bounded, obeys the map, and keeps the known fixed point',()=>{
 const a=1.4,b=.3,x=henonSeries(100000);
 for(const v of x)assert.ok(Math.abs(v)<1.3);
 // the x-coordinate alone obeys x(t+1) = 1 − a x(t)² + b x(t−1): the map is a rule with two delays
 for(let t=1;t<2000;t++)near(x[t+1],1-a*x[t]**2+b*x[t-1],1e-12);
 // the fixed point (0.63135448, 0.18940634), from x = 1 − a x² + b x
 const fx=(-(1-b)+Math.sqrt((1-b)**2+4*a))/(2*a);near(fx,.63135448,1e-8);near(b*fx,.18940634,1e-8);
 const stay=henonSeries(3,{skip:0,start:[fx,b*fx]});for(const v of stay)near(v,fx,1e-9);
 // the orbit is not periodic with a short period and it visits both signs of x
 assert.ok(Math.min(...x.subarray(0,5000))<-1.2&&Math.max(...x.subarray(0,5000))>1.2);
});

test('the Hénon record gives a slope near 1.2 that stops growing at m = 2',()=>{
 const s=slopes(henonSeries(4005),{tau:1,window:10});
 assert.ok(s[0]<1.0&&s[0]>.85,`m = 1: ${s[0]}`);assert.ok(s[1]>1.15&&s[1]<1.3,`m = 2: ${s[1]}`);
 for(let m=2;m<=M_MAX;m++){assert.ok(s[m-1]>1.1&&s[m-1]<1.3,`m = ${m}: ${s[m-1]}`);near(s[m-1],1.22,.08);}
 // another stretch of the orbit gives nearly the same slopes
 const again=slopes(record('henon',4000,3).series,{tau:1,window:10});for(let m=2;m<=M_MAX;m++)near(again[m-1],s[m-1],.06);
});

test('the Lorenz integrator keeps the fixed points, follows the exact solution on the z-axis and has order four',()=>{
 const {sigma,rho,beta}=LORENZ,fixed=lorenzFixedPoints();
 near(fixed[0][0],Math.sqrt(72),1e-12);assert.deepEqual(fixed[1],[-fixed[0][0],-fixed[0][1],27]);
 for(const p of fixed){let q=p;for(let k=0;k<200;k++)q=lorenzStep(q,.01);for(let c=0;c<3;c++)near(q[c],p[c],1e-9);}
 // on the z-axis x and y stay 0 and z(t) = z(0) e^(−βt)
 let q=[0,0,30];for(let k=0;k<100;k++)q=lorenzStep(q,.01);assert.equal(q[0],0);assert.equal(q[1],0);near(q[2],30*Math.exp(-beta),1e-7);
 // one step of length h against the same time in 64 smaller steps: halving h divides the error by about 2^5 for one step
 const start=[-8,-7,27],fine=h=>{let p=start;for(let k=0;k<64;k++)p=lorenzStep(p,h/64);return p;},error=h=>{const p=lorenzStep(start,h),f=fine(h);return Math.hypot(p[0]-f[0],p[1]-f[1],p[2]-f[2]);};
 const ratio=error(.02)/error(.01);assert.ok(ratio>20&&ratio<45,`error ratio ${ratio}`);
 // the symmetry (x, y, z) → (−x, −y, z)
 const p=lorenzStep([3,-2,20],.01),mirror=lorenzStep([-3,2,20],.01);near(p[0],-mirror[0],1e-12);near(p[1],-mirror[1],1e-12);near(p[2],mirror[2],1e-12);
 assert.equal(sigma,10);assert.equal(rho,28);
});

test('a long Lorenz orbit stays bounded and its averages obey the two exact identities ⟨xy⟩ = ⟨x²⟩ = β⟨z⟩',()=>{
 // For a bounded orbit the average of d(x²)/dt and of dz/dt is 0. That gives σ(⟨xy⟩ − ⟨x²⟩) = 0 and ⟨xy⟩ = β⟨z⟩.
 let p=[1,1,1],xx=0,xy=0,z=0,n=0;for(let k=0;k<4000;k++)p=lorenzStep(p,.01);
 for(let k=0;k<400000;k++){p=lorenzStep(p,.01);assert.ok(Math.abs(p[0])<25&&Math.abs(p[1])<32&&p[2]>0&&p[2]<55);xx+=p[0]**2;xy+=p[0]*p[1];z+=p[2];n++;}
 near(xy/xx,1,.01);near(LORENZ.beta*z/xx,1,.01);
 // the record of the figure: one value for each 0.05 units of time, and it visits both lobes
 const x=lorenzSeries(4000);assert.equal(x.length,4000);assert.ok(Math.min(...x)<-15&&Math.max(...x)>15);
 let q=[1,1,1];for(let k=0;k<4000;k++)q=lorenzStep(q,.01);for(let k=0;k<5;k++)q=lorenzStep(q,.01);near(x[0],q[0],1e-9);
});

test('the Lorenz record gives slopes near 2 from m = 3 on, with or without the Theiler correction',()=>{
 const {series,tau,window}=record('lorenz',4000);assert.equal(tau,3);assert.equal(window,40);
 const on=slopes(series,{tau,window}),off=slopes(series,{tau,window:0});
 near(on[0],1,.03);assert.ok(on[1]>1.6&&on[1]<1.9,`m = 2 cannot show a dimension above 2: ${on[1]}`);
 for(let m=3;m<=M_MAX;m++){assert.ok(on[m-1]>1.85&&on[m-1]<2.2,`m = ${m}: ${on[m-1]}`);near(off[m-1],on[m-1],.04);}
 assert.ok(on[5]-on[2]<.2,'the slopes level off');
});

test('a random walk has independent steps of variance 1, so its mean square change over k steps is k',()=>{
 const x=randomWalk(60000,9);let sum=0,sq=0;for(let t=1;t<x.length;t++){const d=x[t]-x[t-1];sum+=d;sq+=d*d;}
 near(sum/(x.length-1),0,.02);near(sq/(x.length-1),1,.03);
 for(const k of [4,16,64]){let s=0,n=0;for(let t=k;t<x.length;t++){s+=(x[t]-x[t-k])**2;n++;}near(s/n/k,1,.12);}
 assert.deepEqual(randomWalk(50,4),randomWalk(50,4));assert.notDeepEqual(randomWalk(50,4),randomWalk(50,5));
});

test('the random walk misleads: its slopes level off, and the Theiler correction removes the levelling',()=>{
 const {series,tau,window}=record('walk',4000);assert.equal(tau,100);assert.equal(window,100);assert.equal(series.length,4500);
 const off=slopes(series,{tau,window:0}),on=slopes(series,{tau,window});
 // without the correction: slopes between 2 and 3 from m = 3 on, far below those of white noise
 for(let m=3;m<=M_MAX;m++)assert.ok(off[m-1]>1.9&&off[m-1]<2.9,`m = ${m}: ${off[m-1]}`);assert.ok(off[5]-off[2]<.5);
 // with the correction: the slope grows by about 1 for each dimension, as for noise
 for(let m=1;m<=4;m++)near(on[m-1],m,.12*m+.05);assert.ok(on[4]>4.5,`m = 5: ${on[4]}`);assert.ok(on[3]-off[3]>1.2);
 // another walk behaves in the same way
 const second=record('walk',4000,2),off2=slopes(second.series,{tau,window:0}),on2=slopes(second.series,{tau,window});
 assert.ok(off2[5]<2.9&&off2[5]-off2[2]<.5);assert.ok(on2[3]>3.3);
});

test('the records of the figure have the stated lengths, delays and corrections, and repeat',()=>{
 for(const kind of Object.keys(RECORDS))for(const n of [1000,4000,8000]){
  const r=record(kind,n);assert.equal(r.series.length,n+(M_MAX-1)*r.tau);assert.ok(r.window>=10);
  assert.equal(pairCounter(r.series,{tau:r.tau}).n,n);
 }
 assert.equal(record('walk',8000).tau,200);assert.equal(record('walk',1000).tau,25);
 assert.deepEqual(record('noise',500).series,record('noise',500).series);assert.notDeepEqual(record('noise',500,1).series,record('noise',500).series);
 assert.notDeepEqual(record('henon',500,1).series,record('henon',500).series);assert.notDeepEqual(record('lorenz',300,1).series,record('lorenz',300).series);
 const y=normalise(Float64Array.of(3,-1,7,5));assert.deepEqual([...y],[.5,0,1,.75]);assert.deepEqual([...normalise(Float64Array.of(2,2))],[0,0]);
 // white noise is uniform between 0 and 1: mean 1/2 and variance 1/12
 const w=whiteNoise(40000,1);let mean=0,sq=0;for(const v of w){assert.ok(v>=0&&v<1);mean+=v;sq+=v*v;}mean/=w.length;near(mean,.5,.01);near(sq/w.length-mean**2,1/12,.003);
 assert.equal(typeof seededRandom(1)(),'number');
});

test('the fit uses only radii in its range that have enough pairs',()=>{
 // an exact power law C(r) = r^1.5 gives the slope 1.5 and the intercept 0
 const pairs=1e9,closer=Float64Array.from(RADII,r=>Math.round(pairs*r**1.5)),fit=fitSlope(closer,pairs);
 near(fit.slope,1.5,1e-4);near(fit.intercept,0,1e-3);assert.equal(fit.count,13);assert.equal(fit.points.filter(p=>p.used).length,13);
 for(const p of fit.points.filter(q=>q.used))assert.ok(10**p.x>=FIT.from*.999&&10**p.x<=FIT.to*1.001);
 // with few pairs the small radii drop out, and below four points there is no slope
 const sparse=fitSlope(Float64Array.from(RADII,r=>Math.round(2000*r**1.5)),2000);assert.ok(sparse.count<13&&sparse.count>=4);
 const none=fitSlope(Float64Array.from(RADII,r=>Math.round(200*r**3)),200);assert.ok(none.count<4);assert.ok(Number.isNaN(none.slope));
 // radii with no pair at all have no logarithm and are not plotted
 assert.ok(none.points.every(p=>Number.isFinite(p.y)));
});

test('the bound of Eckmann and Ruelle: 6 for 1,000 points and 10 for 100,000 points when the fit ends at a tenth of the diameter',()=>{
 near(eckmannRuelleBound(1000,.1),6,1e-9);near(eckmannRuelleBound(100000,.1),10,1e-9);
 // for the fit range of the figure, which ends at 8.8% of the spread
 near(eckmannRuelleBound(4000,FIT.to),6.84,.01);near(eckmannRuelleBound(1000,FIT.to),5.69,.01);assert.ok(eckmannRuelleBound(8000,FIT.to)>eckmannRuelleBound(4000,FIT.to));
});
