import test from 'node:test';
import assert from 'node:assert/strict';
import {apply, compose, invert, det, ratio, isSimilarity, fixedPoint, contractionRatio, isContractive, similarityDimension, weights, chaosGame, frame, pieces, compositeOf, maxDepth, addressAt, perturbationBound} from '../memory-lab/ifs/engine.mjs';
import {presets, cornerDust} from '../memory-lab/ifs/presets.mjs';
const near=(x,y,tol=1e-9)=>assert.ok(Math.abs(x-y)<tol,`${x} ≠ ${y}`);
const maps=id=>presets.find(p=>p.id===id).maps;
test('composition applies the right-hand map first, and inversion undoes a map',()=>{
 const [t1,,t3]=maps('gasket'),p=[.3,.7];
 assert.deepEqual(apply(compose(t1,t3),p),apply(t1,apply(t3,p)));
 const m=maps('fern')[2],q=apply(invert(m),apply(m,p));near(q[0],p[0]);near(q[1],p[1]);
 assert.equal(invert(maps('fern')[0]),null,'the stem map is singular');
});
test('the contraction ratio is the largest singular value',()=>{
 near(ratio(maps('contraction')[0]),.8);near(ratio(maps('dragon')[0]),Math.SQRT1_2);
 near(ratio(maps('fern')[1]),Math.hypot(.85,.04));near(ratio([.5,0,0,.25,0,0]),.5);
 assert.ok(isSimilarity(maps('koch')[1]));assert.ok(!isSimilarity(maps('fern')[2]));assert.ok(!isSimilarity([.5,0,0,.25,0,0]));
});
test('a contraction has one fixed point and every orbit reaches it at rate rⁿ',()=>{
 const m=maps('contraction')[0],x=fixedPoint(m);near(x[0],.5);near(x[1],.5);
 const start=[.05,.95],d0=Math.hypot(start[0]-x[0],start[1]-x[1]),{points}=chaosGame([m],30,{start});
 for(let n=1;n<=30;n++){const d=Math.hypot(points[2*n-2]-x[0],points[2*n-1]-x[1]);near(d,.8**n*d0,1e-12);}
});
test('Moran equation gives the classical dimensions',()=>{
 near(similarityDimension(maps('gasket')),Math.log(3)/Math.log(2));
 near(similarityDimension(maps('dust')),Math.log(4)/Math.log(3));
 near(similarityDimension(maps('koch')),Math.log(4)/Math.log(3));
 near(similarityDimension(maps('carpet')),Math.log(8)/Math.log(3));
 near(similarityDimension(maps('dragon')),2);near(similarityDimension(maps('square')),2);
 assert.equal(similarityDimension(maps('contraction')),0);
});
test('unequal ratios solve Σ rᵢˢ = 1, here through the golden ratio',()=>{
 const s=similarityDimension([[.5,0,0,.5,0,0],[.25,0,0,.25,.75,0]]);
 near(.5**s+.25**s,1);near(s,Math.log(2/(Math.sqrt(5)-1))/Math.log(2));
});
test('no similarity dimension without similarities or without contraction',()=>{
 assert.equal(similarityDimension(maps('fern')),null);
 assert.equal(similarityDimension([[1.2,0,0,1.2,0,0]]),null);assert.ok(!isContractive([[1.2,0,0,1.2,0,0]]));
 assert.ok(isContractive(maps('fern')));near(contractionRatio(maps('fern')),Math.hypot(.85,.04));
});
test('overlapping copies push the similarity dimension past 2',()=>{
 assert.ok(similarityDimension(cornerDust(.6))>2);near(similarityDimension(cornerDust(.5)),2);assert.ok(similarityDimension(cornerDust(.4))<2);
});
test('the chaos game lands on the gasket whatever the starting point',()=>{
 const {points,last}=chaosGame(maps('gasket'),4000,{start:[40,-25],burn:60});
 for(let k=0;k<4000;k++){const x=points[2*k],y=points[2*k+1];assert.ok(y>=-1e-9&&y<=2*x+1e-9&&y<=2*(1-x)+1e-9,`(${x}, ${y}) is outside the triangle`);}
 // The last map applied decides the first-level piece: the leading digit of the address.
 for(let k=0;k<4000;k++){const y=points[2*k+1];assert.equal(last[k]===2,y>=.5-1e-9);}
});
test('chaos-game weights follow area and never vanish',()=>{
 const w=weights(maps('fern'));near(w.reduce((a,b)=>a+b,0),1);assert.ok(w.every(p=>p>0));assert.ok(w[1]>.7);
 assert.deepEqual(weights(maps('gasket')).map(p=>+p.toFixed(6)),[.333333,.333333,.333333]);
});
test('the frame is the centred bounding square of the attractor',()=>{
 assert.deepEqual(frame(maps('gasket')),{x:0,y:0,size:1});assert.deepEqual(frame(maps('square')),{x:0,y:0,size:1});
 assert.deepEqual(frame(maps('contraction')),{x:0,y:0,size:1});
 const koch=frame(maps('koch'));near(koch.x,0,1e-6);near(koch.size,1,1e-6);assert.ok(koch.y<0);
 assert.deepEqual(frame([[1.2,0,0,1.2,0,0]]),{x:0,y:0,size:1});
});
test('addresses read outermost map first',()=>{
 const g=maps('gasket'),list=pieces(g,3);assert.equal(list.length,27);
 const piece=list.find(p=>p.word==='132'),direct=apply(g[0],apply(g[2],apply(g[1],[0,0])));
 assert.deepEqual(apply(piece.map,[0,0]),direct);assert.deepEqual(apply(compositeOf(g,'132'),[0,0]),direct);
 for(const p of list)near(ratio(p.map),1/8);
 assert.equal(pieces(g,0).length,1);assert.equal(maxDepth(3),9);assert.equal(maxDepth(8),5);assert.equal(maxDepth(1),24);
});
test('a point recovers the address of the piece that contains it',()=>{
 const g=maps('gasket'),box=frame(g);
 for(const {word,map} of pieces(g,4))assert.equal(addressAt(g,box,apply(map,[.5,.5]),4),word);
 assert.equal(addressAt(g,box,[2,2],4),'');
 // Touching pieces share boundary points: either address is correct there.
 assert.ok(['1222','2111'].includes(addressAt(g,box,[.5,0],4)));
 const fern=maps('fern');assert.match(addressAt(fern,frame(fern),apply(compositeOf(fern,'23'),[0,5]),2),/^[1-4]{1,2}$/);
});
test('a small change of the maps moves the attractor by at most δ / (1 − r)',()=>{
 // Barnsley's fern with its second map turned: the same scaling, another angle.
 const fern=maps('fern'),scale=Math.hypot(.85,.04),classic=Math.atan2(-.04,.85)*180/Math.PI;
 const turned=degrees=>{const m=fern.map(x=>[...x]),t=degrees*Math.PI/180;m[1]=[scale*Math.cos(t),-scale*Math.sin(t),scale*Math.sin(t),scale*Math.cos(t),0,1.6];return m;};
 near(perturbationBound(fern,turned(classic)),0,1e-9);
 // Play the chaos game with the same random choices in both systems, from a point of the fern.
 // Matching points are then never further apart than the bound, so neither are the two attractors.
 const start=fixedPoint(fern[1]);let last=Infinity;
 for(const turn of [8,4,2,1,.5]){
  const other=turned(classic+turn),bound=perturbationBound(fern,other),a=chaosGame(fern,6000,{start,seed:5}).points,b=chaosGame(other,6000,{start,seed:5}).points;
  let apart=0;for(let k=0;k<a.length;k+=2)apart=Math.max(apart,Math.hypot(a[k]-b[k],a[k+1]-b[k+1]));
  assert.ok(apart<=bound*1.01,`${apart} exceeds the bound ${bound}`);assert.ok(apart>bound/40,'the bound should not be idle');assert.ok(bound<last);last=bound;
  // Only map 2 differs, by a turn: δ = 2 s sin(Δθ/2) ρ, where ρ is the largest distance of a fern point from the origin.
  const sample=chaosGame(fern,6000,{burn:60,seed:9}).points;let rho=0;for(let k=0;k<sample.length;k+=2)rho=Math.max(rho,Math.hypot(sample[k],sample[k+1]));
  near(bound,2*scale*Math.sin(turn*Math.PI/360)*rho/(1-scale),.03*bound);
 }
 assert.ok(last<.6,'half a degree moves the fern by about half a unit at most');
 assert.equal(perturbationBound(fern,maps('gasket')),null,'the two systems need the same number of maps');
 assert.equal(perturbationBound(fern,fern.map((m,i)=>i?m:[1.2,0,0,1.2,0,0])),null,'both systems must contract');
});
test('the fixed points of composite maps lie on the attractor (Hutchinson 1981, 3.1(3))',()=>{
 // Hutchinson: the attractor is the closure of the fixed points of all finite compositions.
 const gasket=maps('gasket'),box={x:0,y:0,size:1};
 for(const {map,word} of pieces(gasket,4)){const p=fixedPoint(map);assert.equal(addressAt(gasket,box,p,7).length,7,`fixed point of ${word}`);
  // and the fixed point of the composite with address w is the point with address www…
  assert.ok(addressAt(gasket,box,p,8).length===8);near(apply(map,p)[0],p[0],1e-12);near(apply(map,p)[1],p[1],1e-12);}
 // Barnsley's fern, the coefficients of table III.3 of Fractals Everywhere
 assert.deepEqual(maps('fern'),[[0,0,0,.16,0,0],[.85,.04,-.04,.85,0,1.6],[.2,-.26,.23,.22,0,1.6],[-.15,.28,.26,.24,0,.44]]);
});
