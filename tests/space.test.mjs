import test from 'node:test';
import assert from 'node:assert/strict';
import {apply3, compose3, det3, singularValues3, ratio3, isSimilarity3, contractionRatio3, isContractive3, similarityDimension3, volumeFactor, weights3, chaosGame3, bounds3, planeAcross, tetraShadow, inMenger, mengerVolume, mengerArea, boxDistance, mengerDE, tetraDE, bulbPower, inBulb, bulbDE, BULB_SCALE, cameraBasis, shadow} from '../memory-lab/space/engine.mjs';
import {presets, cornerDust3, tetraVertices} from '../memory-lab/space/presets.mjs';
const near=(x,y,tol=1e-9)=>assert.ok(Math.abs(x-y)<tol,`${x} ≠ ${y}`);
const maps=id=>presets.find(p=>p.id===id).maps;
const random=(()=>{let s=20261112;return()=>(s=s*16807%2147483647)/2147483647;})();
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
test('composition applies the right-hand map first',()=>{
 const [a,b]=maps('tree').slice(1),p=[.3,.7,.2],direct=apply3(a,apply3(b,p)),composed=apply3(compose3(a,b),p);
 direct.forEach((v,k)=>near(v,composed[k],1e-12));
});
test('the contraction ratio is the largest singular value',()=>{
 near(ratio3(maps('tetra')[0]),.5);near(ratio3(maps('menger')[7]),1/3);
 const tree=maps('tree');singularValues3(tree[0]).forEach((v,k)=>near(v,[.36,.03,.03][k]));
 assert.ok(!isSimilarity3(tree[0]),'the trunk map is not a similarity');
 // A branch is a rotation scaled by its ratio: three equal singular values, determinant r³.
 singularValues3(tree[1]).forEach(v=>near(v,.46));near(det3(tree[1]),.46**3);assert.ok(isSimilarity3(tree[4]));
 singularValues3([2,0,0,0,.5,0,0,0,1,0,0,0]).forEach((v,k)=>near(v,[2,1,.5][k]));
 near(contractionRatio3(tree),.66);assert.ok(isContractive3(tree));assert.ok(!isContractive3([[1.1,0,0,0,.5,0,0,0,.5,0,0,0]]));
});
test('Moran equation gives the classical dimensions in space',()=>{
 const expected={tetra:2,menger:Math.log(20)/Math.log(3),dust:Math.log(8)/Math.log(3),cross:Math.log(7)/Math.log(3),pyramid:Math.log(5)/Math.log(2),octa:Math.log(6)/Math.log(2),cube:3};
 for(const [id,s] of Object.entries(expected))near(similarityDimension3(maps(id)),s);
 assert.equal(similarityDimension3(maps('tree')),null,'affine but not similar: no similarity dimension');
 assert.equal(similarityDimension3(maps('bulb')),null);
 near(similarityDimension3(cornerDust3(Math.SQRT1_2/2)),2,1e-9);near(similarityDimension3(cornerDust3(1/8)),1);
});
test('the copies keep less than all the volume exactly when the dimension is below 3',()=>{
 near(volumeFactor(maps('menger')),20/27);near(volumeFactor(maps('tetra')),.5);near(volumeFactor(maps('cube')),1);
 for(const p of presets){const s=similarityDimension3(p.maps);if(s!==null)assert.equal(volumeFactor(p.maps)<1-1e-12,s<3-1e-9,p.id);}
});
test('every preset in the unit cube stays in it, and maps counts are as stated',()=>{
 const counts={tetra:4,menger:20,dust:8,cross:7,pyramid:5,octa:6,cube:8,tree:5,bulb:0,quat:0};
 for(const p of presets){assert.equal(p.maps.length,counts[p.id],p.id);if(!p.maps.length||p.fit)continue;
  const {points}=chaosGame3(p.maps,3000);for(const v of points)assert.ok(v>=-1e-6&&v<=1+1e-6,`${p.id} leaves the cube: ${v}`);}
 assert.deepEqual(bounds3(maps('menger')),{centre:[.5,.5,.5],radius:Math.sqrt(3)/2});
 const tree=bounds3(maps('tree'),true);assert.ok(tree.radius>.2&&tree.radius<1.2);
});
test('chaos-game weights follow volume and never vanish',()=>{
 const w=weights3(maps('tree'));near(w.reduce((a,b)=>a+b,0),1);assert.ok(w.every(p=>p>.02));
 weights3(maps('menger')).forEach(p=>near(p,1/20));
});
test('the chaos game lands on the Menger sponge: no position has two base-3 digits equal to 1',()=>{
 const {points,code}=chaosGame3(maps('menger'),20000,{start:[7,-3,2],burn:60,Store:Float64Array});
 for(let k=0;k<20000;k++)assert.ok(inMenger([points[3*k],points[3*k+1],points[3*k+2]]),`point ${k} is outside the sponge`);
 // The code of a point is the address of its piece: the last map decides the first-level cube.
 const menger=maps('menger');
 for(let k=0;k<2000;k++){const m=menger[code[k]%32],p=[points[3*k],points[3*k+1],points[3*k+2]];for(let i=0;i<3;i++)assert.ok(p[i]>=m[9+i]-1e-6&&p[i]<=m[9+i]+1/3+1e-6);}
 assert.ok(!inMenger([.5,.5,.5]),'the centre is removed');assert.ok(!inMenger([.5,.5,.1]),'a face centre is removed');
 assert.ok(inMenger([.5,.1,.1]),'an edge cube is kept');assert.ok(inMenger([1,.5,0]),'edge midpoints belong to the sponge');assert.ok(!inMenger([1.2,.1,.1]));
});
test('stage n of the sponge has 20ⁿ cubes, volume (20/27)ⁿ and area 2(20/9)ⁿ + 4(8/9)ⁿ',()=>{
 for(let n=0;n<=3;n++){
  const side=3**n,solid=(i,j,k)=>{if(Math.min(i,j,k)<0||Math.max(i,j,k)>=side)return false;for(let l=0;l<n;l++){if((i%3===1)+(j%3===1)+(k%3===1)>=2)return false;i=Math.floor(i/3);j=Math.floor(j/3);k=Math.floor(k/3);}return true;};
  let cubes=0,faces=0;
  for(let i=0;i<side;i++)for(let j=0;j<side;j++)for(let k=0;k<side;k++){if(!solid(i,j,k))continue;cubes++;for(const [a,b,c] of [[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]])if(!solid(i+a,j+b,k+c))faces++;}
  assert.equal(cubes,20**n);near(cubes/side**3,mengerVolume(n));near(faces/side**2,mengerArea(n),1e-9);
 }
 assert.ok(mengerVolume(40)<1e-5&&mengerArea(40)>1e13);
});
test('seen along a cube axis the tetrahedron casts the whole square, and a direction chosen without care casts a thin shadow',()=>{
 // The projection commutes with the maps: π(Tᵢ(x)) = ½(π(x) + π(vᵢ)), and the π(vᵢ) are the corners of the square.
 const top=cameraBasis(-90,90);
 assert.deepEqual(tetraVertices.map(v=>shadow(v,top).map(c=>Math.round(c*2)/2)).sort().join(' '),'-0.5,-0.5 -0.5,0.5 0.5,-0.5 0.5,0.5');
 const {points}=chaosGame3(maps('tetra'),1200000);
 const area=(basis,grid)=>{const seen=new Uint8Array(grid*grid);let hit=0;for(let k=0;k<points.length;k+=3){const [u,v]=shadow([points[k],points[k+1],points[k+2]],basis),i=Math.floor((u+1)/2*grid),j=Math.floor((v+1)/2*grid);if(!seen[j*grid+i]){seen[j*grid+i]=1;hit++;}}return hit*4/grid/grid;};
 for(const grid of [64,128,256])near(area(top,grid),1,.02);
 for(const axis of [cameraBasis(0,0),cameraBasis(90,0)])near(area(axis,128),1,.02);
 // A direction chosen without care: the covered area keeps shrinking as the grid is refined.
 const generic=cameraBasis(-71,57),coarse=area(generic,64),fine=area(generic,256);
 assert.ok(coarse<.9&&fine<.8*coarse,`generic shadow ${coarse} → ${fine}`);
});
test('the special shadows of the tetrahedron: a gasket along each edge, positive area along infinitely many directions',()=>{
 const cross=(p,q)=>[p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0]];
 // The plane across a direction: two whole-number vectors at a right angle to it whose cross product is the direction.
 for(const w of [[0,0,1],[1,1,1],[2,1,0],[3,1,1],[1,2,3],[4,1,2]]){const [p,q]=planeAcross(w);assert.equal(dot(p,w),0);assert.equal(dot(q,w),0);assert.deepEqual(cross(p,q),w);}
 assert.deepEqual(cross(...planeAcross([2,2,2])),[1,1,1]);assert.equal(planeAcross([0,0,0]),null);
 // Along each of the six edges two corners share a shadow.
 for(const w of [[1,1,0],[1,0,1],[0,1,1],[1,-1,0],[1,0,-1],[0,1,-1]])assert.equal(tetraShadow(w),'gasket',`edge ${w}`);
 // The three cube axes, the four lines from a corner to the opposite face, and more.
 const solid=[[0,0,1],[0,1,0],[1,0,0],[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1],[2,1,0],[1,2,0],[3,2,0],[3,1,1],[4,1,2]];
 for(const w of solid)assert.equal(tetraShadow(w),'solid',`direction ${w}`);
 assert.equal(tetraShadow([1,2,3]),null);assert.equal(tetraShadow([3,1,0]),null);
 // The family v₄ − a·v₂ − b·v₃ + (a + b − 1)·v₁ with a and b odd: infinitely many different directions, all solid.
 const family=new Set();
 for(let a=-9;a<=9;a+=2)for(let b=-9;b<=9;b+=2){const w=[-a-b,1-a,1-b];assert.equal(tetraShadow(w),'solid',`a = ${a}, b = ${b}`);const g=w.reduce((m,v)=>{v=Math.abs(v);while(v)[m,v]=[v,m%v];return m;},0),first=w.find(v=>v!==0);family.add(w.map(v=>v/g*Math.sign(first)).join());}
 assert.ok(family.size>=90,`${family.size} different directions`);
 // What 'solid' certifies, checked directly: the 4ⁿ sums of n digits are all different modulo 2ⁿ, so they reach
 // every point of the grid of mesh 2⁻ⁿ exactly once up to whole-number shifts. Shifted copies then cover the plane.
 const sums=(w,n)=>{const [p,q]=planeAcross(w),d=tetraVertices.map(v=>[dot(p,v),dot(q,v)]);let all=[[0,0]];for(let k=0;k<n;k++)all=all.flatMap(s=>d.map(x=>[2*s[0]+x[0],2*s[1]+x[1]]));const m=2**n;return {different:new Set(all.map(String)).size,residues:new Set(all.map(s=>`${((s[0]%m)+m)%m},${((s[1]%m)+m)%m}`)).size};};
 for(const w of [[0,0,1],[1,1,1],[2,1,0],[3,1,1]])assert.deepEqual(sums(w,6),{different:4096,residues:4096},`direction ${w}`);
 // Along an edge the 4⁶ words give only 3⁶ different points. Along (3, 1, 0) words coincide too, so that shadow has dimension below 2.
 assert.equal(sums([1,1,0],6).different,729);assert.ok(sums([3,1,0],6).different<4096);
 // The shadow along an edge is a gasket: in suitable coordinates it meets exactly 3ᵏ cells of the grid of mesh 2⁻ᵏ.
 const {points}=chaosGame3(maps('tetra'),600000,{Store:Float64Array}),cells=grid=>{const seen=new Set();for(let k=0;k<points.length;k+=3){const X=points[k]-points[k+1],Z=points[k+2],u=(X+Z)/2,v=(Z-X)/2;seen.add(Math.min(grid-1,Math.floor(u*grid))+grid*Math.min(grid-1,Math.floor(v*grid)));}return seen.size;};
 assert.equal(cells(16),3**4);assert.equal(cells(64),3**6);
});
test('along a face axis the sponge casts the Sierpiński carpet and the dust casts the plane Cantor dust',()=>{
 const face=cameraBasis(-90,0),cells=(id,grid)=>{const {points}=chaosGame3(maps(id),400000,{Store:Float64Array}),seen=new Set();for(let k=0;k<points.length;k+=3){const [u,v]=shadow([points[k],points[k+1],points[k+2]],face);seen.add(Math.min(grid-1,Math.floor((u+.5)*grid))+grid*Math.min(grid-1,Math.floor((v+.5)*grid)));}return seen.size;};
 assert.equal(cells('menger',27),8**3);assert.equal(cells('menger',81),8**4);
 assert.equal(cells('dust',27),4**3);assert.equal(cells('dust',81),4**4);
});
test('the central hole of the diagonal section is a six-pointed star',()=>{
 const e1=[1,-1,0].map(v=>v/Math.SQRT2),e2=[1,1,-2].map(v=>v/Math.sqrt(6));
 const reach=deg=>{const a=deg*Math.PI/180;let t=0;while(t<1&&mengerDE([0,1,2].map(k=>.5+(e1[k]*Math.cos(a)+e2[k]*Math.sin(a))*t),2)>1e-9)t+=.0002;return t;};
 const notch=reach(0),tip=reach(30);
 near(notch,Math.SQRT2/6,.001);near(tip,Math.sqrt(6)/6,.001);near(tip/notch,Math.sqrt(3),.01);
 for(let deg=0;deg<360;deg+=60){near(reach(deg),notch,.001);near(reach(deg+30),tip,.001);}
});
test('the sponge estimate is zero on the sponge and never exceeds the true distance',()=>{
 const {points}=chaosGame3(maps('menger'),3000);
 for(let k=0;k<3000;k++)assert.ok(mengerDE([points[3*k],points[3*k+1],points[3*k+2]],6)<=1e-7);
 near(mengerDE([1.5,.5,.5],0),.5);near(mengerDE([1.5,.2,.1],5),.5,1e-9);near(boxDistance([2,2,2]),Math.sqrt(3));
 // The true distance to stage 3: the nearest of its 8000 cubes.
 const level=3,side=3**level,cubes=[];
 for(let i=0;i<side;i++)for(let j=0;j<side;j++)for(let k=0;k<side;k++){let a=i,b=j,c=k,ok=true;for(let l=0;l<level;l++){if((a%3===1)+(b%3===1)+(c%3===1)>=2)ok=false;a=Math.floor(a/3);b=Math.floor(b/3);c=Math.floor(c/3);}if(ok)cubes.push([i/side,j/side,k/side]);}
 assert.equal(cubes.length,8000);
 let tight=0;
 for(let t=0;t<400;t++){
  const p=[0,1,2].map(()=>random()*1.6-.3);let truth=Infinity;
  for(const c of cubes){const d=Math.hypot(...p.map((v,k)=>Math.max(c[k]-v,0,v-c[k]-1/side)));if(d<truth)truth=d;}
  const estimate=mengerDE(p,level);assert.ok(estimate<=truth+1e-9,`estimate ${estimate} exceeds distance ${truth} at ${p}`);
  if(truth>0&&estimate>.5*truth)tight++;
 }
 assert.ok(tight>100,'the bound should also be useful, not merely safe');
});
test('the tetrahedron estimate is zero on the tetrahedron and never exceeds the true distance',()=>{
 const {points}=chaosGame3(maps('tetra'),40000),n=points.length/3;
 // On the set the estimate is never positive: a point of the set lies in the solid tetrahedron of every stage.
 for(let k=0;k<3000;k++){const d=tetraDE([points[3*k],points[3*k+1],points[3*k+2]],10);assert.ok(d<=1e-7&&d>-1e-3,`estimate ${d} on the set`);}
 for(const v of tetraVertices)near(tetraDE(v,8),0,1e-9);
 assert.ok(tetraDE([.5,.5,.5],8)>.05,'the centre lies in the removed octahedron');
 // Distance to a dense sample of the set is an upper bound for the true distance.
 for(let t=0;t<300;t++){
  const p=[0,1,2].map(()=>random()*1.6-.3);let sampled=Infinity;
  for(let k=0;k<n;k++){const d=Math.hypot(points[3*k]-p[0],points[3*k+1]-p[1],points[3*k+2]-p[2]);if(d<sampled)sampled=d;}
  assert.ok(tetraDE(p,9)<=sampled+1e-9,`estimate ${tetraDE(p,9)} exceeds ${sampled} at ${p}`);
 }
});
test('the power rule raises the radius to the n-th power and multiplies both angles',()=>{
 for(const n of [2,5,8]){const v=[.3,-.4,.5],w=bulbPower(v,n);near(Math.hypot(...w),Math.hypot(...v)**n,1e-12);
  const theta=Math.acos(v[2]/Math.hypot(...v)),phi=Math.atan2(v[1],v[0]);near(w[2]/Math.hypot(...w),Math.cos(n*theta),1e-12);
  near(w[0]*Math.sin(n*phi)-w[1]*Math.cos(n*phi),0,1e-12);assert.ok((w[0]*Math.cos(n*phi)+w[1]*Math.sin(n*phi))*Math.sin(n*theta)>=0);}
 // In the half-plane y = 0, x ≥ 0 squaring is complex squaring of z + ix.
 const s=bulbPower([.6,0,.8],2);near(s[2],.8*.8-.6*.6);near(s[0],2*.6*.8);near(s[1],0);
 assert.ok(inBulb([0,0,0]));assert.ok(inBulb([.3,.2,.1]));assert.ok(!inBulb([1.5,0,0]));assert.ok(!inBulb([0,0,1.3]));
});
test('the Mandelbulb estimate vanishes inside and stays below the distance to sampled points of the set',()=>{
 assert.equal(bulbDE([.5,.5,.5],8),0);assert.ok(bulbDE([.5+1.6/BULB_SCALE,.5,.5],8)>0);
 const inside=[],grid=40;
 for(let i=0;i<grid;i++)for(let j=0;j<grid;j++)for(let k=0;k<grid;k++){const c=[i,j,k].map(v=>(v+.5)/grid*2.4-1.2);if(inBulb(c,8,20))inside.push(c);}
 assert.ok(inside.length>5000);
 const slack=2.4/grid*Math.sqrt(3)/2;let checked=0;
 for(let t=0;t<1500;t++){
  const c=[0,1,2].map(()=>random()*3-1.5);if(Math.hypot(...c)>1.9||inBulb(c,8,20))continue;
  let sampled=Infinity;for(const q of inside){const d=Math.hypot(q[0]-c[0],q[1]-c[1],q[2]-c[2]);if(d<sampled)sampled=d;}
  const estimate=bulbDE(c.map(v=>v/BULB_SCALE+.5),8,10)*BULB_SCALE;checked++;
  assert.ok(estimate<=sampled+slack,`estimate ${estimate} exceeds sampled distance ${sampled}`);
 }
 assert.ok(checked>500);
});
test('the camera frame is orthonormal for every view, including straight down an axis',()=>{
 for(const [yaw,pitch] of [[-62,22],[-90,90],[-90,0],[45,35.2644],[10,-90]]){const b=cameraBasis(yaw,pitch);
  for(const v of [b.dir,b.right,b.up])near(Math.hypot(...v),1);near(dot(b.dir,b.right),0);near(dot(b.dir,b.up),0);near(dot(b.right,b.up),0);
  const cross=[b.dir[1]*b.right[2]-b.dir[2]*b.right[1],b.dir[2]*b.right[0]-b.dir[0]*b.right[2],b.dir[0]*b.right[1]-b.dir[1]*b.right[0]];cross.forEach((v,k)=>near(v,b.up[k]));}
 cameraBasis(45,Math.asin(1/Math.sqrt(3))*180/Math.PI).dir.forEach(v=>near(v,1/Math.sqrt(3)));
});
