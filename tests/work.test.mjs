import test from 'node:test';
import assert from 'node:assert/strict';
import {slope, boxCounts, boxDimension, rasterPolyline, kochCurve, coastline, sampleAttractor, createDLA, SITE_THRESHOLD, percolationField, clusters, lorenz, lorenzStep, lorenzPath, hilbertPoint, hilbertIndex, mortonIndex, rowIndex, runs, pagesTouched, averageOver, diamondSquare, encodePIFS, decodeStep, psnr, bitsPerBlock, testImage, S_MAX, returnAngle, fft, spectralField, spectralSurface, measuredHurst, prepareDomains, encodeRange, encodeQuadtree, quadtreeStart, quadtreeAdvance, quadtreeCode, decodeQuadtreeStep, quadtreeBits} from '../memory-lab/work/engine.mjs';
import {seededRandom} from '../memory-lab/engine.mjs';
import {presets} from '../memory-lab/ifs/presets.mjs';
const near=(x,y,tol)=>assert.ok(Math.abs(x-y)<tol,`${x} is not within ${tol} of ${y}`);
const maps=id=>presets.find(p=>p.id===id).maps;
test('box counting returns the dimension of a line and of a filled square',()=>{
 const side=256,line=new Uint8Array(side*side),full=new Uint8Array(side*side).fill(1);for(let x=0;x<side;x++)line[100*side+x]=1;
 near(boxDimension(boxCounts(line,side)),1,1e-9);near(boxDimension(boxCounts(full,side)),2,1e-9);
 assert.deepEqual(boxCounts(new Uint8Array(16).fill(1),4),[{size:1,count:16},{size:2,count:4},{size:4,count:1}]);near(slope([0,1,2],[1,3,5]),2,1e-12);
});
test('box counting recovers the classical dimensions to a few percent',()=>{
 near(boxDimension(boxCounts(rasterPolyline(kochCurve(6),512),512)),Math.log(4)/Math.log(3),.06);
 near(boxDimension(boxCounts(sampleAttractor(maps('gasket')),512)),Math.log(3)/Math.log(2),.05);
 near(boxDimension(boxCounts(sampleAttractor(maps('carpet')),512)),Math.log(8)/Math.log(3),.06);
});
test('a rougher coast has a higher measured dimension, near 2 − H',()=>{
 const measure=H=>{let total=0;for(let seed=1;seed<=6;seed++)total+=boxDimension(boxCounts(rasterPolyline(coastline(11,H,seed),512),512),{from:2,to:32});return total/6;};
 const smooth=measure(.9),rough=measure(.5);assert.ok(rough>smooth+.15,`${rough} vs ${smooth}`);near(smooth,1.1,.12);near(rough,1.5,.2);
});
test('the Koch curve is four times as long at each third of the ruler',()=>{
 const length=p=>p.slice(1).reduce((sum,q,i)=>sum+Math.hypot(q[0]-p[i][0],q[1]-p[i][1]),0);
 for(let k=0;k<=5;k++)near(length(kochCurve(k)),(4/3)**k,1e-9);
});
test('a DLA cluster is connected and its mass grows like a power of the radius between 1.5 and 1.9',()=>{
 const dla=createDLA(201,3);while(dla.count<2500&&dla.add());
 const {grid,side}=dla;let seen=0;
 for(let y=1;y<side-1;y++)for(let x=1;x<side-1;x++){const order=grid[y*side+x];if(order<=1)continue;seen++;
  // every particle stuck to one that arrived earlier
  assert.ok([grid[y*side+x+1],grid[y*side+x-1],grid[(y+1)*side+x],grid[(y-1)*side+x]].some(n=>n&&n<order));}
 assert.equal(seen,dla.count-1);const D=dla.dimension();assert.ok(D>1.5&&D<1.9,`D = ${D}`);
 const counts=dla.massRadius();assert.ok(counts.every((m,i)=>i===0||m.n>=counts[i-1].n));
});
test('following one walker records its path and leaves the cluster unchanged', () => {
  const plain = createDLA(201, 3), traced = createDLA(201, 3), path = [];
  for (let k = 0; k < 600; k++) {
    const launch = traced.radius + 3, before = traced.count; plain.add(); assert.ok(traced.add(path));
    // the path starts on the launch circle and ends on the site of the new particle, which touches the cluster
    const c = traced.centre, [sx, sy] = path[0], [ex, ey] = path.at(-1);
    assert.ok(Math.abs(Math.hypot(sx - c, sy - c) - launch) < 1e-9); assert.equal(traced.grid[ey * traced.side + ex], before + 1);
    assert.ok([[1, 0], [-1, 0], [0, 1], [0, -1]].some(([dx, dy]) => { const v = traced.grid[(ey + dy) * traced.side + ex + dx]; return v && v <= before; }));
    // A move is a jump made outside the launch circle, or one step of the grid. A grid step that follows
    // a jump starts from the nearest grid point, so it can be up to 1 + √½ long.
    for (let i = 1; i < path.length - 1; i++) {
      const [ax, ay] = path[i - 1], [bx, by] = path[i], step = Math.hypot(bx - ax, by - ay);
      assert.ok(step < 1 + Math.SQRT1_2 + 1e-9 || Math.hypot(ax - c, ay - c) > launch - .5 - 1e-9, `a jump of ${step} from inside the launch circle`);
    }
  }
  assert.deepEqual(traced.grid, plain.grid); assert.equal(traced.count, plain.count);
});
test('percolation: nothing at p = 0, everything at p = 1, and the largest cluster grows with p',()=>{
 const side=96,field=percolationField(side,4);
 assert.equal(clusters(field,side,0).occupied,0);const all=clusters(field,side,1);assert.equal(all.mass,side*side);assert.ok(all.spanning>=0);
 let last=0;for(const p of [.3,.45,.55,.6,.7,.9]){const c=clusters(field,side,p);assert.ok(c.mass>=last);last=c.mass;
  const sizes=new Map();for(const l of c.label)if(l>=0)sizes.set(l,(sizes.get(l)||0)+1);assert.equal(Math.max(...sizes.values()),c.mass);assert.equal(sizes.size,c.count);}
});
test('spanning switches on near the site threshold 0.5927',()=>{
 const side=128;let below=0,above=0;
 for(let seed=1;seed<=12;seed++){const f=percolationField(side,seed);if(clusters(f,side,SITE_THRESHOLD-.06).spanning>=0)below++;if(clusters(f,side,SITE_THRESHOLD+.06).spanning>=0)above++;}
 assert.ok(below<=2,`${below} of 12 span below`);assert.ok(above>=10,`${above} of 12 span above`);
});
test('the critical cluster is a fractal of dimension near 91/48',()=>{
 let total=0,n=0;for(let seed=1;seed<=10;seed++){const side=256,f=percolationField(side,seed),c=clusters(f,side,SITE_THRESHOLD);if(c.mass<1500)continue;
  const grid=new Uint8Array(side*side);for(let i=0;i<grid.length;i++)grid[i]=c.label[i]===c.largest?1:0;total+=boxDimension(boxCounts(grid,side),{from:2,to:32});n++;}
 assert.ok(n>=4);near(total/n,91/48,.18);
});
test('the Lorenz flow stays on a bounded attractor and nearby orbits separate at rate about 0.9',()=>{
 const path=lorenzPath([1,1,1],6000);
 for(let k=300;k<6000;k++){assert.ok(Math.abs(path[3*k])<25&&Math.abs(path[3*k+1])<32&&path[3*k+2]>0&&path[3*k+2]<55);}
 // average the growth of a 1e-9 separation over many stretches of the attractor
 let a=[path[3*5999],path[3*5999+1],path[3*5999+2]],sum=0;const stretches=60,steps=400,dt=.01;
 for(let s=0;s<stretches;s++){let b=[a[0]+1e-9,a[1],a[2]];for(let k=0;k<steps;k++){a=lorenzStep(a,dt);b=lorenzStep(b,dt);}sum+=Math.log(Math.hypot(a[0]-b[0],a[1]-b[1],a[2]-b[2])/1e-9);}
 near(sum/(stretches*steps*dt),.906,.12);
});
test('the Hilbert order visits every cell once, moving to a neighbour each time',()=>{
 for(const order of [1,2,3,5]){const n=2**order,seen=new Set();let previous=null;
  for(let d=0;d<n*n;d++){const [x,y]=hilbertPoint(order,d);assert.equal(hilbertIndex(order,x,y),d);seen.add(y*n+x);
   if(previous)assert.equal(Math.abs(x-previous[0])+Math.abs(y-previous[1]),1);previous=[x,y];}
  assert.equal(seen.size,n*n);}
 assert.deepEqual([0,1,2,3].map(d=>hilbertPoint(1,d)),[[0,0],[0,1],[1,1],[1,0]]);
 assert.deepEqual([[0,0],[1,0],[0,1],[1,1]].map(([x,y])=>mortonIndex(1,x,y)),[0,1,2,3]);
});
test('points close in Hilbert order are close in the plane: distance² ≤ 6 × index gap',()=>{
 const order=5,n=2**order,points=Array.from({length:n*n},(_,d)=>hilbertPoint(order,d));let worst=0;
 for(let i=0;i<n*n;i++)for(let j=i+1;j<n*n;j++){const ratio=((points[i][0]-points[j][0])**2+(points[i][1]-points[j][1])**2)/(j-i);if(ratio>worst)worst=ratio;}
 assert.ok(worst<=6+1e-9,`worst ratio ${worst}`);assert.ok(worst>5,`the bound should be nearly attained, got ${worst}`);
});
test('Hilbert order in the Manhattan distance: distance ≤ 3 √(index gap) − 2, with equality (Niedermeier, Reinhardt and Sanders 2002)',()=>{
 const order=5,n=2**order,points=Array.from({length:n*n},(_,d)=>hilbertPoint(order,d));let worst=0;
 for(let i=0;i<n*n;i++)for(let j=i+1;j<n*n;j++){const ratio=(Math.abs(points[i][0]-points[j][0])+Math.abs(points[i][1]-points[j][1])+2)**2/(j-i);if(ratio>worst)worst=ratio;}
 near(worst,9,1e-9);
});
test('runs in a large grid: a quarter of the perimeter for Hilbert, about twice as many for Z-order on a square window (Moon et al. 2001)',()=>{
 // The limits for a 2 × 2 window are 2 for the Hilbert order and 2.625 for Z-order. A finite grid gives a little less.
 near(averageOver(runs,hilbertIndex,7,2,2),2,.03);near(averageOver(runs,mortonIndex,7,2,2),2.625,.03);
 for(const side of [8,16]){const hilbert=averageOver(runs,hilbertIndex,7,side,side),morton=averageOver(runs,mortonIndex,7,side,side);
  near(hilbert,side,.02*side);near(morton/hilbert,1.85,.12);}
});
test('range queries: runs along each order, and pages touched',()=>{
 assert.equal(runs(rowIndex,4,3,5,6,4),4);assert.equal(runs(hilbertIndex,4,0,0,16,16),1);assert.equal(runs(mortonIndex,3,0,0,4,4),1);
 // Hilbert: about a quarter of the perimeter, whatever the shape (Moon, Jagadish, Faloutsos, Saltz). Rows: the height.
 for(const [w,h] of [[8,8],[4,16],[16,4]]){const hilbert=averageOver(runs,hilbertIndex,6,w,h),morton=averageOver(runs,mortonIndex,6,w,h),rows=averageOver(runs,rowIndex,6,w,h);
  near(hilbert,(w+h)/2,.12*(w+h)/2);assert.ok(hilbert<morton,`${hilbert} < ${morton}`);near(rows,h,1e-9);}
 // Pages of 64 consecutive cells are compact 8 × 8 squares for Hilbert and Z-order, but whole rows for row order.
 const hp=averageOver(pagesTouched,hilbertIndex,6,8,8,64),zp=averageOver(pagesTouched,mortonIndex,6,8,8,64),rp=averageOver(pagesTouched,rowIndex,6,8,8,64);
 near(hp,zp,1e-9);near(rp,8,1e-9);assert.ok(hp<4&&hp>3,`${hp}`);
 assert.equal(pagesTouched(hilbertIndex,6,0,0,8,8,64),1);
});
test('terrain increments scale with the Hurst exponent',()=>{
 const estimate=H=>{let total=0;for(let seed=1;seed<=5;seed++){const {heights,size}=diamondSquare(7,H,seed),lags=[1,2,4,8,16],v=lags.map(l=>{let s=0,c=0;for(let y=0;y<size;y+=3)for(let x=0;x+l<size;x++){s+=(heights[y*size+x+l]-heights[y*size+x])**2;c++;}return s/c;});
  total+=slope(lags.map(Math.log),v.map(Math.log))/2;}return total/5;};
 const rough=estimate(.3),smooth=estimate(.8);assert.ok(smooth>rough+.25,`${smooth} vs ${rough}`);near(smooth,.8,.2);near(rough,.3,.05);
 // Midpoint displacement is an approximation: for a large H the measured exponent stays below the chosen one.
 const high=estimate(.9);assert.ok(high>.6&&high<.8,`${high}`);
 const {heights}=diamondSquare(5,.6,2);assert.ok(Math.min(...heights)===0&&Math.max(...heights)===1);
});
test('inside one level the terrain offsets follow distance^H: edge offsets are 2^(−H/2) times the centre offset',()=>{
 // On a 3 × 3 grid the centre gets one offset and each edge midpoint gets one. Their squared ratio does not depend on the scale of the heights.
 // The ratio of two independent squared normal numbers has the median 1, so the median of the measured ratios is 2^(−H).
 for(const H of [.2,.6]){const ratios=[];for(let seed=1;seed<=3000;seed++){const {heights:h}=diamondSquare(1,H,seed),centre=(h[4]-(h[0]+h[2]+h[6]+h[8])/4)**2;
   for(const [e,a,b] of [[1,0,2],[3,0,6],[5,2,8],[7,6,8]])ratios.push((h[e]-(h[a]+h[b]+h[4])/3)**2/centre);}
  ratios.sort((a,b)=>a-b);near(ratios[ratios.length>>1],2**-H,.08);}
});
test('Lorenz: the two steady states sit at (±6√2, ±6√2, 27), and steady turning loses stability at ρ = 470/19',()=>{
 const {sigma,rho,beta}=lorenz,c=Math.sqrt(beta*(rho-1));near(c,6*Math.SQRT2,1e-12);
 for(const sign of [1,-1]){const q=lorenzStep([sign*c,sign*c,rho-1],.01);near(q[0],sign*c,1e-9);near(q[1],sign*c,1e-9);near(q[2],27,1e-9);}
 near(sigma*(sigma+beta+3)/(sigma-beta-1),470/19,1e-12);assert.ok(rho>470/19);
});
test('fractal decoding converges to one image from any starting image',()=>{
 const side=64,image=testImage(side),code=encodePIFS(image,side,4);
 assert.equal(code.codes.length,256);assert.ok(code.codes.every(c=>Math.abs(c.s)<=S_MAX+1e-9&&c.symmetry>=0&&c.symmetry<8));
 const run=start=>{let x=start;for(let k=0;k<40;k++)x=decodeStep(code,x);return x;};
 const black=run(new Float32Array(side*side)),noisy=run(Float32Array.from({length:side*side},(_,i)=>(i*7919)%256));
 let gap=0;for(let i=0;i<black.length;i++)gap=Math.max(gap,Math.abs(black[i]-noisy[i]));assert.ok(gap<.05,`the two decodings differ by ${gap}`);
 assert.ok(psnr(black,image)>24,`PSNR ${psnr(black,image)}`);
 // each pass moves the image closer: the error to the limit shrinks
 let x=new Float32Array(side*side),last=Infinity;for(let k=0;k<8;k++){x=decodeStep(code,x);let e=0;for(let i=0;i<x.length;i++)e=Math.max(e,Math.abs(x[i]-black[i]));assert.ok(e<last);last=e;}
 assert.equal(bitsPerBlock(128,4),25);assert.equal(bitsPerBlock(128,8),23);
 const big=decodeStep(code,new Float32Array(4*side*side),2);assert.equal(big.length,4*side*side);
});
test('a far walker returns to the launch circle by the Poisson kernel: the mean of cos φ is 1/x',()=>{
 // for the density (1/2π)(x²−1)/(x²−2x cos φ+1) the mean of cos φ is 1/x, and the density is even in φ
 const random=seededRandom(3),n=200000;
 for(const x of[1.2,2,5,20]){let c=0,s=0;for(let k=0;k<n;k++){const a=returnAngle(x,2*random()-1);assert.ok(Math.abs(a)<=Math.PI);c+=Math.cos(a);s+=Math.sin(a);}near(c/n,1/x,.006);near(s/n,0,.006);}
 near(returnAngle(3,.5),2*Math.atan(.5),1e-12);assert.equal(returnAngle(3,0),0);
});
test('clusters grown with the return rule keep the exponent of diffusion-limited aggregation',()=>{
 let sum=0;for(const seed of[1,2,3,4]){const d=createDLA(201,seed);while(d.count<2500&&d.add());assert.equal(d.count,2500);const D=d.dimension();assert.ok(D>1.5&&D<1.9,`seed ${seed}: ${D}`);sum+=D;}
 near(sum/4,1.71,.1);
 // a followed walker never gets farther than the return distance plus one jump
 const d=createDLA(201,7);while(d.count<300)d.add();const path=[];d.add(path);const r=d.radius,far=Math.max(2*(r+3),r+23);
 for(const[x,y]of path)assert.ok(Math.hypot(x-d.centre,y-d.centre)<2*far+2);
});
test('the fast Fourier transform inverts itself and finds a single wave',()=>{
 const random=seededRandom(4),n=64,re=Float64Array.from({length:n},()=>random()-.5),im=Float64Array.from({length:n},()=>random()-.5),a=re.slice(),b=im.slice();
 fft(a,b);fft(a,b,true);for(let i=0;i<n;i++){near(a[i]/n,re[i],1e-12);near(b[i]/n,im[i],1e-12);}
 const wave=Float64Array.from({length:n},(_,i)=>Math.cos(2*Math.PI*5*i/n)),zero=new Float64Array(n);fft(wave,zero);
 for(let k=0;k<n;k++)near(Math.hypot(wave[k],zero[k]),k===5||k===n-5?n/2:0,1e-9);
});
test('spectral synthesis: the measured exponent is near H, and closer than midpoint displacement at H = 0.9',()=>{
 const mean=(make,H)=>{let s=0;for(let seed=1;seed<=8;seed++)s+=measuredHurst(make(6,H,seed));return s/8;};
 for(const H of[.3,.6,.9])near(mean(spectralSurface,H),H,.1);
 const spectral=mean(spectralSurface,.9),midpoint=mean(diamondSquare,.9);
 assert.ok(Math.abs(spectral-.9)<Math.abs(midpoint-.9)-.08,`spectral ${spectral}, midpoint ${midpoint}`);
 // a rougher model gives a rougher landscape, by either method
 assert.ok(mean(spectralSurface,.3)<mean(spectralSurface,.6)&&mean(spectralSurface,.6)<spectral);
 const land=spectralSurface(6,.7,5);assert.equal(land.size,65);assert.equal(land.heights.length,65*65);
 let lo=Infinity,hi=-Infinity;for(const v of land.heights){lo=Math.min(lo,v);hi=Math.max(hi,v);}near(lo,0,1e-6);near(hi,1,1e-6);
 assert.deepEqual(spectralSurface(6,.7,5).heights,land.heights);
});
test('a spectral field is periodic and its power follows 1/f^(2H+2)',()=>{
 const N=64,H=.6,f=spectralField(N,H,2);let wrap=0,step=0;
 for(let y=0;y<N;y++){wrap+=(f[y*N+N-1]-f[y*N])**2+(f[(N-1)*N+y]-f[y])**2;step+=(f[y*N+1]-f[y*N])**2+(f[N+y]-f[y])**2;}
 assert.ok(wrap/step>.5&&wrap/step<2,`the step across the edge is like any other step: ratio ${wrap/step}`);
 // transform the field back and fit the power against the frequency, averaged over 20 fields
 const fs=[2,3,4,6,8,12,16,24],power=fs.map(()=>0);
 for(let seed=1;seed<=20;seed++){
  // the two-dimensional transform at the frequencies (k, 0): sum over the rows first, then transform once
  const g=spectralField(N,H,seed),col=new Float64Array(N),colIm=new Float64Array(N);for(let x=0;x<N;x++){let s=0;for(let y=0;y<N;y++)s+=g[y*N+x];col[x]=s;}
  fft(col,colIm);fs.forEach((k,i)=>power[i]+=col[k]**2+colIm[k]**2);
 }
 near(slope(fs.map(Math.log),power.map(Math.log)),-(2*H+2),.45);
});
test('the quadtree coder covers the image once and counts one tree bit for each block that could be cut',()=>{
 const side=64,image=testImage(side),code=encodeQuadtree(image,side,{tolerance:12}),seen=new Uint8Array(side*side);
 for(const leaf of code.leaves){assert.ok([16,8,4].includes(leaf.size));assert.ok(Math.abs(leaf.s)<=S_MAX+1e-9);assert.equal(leaf.x%leaf.size,0);assert.equal(leaf.y%leaf.size,0);for(let y=0;y<leaf.size;y++)for(let x=0;x<leaf.size;x++)seen[(leaf.y+y)*side+leaf.x+x]++;}
 assert.ok(seen.every(v=>v===1));
 const count=size=>code.leaves.filter(l=>l.size===size).length;assert.ok(count(16)>0&&count(8)>0&&count(4)>0,'the picture needs all three sizes');
 // nodes of side 16: all 16 of them. Nodes of side 8: the leaves of side 8 and the cut ones, each of which made four blocks of side 4
 assert.equal(code.treeBits,(side/16)**2+count(8)+count(4)/4);
 assert.equal(quadtreeBits(code),code.treeBits+count(16)*bitsPerBlock(side,16)+count(8)*bitsPerBlock(side,8)+count(4)*bitsPerBlock(side,4));
 // a tolerance that nothing meets gives the fixed 4 × 4 partition, a tolerance that everything meets gives 16 × 16
 assert.equal(encodeQuadtree(image,side,{tolerance:0}).leaves.length,(side/4)**2);assert.equal(encodeQuadtree(image,side,{tolerance:1e9}).leaves.length,(side/16)**2);
 // the work can be done in slices with the same result
 const state=quadtreeStart(image,side,{tolerance:12});let calls=0;while(!quadtreeAdvance(state,3))calls++;assert.ok(calls>10);assert.deepEqual(quadtreeCode(state),code);assert.equal(state.covered,side*side);
});
test('quadtree decoding converges to one image from any starting image',()=>{
 const side=64,image=testImage(side),code=encodeQuadtree(image,side,{tolerance:12}),random=seededRandom(8);
 const run=start=>{let x=start;for(let k=0;k<40;k++)x=decodeQuadtreeStep(code,x);return x;};
 const black=run(new Float32Array(side*side)),noise=run(Float32Array.from({length:side*side},()=>255*random())),white=run(new Float32Array(side*side).fill(255));
 for(let i=0;i<black.length;i++){near(black[i],noise[i],.05);near(black[i],white[i],.05);}
 assert.ok(psnr(black,image)>26);
 let x=new Float32Array(side*side),last=Infinity;for(let k=0;k<8;k++){x=decodeQuadtreeStep(code,x);let e=0;for(let i=0;i<x.length;i++)e=Math.max(e,Math.abs(x[i]-black[i]));assert.ok(e<last);last=e;}
 // the same code decodes at twice the size; averaged back over 2 × 2 pixels it is the same picture
 let big=new Float32Array(4*side*side);for(let k=0;k<40;k++)big=decodeQuadtreeStep(code,big,2);assert.equal(big.length,4*side*side);
 const back=new Float32Array(side*side);for(let y=0;y<side;y++)for(let x2=0;x2<side;x2++)back[y*side+x2]=(big[2*y*2*side+2*x2]+big[2*y*2*side+2*x2+1]+big[(2*y+1)*2*side+2*x2]+big[(2*y+1)*2*side+2*x2+1])/4;
 for(let i=0;i<back.length;i++)near(back[i],black[i],.05);
});
test('at no more bytes the quadtree code is closer to the original than the fixed 8 × 8 code',()=>{
 const side=128,image=testImage(side),decode=(step,code)=>{let x=new Float32Array(side*side);for(let k=0;k<16;k++)x=step(code,x);return x;};
 const fixed=encodePIFS(image,side,8),fixedBytes=Math.ceil(fixed.codes.length*bitsPerBlock(side,8)/8),quad=encodeQuadtree(image,side,{tolerance:13}),quadBytes=Math.ceil(quadtreeBits(quad)/8);
 assert.equal(fixedBytes,736);assert.ok(quadBytes<=fixedBytes,`${quadBytes} bytes`);
 const a=psnr(decode(decodeStep,fixed),image),b=psnr(decode(decodeQuadtreeStep,quad),image);assert.ok(b>a+.5,`quadtree ${b} dB, fixed ${a} dB`);
 // the fixed coder is unchanged: a map still has exactly these four numbers
 assert.deepEqual(Object.keys(encodeRange(prepareDomains(image,side,8),image,side,8,0)).sort(),['domain','o','s','symmetry']);
});
