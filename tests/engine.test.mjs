import test from 'node:test';
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {automaton, counts, spectralRadius, raster, addressBounds, addressAt, firstViolation, chronologicalMatrix, compileRome, chaosPoints, createWalk, moranDimension, measureClass} from '../memory-lab/engine.mjs';
const presets=JSON.parse(readFileSync(new URL('../memory-lab/presets.json',import.meta.url)));
const near=(x,y,tol=1e-8)=>assert.ok(Math.abs(x-y)<tol,`${x} ≠ ${y}`);
test('address 123 agrees with right-to-left affine composition',()=>{
 const b=addressBounds('123');assert.deepEqual(b,{x:.25,y:.125,size:.125});
 let p=[0,0];for(const digit of '321'){const k=Number(digit)-1;p=[(p[0]+k%2)/2,(p[1]+Math.floor(k/2))/2];}assert.deepEqual(p,[b.x,b.y]);
 assert.equal(addressAt(b.x+b.size/2,b.y+b.size/2,3),'123');
});
test('spatial 41 removes chronological 1 → 4, not 4 → 1',()=>{
 const a=chronologicalMatrix(['41']);assert.equal(a[0][3],false);assert.equal(a[3][0],true);
});
test('41 has exact counts and spectral radius 2 + sqrt(3)',()=>{
 const m=automaton(['41']);assert.deepEqual(counts(m,5),[1,4,15,56,209,780]);near(spectralRadius(m),2+Math.sqrt(3));
});
test('no repeats has four first choices and three thereafter',()=>{
 const m=automaton(['11','22','33','44']);assert.deepEqual(counts(m,5),[1,4,12,36,108,324]);near(spectralRadius(m),3);
});
test('longer memory distinguishes histories with the same last symbol',()=>{
 assert.ok(firstViolation('144',['144']));assert.equal(firstViolation('244',['144']),null);
 const m=automaton(['144']);assert.deepEqual(counts(m,3),[1,4,16,63]);
});
test('finite-state counts and raster agree with brute-force forbidden words',()=>{
 for(const p of presets){const m=automaton(p.forbidden);for(let n=1;n<=5;n++){
  let brute=0;for(let k=0;k<4**n;k++){let code=k,word='';for(let j=0;j<n;j++){word=String(code%4+1)+word;code=Math.floor(code/4);}if(!firstViolation(word,p.forbidden))brute++;}
  assert.equal(counts(m,n).at(-1),brute,`${p.id} depth ${n}`);assert.equal(raster(m,n).count,brute);
 }}
});
test('periodic graph gives two horizontal lines with dimension 1',()=>{
 const p=presets.find(p=>p.id==='two-lines'),m=automaton(p.forbidden);near(spectralRadius(m),2);
 const {pixels,side}=raster(m,8);const rows=[];for(let y=0;y<side;y++)if(pixels.slice(y*side,(y+1)*side).some(Boolean))rows.push(y);assert.deepEqual(rows,[85,170]);
});
test('empty and finite attractors are handled without NaN or dead branches',()=>{
 const empty=automaton(['1','2','3','4']);assert.equal(spectralRadius(empty),0);assert.deepEqual(counts(empty,3),[0,0,0,0]);assert.equal(raster(empty,3).count,0);
 const point=automaton(['2','3','4']);near(spectralRadius(point),1);assert.deepEqual(counts(point,3),[1,1,1,1]);
 const dead=automaton(['11','12','13','14','2','3','4']);assert.equal(raster(dead,4).count,0);
});
test('Rome compiler yields eight maps with the stated addresses',()=>{
 assert.deepEqual(compileRome(['22','23','33']).words,['1','4','21','24','31','34','321','324']);
 const result=compileRome(['41']);assert.ok(result.error?.includes('infinitely'));
 const m=automaton(['22','23','33']),n=7,whole=raster(m,n),compiled=new Uint8Array(whole.pixels.length);
 for(const word of compileRome(m.rules).words){const b=addressBounds(word),part=raster(m,n-word.length);const x0=Math.round(b.x*whole.side),y0=Math.round((1-b.y-b.size)*whole.side);for(let y=0;y<part.side;y++)for(let x=0;x<part.side;x++)compiled[(y0+y)*whole.side+x0+x]=part.pixels[y*part.side+x];}
 assert.deepEqual(compiled,whole.pixels);
});
test('random renderer reverses asymmetric spatial rules correctly',()=>{
 for(const rules of [['41'],['144'],['41','144']])for(const point of chaosPoints(rules,5000,5)){
  assert.equal(firstViolation(addressAt(point[0],point[1],9),rules),null);
 }
});
test('random rendering is reproducible',()=>{assert.deepEqual(chaosPoints(['41'],100,3,7),chaosPoints(['41'],100,3,7));});

test('hidden streams distinguish zero evidence from a counterexample',async()=>{
 const {mysteryStream}=await import('../memory-lab/engine.mjs');
 assert.equal(mysteryStream('rare',400).pairs[12],0);
 assert.ok(mysteryStream('rare',4000).pairs[12]>0);
 assert.equal(mysteryStream('forbidden',40000).pairs[12],0);
 const short=mysteryStream('rare',400),long=mysteryStream('rare',4000);
 assert.deepEqual(short.points,long.points.slice(0,400));
 assert.equal(short.pairs.reduce((a,b)=>a+b,0),400);
});

test('a run taken one step at a time is the run of the random renderer, and it obeys the rules',()=>{
 const walk=createWalk(['41'],7),points=[];for(let i=0;i<180;i++){const s=walk.step(3);if(i>=80)points.push([s.x,s.y]);}
 assert.deepEqual(points,chaosPoints(['41'],100,3,7));
 const run=createWalk(['41','144'],11);let history='',before=0;
 for(let i=0;i<5000;i++){const s=run.step(2);
  // the map applied last is the first digit of the point's address
  assert.equal(addressAt(s.x,s.y,1),String(s.map));assert.ok(!(before===1&&s.map===4),'map 4 directly after map 1');assert.deepEqual(s.next,run.next);
  if(s.map===1)assert.ok(!s.next.includes(4));history=s.map+history;before=s.map;}
 // the maps of the run, newest first, are a spatial address: it contains no forbidden word
 assert.ok(!history.includes('41')&&!history.includes('144'));assert.ok(history.includes('14')&&history.includes('244'));
 const empty=createWalk(['1','2','3','4'],1);assert.equal(empty.step(),null);assert.deepEqual(empty.next,[]);
 assert.deepEqual(createWalk([],1).next,[1,2,3,4]);
});
test("Moran's equation for the eight Rome maps gives the dimension of the counts",()=>{
 const rules=['22','23','33'],words=compileRome(rules).words;assert.equal(words.length,8);
 near(moranDimension(words),Math.log2(spectralRadius(automaton(rules))),1e-9);near(moranDimension(words),1.7507051,1e-6);
 near(moranDimension(['1','2','3','4']),2,1e-9);near(moranDimension(['1','2']),1,1e-9);
 // with only 41 forbidden the list of maps is endless: 1, 2, 3, then 4…42 and 4…43 with any number of 4s
 const endless=['1','2','3'];for(let k=1;k<=60;k++)endless.push('4'.repeat(k)+'2','4'.repeat(k)+'3');
 for(const word of endless.slice(0,40)){assert.equal(firstViolation(word,['41']),null);assert.notEqual(word.at(-1),'4');}
 near(moranDimension(endless),Math.log2(2+Math.sqrt(3)),1e-9);
});

test('the machine reproduces a dimension computed in the literature', () => {
 // Bedient, Frame, Gross, Lanski and Sullivan (Fractals 18, 2010), Examples 2.2 and 4.1: the words 14, 23, 32 and 441
 // give a transition matrix of spectral radius 3.15276, and the dimension log2(3.15276) = 1.65657.
 const rho = spectralRadius(automaton(['14', '23', '32', '441']));
 assert.ok(Math.abs(rho - 3.15276) < 5e-6, `spectral radius ${rho}`); assert.ok(Math.abs(Math.log2(rho) - 1.65657) < 6e-5);
 // Frame and Lanski (1999), as restated there: the list of composite maps is finite exactly when no loop runs through non-Rome nodes.
 assert.equal(compileRome(['22', '23', '33']).words.length, 8); assert.match(compileRome(['41']).error, /cycle/); assert.match(compileRome(['11', '22', '33', '44']).error, /No Rome/);
});
test('Mauldin and Williams: the measure in the critical dimension is finite unless two largest parts of the graph are chained', () => {
 // One strongly connected part with the largest growth: finite. The counts then stay a bounded multiple of λⁿ.
 for (const rules of [[], ['41'], ['11','22','33','44'], ['41','144'], ['22','23','33'], ['14','23','32','441'], ['2','3','4']]) {
  const m = automaton(rules), c = counts(m, 14), lambda = spectralRadius(m), kind = measureClass(m);
  assert.equal(kind.finite, true, rules.join()); assert.equal(kind.parts, 1); near(kind.factor, lambda, 1e-7);
  near(c[14] / lambda ** 14, c[10] / lambda ** 10, 2e-3);
 }
 // Two parts with the same growth and a path from one to the other: infinite. Here the set is the row of
 // horizontal lines at the heights 1, 1/2, 1/4, … and 0, and the count is exactly (n + 1)·2ⁿ.
 for (const rules of [['31','32','41','42'], ['13','14','23','24']]) {
  const m = automaton(rules), c = counts(m, 14), kind = measureClass(m);
  assert.equal(kind.finite, false); assert.equal(kind.parts, 2); near(kind.factor, 2, 1e-9); near(spectralRadius(m), 2, 1e-9);
  for (let n = 1; n <= 14; n++) assert.equal(c[n], (n + 1) * 2 ** n);
 }
 // The same in dimension 0: the addresses 1…12…2 give infinitely many points, a single address gives one point.
 assert.equal(measureClass(automaton(['3','4','21'])).finite, false); assert.equal(counts(automaton(['3','4','21']), 9)[9], 10);
 // Two largest parts with no path between them: the measure is finite, and the count is exactly 2·2ⁿ.
 const apart = automaton(['13','14','23','24','31','32','41','42']), kind = measureClass(apart);
 assert.equal(kind.finite, true); assert.equal(kind.parts, 2); assert.equal(counts(apart, 12)[12], 2 * 2 ** 12);
 // The empty set has no measure to report.
 assert.equal(measureClass(automaton(['1','2','3','4'])), null);
});
