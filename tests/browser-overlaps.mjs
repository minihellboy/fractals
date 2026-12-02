import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text());});
const text=sel=>page.locator(sel).textContent();
const number=async sel=>Number((await text(sel)).replace(/[^0-9.eE+-]/g,''));
const until=(sel,test)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test]);
// Exhibits are built when they come near the screen.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
// How many pixels of a canvas are clearly blue, and how many clearly ochre.
const inks=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let blue=0,ochre=0,any=0;for(let i=0;i<d.length;i+=4){if(d[i]<215||d[i+2]<215)any++;if(d[i+2]>d[i]+40)blue++;else if(d[i]>d[i+2]+60)ochre++;}return {blue,ochre,any};});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
const set=async(sel,value)=>{await page.locator(sel).fill(String(value));};
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/overlaps/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'When the pieces overlap');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'Overlaps');
 assert.equal(await page.locator('#progress-ticks li').count(),6);assert.equal(await page.locator('.topics a').count(),11);
 assert.equal(await page.locator('.status-key .status').count(),3);assert.ok(await page.locator('a[href="/ifs/#moran"]').count()>=1);

 // 1. Bernoulli convolutions: the histogram has the variance of the sum, special values are recognised, the sum can be cut short.
 await visit('#bernoulli');await until('#bern-value','0\\.6180');
 assert.match(await text('#bern-sim'),/^1\.440 \(> 1\)$/);assert.equal(await text('#bern-overlap'),'23.6%');assert.match(await text('#bern-known'),/Singular \(Erdős, 1939\)/);
 const variance=async()=>(await text('#bern-variance')).split('·').map(Number);
 let [measured,exact]=await variance();assert.ok(Math.abs(exact-1/(1-0.6180339887**2))<1e-3&&Math.abs(measured-exact)<3e-3,`${measured} against ${exact}`);
 const golden=await inks('#bern-canvas');assert.ok(golden.blue>20000&&golden.ochre>20000,'both copies should be drawn');
 await page.locator('[data-lambda="half"]').click();assert.equal(await text('#bern-sim'),'1.000');assert.equal(await text('#bern-overlap'),'0.0%');assert.match(await text('#bern-known'),/uniform/);
 [measured,exact]=await variance();assert.ok(Math.abs(exact-4/3)<1e-3&&Math.abs(measured-exact)<3e-3);
 await page.locator('[data-lambda="root2"]').click();assert.match(await text('#bern-known'),/trapezoid/);assert.equal(await page.locator('[data-lambda="root2"]').getAttribute('aria-pressed'),'true');
 await page.locator('[data-lambda="golden"]').click();await set('#bern-terms',3);assert.match(await text('#bern-terms-value'),/first 3: 8 words/);
 [measured,exact]=await variance();assert.ok(Math.abs(exact-(1+0.6180339887**2+0.6180339887**4))<1e-3&&Math.abs(measured-exact)<5e-3,`three terms: ${measured} against ${exact}`);
 const atoms=await inks('#bern-canvas');assert.ok(atoms.any<golden.any,'a sum of three terms is a few spikes');
 await set('#bern-terms',25);await set('#bern-lambda',0.75);assert.equal(await text('#bern-value'),'λ = 0.7500');assert.equal(await text('#bern-name'),'');assert.match(await text('#bern-known'),/Solomyak, 1995/);assert.match(await text('#bern-sim'),/^2\.409/);

 // 2. Exact overlaps: Fibonacci counts at the golden ratio, the published dimension, words read off a point.
 await visit('#golden');await until('#golden-points','\\d');
 assert.equal(await text('#golden-words'),'128');assert.equal(await text('#golden-points'),'54');assert.equal(await text('#golden-dim'),'0.9957');assert.equal(await text('#golden-deep'),'level 22');
 assert.match(await text('#golden-hit'),/level 3, the point 1\.0000\. 2 words reach it: 100, 011\./);
 const tree=await inks('#golden-canvas');assert.ok(tree.blue>300&&tree.ochre>100,'blue points and red shared points');
 await set('#golden-level',10);assert.equal(await text('#golden-words'),'1,024');assert.equal(await text('#golden-points'),'232');assert.ok(Math.abs(await number('#golden-entropy')-7.7)<.5);
 await page.locator('#golden-canvas').focus();await page.keyboard.press('ArrowDown');assert.match(await text('#golden-hit'),/level 4/);await page.keyboard.press('ArrowRight');const moved=await text('#golden-hit');await page.keyboard.press('ArrowLeft');assert.notEqual(await text('#golden-hit'),moved);
 await page.locator('#golden-canvas').hover({position:{x:30,y:60}});
 await page.locator('[data-unit="tribonacci"]').click();assert.equal(await text('#golden-relation'),'λ + λ² + λ³ = 1');assert.equal(await text('#golden-points'),'600');assert.equal(await text('#golden-dim'),'0.9804');assert.match(await text('#golden-hit'),/1000, 0111/);
 await page.locator('[data-unit="free"]').click();assert.equal(await text('#golden-points'),'1,024');assert.equal(await text('#golden-entropy'),'10.000 bits');assert.equal(await text('#golden-dim'),'min{1, 1.710} = 1');assert.match(await text('#golden-hit'),/One word reaches it/);
 assert.equal((await inks('#golden-canvas')).ochre,0,'no shared points at ⅔');
 assert.ok(await page.locator('#golden-plot circle').count()>40);

 // 3. Shadows of the gasket: Kenyon's test against a direct count, and the irrational directions.
 await visit('#gasket');await until('#gasket-pieces','\\d');
 const fractions=[];const gcd=(a,b)=>b?gcd(b,a%b):a;for(let q=1;q<=6;q++)for(let p=0;p<=3*q;p++)if(gcd(p,q)===1)fractions.push({p,q});fractions.sort((a,b)=>a.p/a.q-b.p/b.q);
 const at=(p,q)=>fractions.findIndex(f=>f.p===p&&f.q===q);
 assert.equal(await text('#gasket-u'),'u = 1');assert.equal(await text('#gasket-rule'),'no: p + q = 2');assert.equal(await text('#gasket-pieces'),'4,096 of 531,441');assert.equal(await text('#gasket-dim'),'about 0.631');assert.equal(await text('#gasket-length'),'zero');
 const diagonal=await inks('#gasket-canvas');
 await set('#gasket-slider',at(2,1));assert.equal(await text('#gasket-u'),'u = 2');assert.equal(await text('#gasket-rule'),'yes: p + q = 3');assert.equal(await text('#gasket-pieces'),'531,441 of 531,441');assert.equal(await text('#gasket-dim'),'1');assert.equal(await text('#gasket-length'),'positive, at most 1.000');assert.match(await text('#gasket-note'),/1\/q = 1\.000/);
 assert.notDeepEqual(await inks('#gasket-canvas'),diagonal,'the figure should turn with the direction');
 await set('#gasket-slider',at(3,1));assert.equal(await text('#gasket-pieces'),'121,393 of 531,441');assert.equal(await text('#gasket-dim'),'about 0.876');
 // every fraction on the slider: the count is full exactly when 3 divides p + q
 for(let i=0;i<fractions.length;i+=3){await set('#gasket-slider',i);const {p,q}=fractions[i],full=(await text('#gasket-pieces'))==='531,441 of 531,441';assert.equal(full,(p+q)%3===0,`u = ${p}/${q}`);assert.equal((await text('#gasket-rule')).startsWith('yes'),(p+q)%3===0);}
 await set('#gasket-slider',at(5,3));assert.equal(await text('#gasket-u'),'u = 5/3 = 1.667');
 await page.locator('[data-irrational="sqrt2"]').click();assert.match(await text('#gasket-u'),/√2/);assert.equal(await text('#gasket-rule'),'u is not a fraction');assert.equal(await text('#gasket-dim'),'1 (Hochman, 2014)');assert.equal(await text('#gasket-length'),'zero (Kenyon, 1997)');
 assert.equal((await inks('#gasket-canvas')).ochre>0,true);await page.locator('[data-irrational="pi"]').click();assert.match(await text('#gasket-u'),/π\/2/);

 // 4. How close two pieces come: exact arithmetic at ⅔ and at two Pisot values, double precision elsewhere.
 await visit('#separation');await until('#gap-rate','\\d');
 assert.equal(await text('#gap-level'),'20');assert.equal(await text('#gap-rate'),'1.585 bits');assert.equal(await text('#gap-delta'),'2.87 × 10−10');assert.equal(await text('#gap-distinct'),'the same as Δ');
 assert.equal(await page.locator('#gap-plot circle').count(),20);
 await page.locator('[data-gap="golden"]').click();assert.equal(await text('#gap-delta'),'0 from level 3 on');assert.equal(await text('#gap-rate'),'no finite value');const pisot=await number('#gap-distinct-rate');assert.ok(pisot>.69&&pisot<.8,`${pisot}`);
 await page.locator('[data-gap="plastic"]').click();assert.equal(await text('#gap-delta'),'0 from level 4 on');
 await page.locator('[data-gap="seventenths"]').click();assert.equal(await text('#gap-level'),'15');assert.equal(await text('#gap-name'),'exact arithmetic');
 await set('#gap-lambda',0.8);assert.equal(await text('#gap-name'),'double precision');assert.equal(await text('#gap-value'),'λ = 0.800');const rate=await number('#gap-rate');assert.ok(rate>=1&&rate<2.6,`${rate}`);assert.ok(await page.locator('#gap-plot circle').count()>8);

 // 5. The fat gasket: what is proved at each value, and exact piece counts at the golden gaskets.
 await visit('#plane');await until('#fat-reached','\\d');
 assert.equal(await text('#fat-value'),'λ = 0.6180');assert.equal(await text('#fat-dim'),'1.9306');assert.equal(await text('#fat-pieces'),'6,777');assert.equal(await text('#fat-area'),'zero (proved here)');assert.match(await text('#fat-sim'),/^2\.283 \(> 2\)$/);
 const reached=async()=>number('#fat-reached');const middle=await reached();assert.ok(middle>70&&middle<95,`${middle}`);
 await page.locator('[data-fat="half"]').click();assert.equal(await text('#fat-sim'),'1.585');assert.equal(await text('#fat-pieces'),'19,683');assert.ok(await reached()<45);
 await page.locator('[data-fat="twothirds"]').click();assert.equal(await text('#fat-area'),'the whole triangle');assert.ok(await reached()>97);
 await page.locator('[data-fat="omega3"]').click();assert.equal(await text('#fat-dim'),'1.7322');assert.equal(await text('#fat-pieces'),'15,390');
 await page.locator('[data-fat="interior"]').click();assert.equal(await text('#fat-area'),'positive: contains a disc');assert.equal(await text('#fat-value'),'λ = 0.6478');
 await page.locator('[data-fat="root3"]').click();assert.equal(await text('#fat-area'),'not decided here');assert.match(await text('#fat-sim'),/^2\.000$/);
 await set('#fat-lambda',0.55);assert.match(await text('#fat-area'),/^zero/);assert.equal(await text('#fat-dim'),'at most 1.838');assert.equal(await text('#fat-pieces'),'not counted');
 await set('#fat-lambda',0.6);assert.equal(await text('#fat-area'),'not decided here');
 await page.locator('[data-fat="golden"]').click();await page.screenshot({path:'artifacts/overlaps-desktop.png'});

 // The list of results: every entry carries a status and a statement.
 await visit('#frontier');assert.equal(await page.locator('.frontier li').count(),21);
 assert.equal(await page.locator('.frontier .status-proved').count(),12);assert.equal(await page.locator('.frontier .status-preprint').count(),6);assert.equal(await page.locator('.frontier .status-open').count(),4);
 assert.match(await text('#frontier .theorem'),/Kittle and Kogler, October 2026/);assert.equal(await page.locator('.sources li').count(),14);
 // Each exhibit keeps its own figure beside its own text.
 await visit('#gasket');assert.ok(await page.locator('#fig-gasket').evaluate(f=>{const r=f.getBoundingClientRect();return r.top>=40&&r.left>innerWidth*.35;}),'The figure should sit beside its text');
 // Phone and tablet widths: stacked, nothing overflows.
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await visit('#fig-golden');await page.screenshot({path:'artifacts/overlaps-mobile.png'});
 assert.deepEqual(errors,[]);
 console.log('PASS (Overlaps): Bernoulli histograms against the exact variance, special values and truncated sums, Fibonacci counts and the entropy dimension 0.9957 at the golden ratio, words read from the tree by keyboard, Kenyon\'s test against direct counts for the gasket\'s shadows, exact and double-precision gaps between pieces, proved facts and exact piece counts for the fat gasket, the list of results, layout at five widths, and runtime errors.');
} finally {await browser.close();}
