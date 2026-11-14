import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text());});
const text=sel=>page.locator(sel).textContent();
const number=async sel=>Number((await text(sel)).replace(/[^0-9.eE+-]/g,''));
const first=async sel=>Number((await text(sel)).replace(/,/g,'').match(/-?[0-9.]+/)[0]);
const until=(sel,test,timeout=30000)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test],{timeout});
// Exhibits are built when they come near the screen, and their measurements run only while they are on it.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
const ink=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
const between=(x,low,high,what)=>assert.ok(x>low&&x<high,`${what}: ${x} is not between ${low} and ${high}`);
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/chance/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'Fractals made by chance');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'By chance');
 assert.equal(await page.locator('#progress-ticks li').count(),7);assert.equal(await page.locator('.status-key .status').count(),3);
 // 1. Brownian motion: the scaling rule and the two measured dimensions.
 await visit('#brownian');await until('#bm-graph-d','\\d');
 between(await number('#bm-graph-d'),1.38,1.55,'graph dimension');between(await number('#bm-level-d'),.38,.6,'level-set dimension');
 assert.match(await text('#bm-factors'),/time × 16 · height × 4$/);const fitted=await first('#bm-piece');between(fitted/(await number('#bm-range')),.3,3,'the enlarged piece is as tall as the whole, within chance');
 await page.locator('[data-height="equal"]').click();assert.match(await text('#bm-factors'),/height × 16$/);assert.ok(Math.abs(await first('#bm-piece')-4*fitted)<.05,'equal factors make the piece √16 times taller');assert.match(await text('#bm-piece'),/too tall/);
 await page.locator('[data-window="64"]').click();await page.locator('[data-height="root"]').click();assert.match(await text('#bm-factors'),/time × 64 · height × 8$/);
 await page.locator('#bm-start').fill('900');assert.match(await text('#bm-start-value'),/t = 0\.886/);
 await page.locator('#bm-whole').focus();await page.keyboard.press('ArrowLeft');assert.match(await text('#bm-start-value'),/t = 0\.884/);
 const box=await page.locator('#bm-whole').boundingBox();await page.mouse.click(box.x+box.width*.25,box.y+box.height/2);assert.match(await text('#bm-start-value'),/t = 0\.24\d/);
 const height=await text('#bm-range'),drawn=await ink('#bm-zoom');await page.locator('#bm-new').click();assert.notEqual(await text('#bm-range'),height);assert.notEqual(await ink('#bm-zoom'),drawn);
 // 2. The outer boundary of a random walk: near 4/3, far below the whole walk; the replay ends where it began.
 await visit('#hull');await until('#hull-d','\\d');const steps=await text('#hull-steps');
 between(await number('#hull-d'),1.2,1.48,'frontier dimension');assert.ok(await number('#hull-trace-d')>await number('#hull-d')+.15);assert.ok(await first('#hull-steps')>5000);
 await page.locator('#hull-run').click();assert.match(await text('#hull-run'),/Stop/);assert.match(await text('#hull-steps'),/ of /);
 await until('#hull-run','Replay');assert.equal(await text('#hull-steps'),steps);
 await page.locator('#hull-new').click();assert.notEqual(await text('#hull-steps'),steps);between(await number('#hull-d'),1.2,1.48,'frontier dimension of the second walk');
 // 3. Spanning trees: the corner branch is never shorter than the shortest path, and its length grows with exponent near 5/4.
 await visit('#loops');await until('#loops-samples','^120$',90000);
 between(await number('#loops-d'),1.15,1.4,'loop-erased growth exponent');assert.equal(await text('#loops-shortest'),'126');assert.ok(await first('#loops-length')>=126);
 await page.locator('[data-grid="16"]').click();assert.equal(await text('#loops-shortest'),'30');assert.ok(await first('#loops-length')>=30);
 const tree=await ink('#loops-canvas');await page.locator('#loops-new').click();assert.notEqual(await ink('#loops-canvas'),tree);
 // 4. SLE: the phase and the dimension follow κ; the table in the text sets the figure.
 await visit('#sle');const settled=()=>page.waitForSelector('#fig-sle[data-settled="true"]',{timeout:60000});await settled();
 assert.equal(await text('#sle-phase'),'a simple curve');assert.equal(await text('#sle-d'),'1.250');assert.ok(await first('#sle-steps')>=2400);const simple=await ink('#sle-canvas');
 await page.locator('#sle-table [data-kappa="6"]').click();await settled();
 assert.match(await text('#sle-phase'),/touches itself/);assert.equal(await text('#sle-d'),'1.750');assert.equal(await page.locator('#sle-table tr.active th').textContent(),'6');assert.ok(await ink('#sle-canvas')>simple,'a rougher curve covers more of the picture');
 await page.locator('#sle-kappa').fill('8');await settled();assert.match(await text('#sle-phase'),/fills/);assert.equal(await text('#sle-d'),'2.000');
 await page.locator('.tile-switch [data-kappa="2.6667"]').click();await settled();assert.equal(await text('#sle-kappa-value'),'κ = 8/3');assert.equal(await text('#sle-d'),'1.333');
 assert.equal(await page.locator('#sle-table .status-open').count(),1);
 await page.screenshot({path:'artifacts/chance-desktop.png'});
 // 5. The percolation interface: its length grows with an exponent that rises toward 7/4.
 await visit('#interface');await until('#hex-samples','^200$',90000);
 between(await number('#hex-d'),1.55,1.85,'interface growth exponent');between(await number('#hex-local'),1.6,1.9,'exponent between the two largest sizes');
 const path=await text('#hex-steps');await page.locator('[data-hex="64"]').click();assert.notEqual(await text('#hex-steps'),path);
 const colouring=await ink('#hex-canvas');await page.locator('#hex-new').click();assert.notEqual(await ink('#hex-canvas'),colouring);
 // 6. Mandelbrot percolation: the branching thresholds and the dimension formula.
 await visit('#cantor');await until('#cantor-count','\\d');
 assert.equal(await text('#cantor-d'),'1.485');assert.ok(Math.abs(await number('#cantor-measured')-1.485)<.15);assert.equal(await text('#cantor-dead'),'0.88%');
 await page.locator('#cantor-p').fill('0.2');assert.match(await text('#cantor-d'),/dies out/);assert.equal(await text('#cantor-dead'),'100%');assert.equal(await text('#cantor-cross'),'no');
 await page.locator('#cantor-p').fill('1');assert.equal(await text('#cantor-count'),'16,384 of 16,384');assert.equal(await text('#cantor-d'),'2.000');assert.equal(await text('#cantor-cross'),'yes');assert.equal(await text('#cantor-dead'),'0%');
 await page.locator('[data-divide="3"]').click();await page.locator('#cantor-p').fill('0.5');assert.equal(await text('#cantor-d'),'1.369');assert.match(await text('#cantor-depth-value'),/243 × 243/);
 await page.locator('#cantor-depth').fill('2');assert.match(await text('#cantor-count'),/ of 81$/);
 const sample=await text('#cantor-count');await page.locator('#cantor-new').click();await page.locator('#cantor-depth').fill('5');assert.notEqual(await text('#cantor-count'),sample);
 // The last chapter: every line carries a status mark, and links reach the other topics.
 assert.equal(await page.locator('.frontier li').count(),await page.locator('.frontier li > .status').count());
 assert.ok(await page.locator('.frontier .status-open').count()>=4);assert.equal(await page.locator('.frontier .status-preprint').count(),3);
 assert.equal(await page.locator('.frontier a[href="/work/#growth"]').count(),1);assert.equal(await page.locator('.exhibit-lead a[href="/work/#percolation"]').count(),1);
 // Each exhibit keeps its own figure beside its own text.
 await visit('#loops');assert.ok(await page.locator('#fig-loops').evaluate(f=>{const r=f.getBoundingClientRect();return r.top>=40&&r.left>innerWidth*.35;}),'The figure should sit beside its text');
 // Phone and tablet widths: stacked, nothing overflows.
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await visit('#fig-interface');await page.screenshot({path:'artifacts/chance-mobile.png'});
 assert.deepEqual(errors,[]);
 console.log('PASS (By chance): Brownian scaling with both enlargements and two measured dimensions, the walk frontier near 4/3 and its replay, spanning trees and the loop-erased growth exponent, SLE phases and dimension from the slider and from the table, the percolation interface exponent, Mandelbrot percolation thresholds, dimension and crossings, status marks, layout at five widths, and runtime errors.');
} finally {await browser.close();}
