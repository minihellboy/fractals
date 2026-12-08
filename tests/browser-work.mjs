import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const text=sel=>page.locator(sel).textContent();
// the first number in a readout, which may be followed by words
const number=async sel=>Number((await text(sel)).replace('−','-').replace(/,/g,'').match(/-?\d+(\.\d+)?(e-?\d+)?/)?.[0]);
const pause=ms=>page.waitForTimeout(ms);
const until=(sel,test)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test]);
// Exhibits are built when they come near the screen.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
const ink=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/work/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'Fractals at work');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'At work');
 assert.equal(await page.locator('#progress-ticks li').count(),9);
 // 1. Box counting: measured slopes near the exact dimensions, and a coast that lengthens as the boxes shrink.
 await visit('#measure');await until('#measure-d','\\d');
 assert.ok(Math.abs(await number('#measure-d')-Math.log(4)/Math.log(3))<.07);assert.equal(await text('#measure-exact'),'1.262');
 const coarse=await number('#measure-length');assert.match(await text('#measure-eps'),/^16 px/);await page.locator('#measure-size').fill('6');const fine=await number('#measure-length');assert.ok(fine>coarse*1.5,`${fine} vs ${coarse}`);assert.match(await text('#measure-eps'),/^2 px/);
 // The play button runs the slider to its far end: the smallest boxes. With reduced motion it jumps there.
 await page.locator('#fig-measure .play-button').click();assert.match(await text('#measure-eps'),/^1 px/);assert.ok(await number('#measure-length')>fine,'smaller boxes measure a longer curve');await page.locator('#measure-size').fill('6');
 await page.locator('[data-shape="gasket"]').click();assert.ok(Math.abs(await number('#measure-d')-Math.log(3)/Math.log(2))<.06);
 await page.locator('[data-shape="coast"]').click();assert.match(await text('#measure-exact'),/about 1\.250/);assert.ok(await number('#measure-d')>1.1);
 // 2. DLA grows and its mass–radius exponent sits between a line and a disc.
 await visit('#growth');await until('#growth-count','\\d');const before=await number('#growth-count');
 await page.locator('#growth-run').click();await page.waitForFunction(n=>Number(document.querySelector('#growth-count').textContent.replace(/,/g,''))>n+800,before);await page.locator('#growth-run').click();
 const D=await number('#growth-d');assert.ok(D>1.45&&D<1.95,`DLA exponent ${D}`);assert.match(await text('#growth-run'),/Grow/);
 // Follow one walker: exactly one particle is added, and its path is reported and drawn in ochre.
 const ochre=()=>page.locator('#growth-canvas').evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]>140&&d[i]<185&&d[i+1]>55&&d[i+1]<100&&d[i+2]<70)n++;return n;});
 assert.match(await text('#growth-walker'),/No walker/);assert.equal(await ochre(),0);const grown=await number('#growth-count');await page.locator('#growth-one').click();
 assert.equal(await number('#growth-count'),grown+1);assert.match(await text('#growth-walker'),/made [\d,]+ moves.*stuck \d+ sites from the seed/);assert.ok(await ochre()>20,'the path of the walker is drawn');
 await page.locator('#growth-one').click();assert.equal(await number('#growth-count'),grown+2);await page.locator('#growth-run').click();await page.locator('#growth-run').click();assert.match(await text('#growth-walker'),/No walker/);
 // 3. Percolation: islands below the threshold, a crossing cluster above, a fractal at it.
 await visit('#percolation');await until('#perc-spans','yes|no');
 await page.locator('#perc-p').fill('0.45');assert.equal(await text('#perc-spans'),'no');
 await page.locator('#perc-p').fill('0.7');assert.equal(await text('#perc-spans'),'yes');assert.ok(await number('#perc-d')>1.9);
 await page.locator('#perc-critical').click();assert.match(await text('#perc-value'),/0\.5927/);const critical=await number('#perc-d');assert.ok(critical>1.6&&critical<2,`critical cluster ${critical}`);
 await page.locator('#fig-percolation .play-button').click();assert.match(await text('#perc-value'),/0\.8000/);assert.equal(await text('#perc-spans'),'yes');await page.locator('#perc-critical').click();
 // 4. Lorenz: the two orbits separate at about the Lyapunov rate; the figure turns and runs.
 await visit('#lorenz');await until('#lorenz-rate','\\d');const rate=await number('#lorenz-rate');assert.ok(rate>.6&&rate<1.3,`separation rate ${rate}`);
 const t0=await number('#lorenz-time');await page.locator('#lorenz-run').click();await page.waitForFunction(t=>Number(document.querySelector('#lorenz-time').textContent)>t+.5,t0);await page.locator('#lorenz-run').click();
 assert.equal(await page.locator('#lorenz-turn').getAttribute('aria-pressed'),'false','no turning by itself under reduced motion');const still=await ink('#lorenz-canvas');await pause(250);assert.equal(await ink('#lorenz-canvas'),still);
 await page.locator('#lorenz-turn').click();assert.match(await text('#lorenz-turn'),/Stop turning/);await pause(400);assert.notEqual(await ink('#lorenz-canvas'),still,'the figure turns when asked');
 const seen=await ink('#lorenz-canvas');await page.locator('#lorenz-canvas').focus();await page.keyboard.press('ArrowLeft');await page.keyboard.press('ArrowLeft');assert.notEqual(await ink('#lorenz-canvas'),seen);
 assert.equal(await page.locator('#lorenz-turn').getAttribute('aria-pressed'),'false','a key on the figure stops the turn');const held=await ink('#lorenz-canvas');await pause(250);assert.equal(await ink('#lorenz-canvas'),held);
 // 5. Fractal compression: encode, then decode to the same picture from any start.
 await visit('#compression');await page.locator('#pifs-encode').click();await page.waitForSelector('html[data-encoded="8"]');
 assert.match(await text('#pifs-stored'),/256 maps × 23 bits = 736 bytes/);assert.match(await text('#pifs-ratio'),/22\.3 : 1/);
 await page.locator('#pifs-pass').fill('16');const fromBlack=await number('#pifs-psnr');assert.ok(fromBlack>24,`PSNR ${fromBlack}`);
 await page.locator('[data-start="noise"]').click();assert.ok(Math.abs(await number('#pifs-psnr')-fromBlack)<.6,'decoding should not depend on the starting image');
 await page.locator('#pifs-pass').fill('0');assert.ok(await number('#pifs-psnr')<12);
 await page.locator('#pifs-pass').fill('12');await page.locator('#pifs-double').check();assert.match(await text('#pifs-caption'),/256 × 256/);await page.locator('#pifs-double').uncheck();
 await page.locator('[data-block="4"]').click();assert.equal(await text('#pifs-stored'),'—');await page.locator('#pifs-encode').click();await page.waitForSelector('html[data-encoded="4"]',{timeout:60000});
 await page.locator('#pifs-pass').fill('16');assert.match(await text('#pifs-stored'),/1,024 maps × 25 bits/);assert.ok(await number('#pifs-psnr')>fromBlack+1,'smaller blocks should give a better picture');
 // Quadtree: blocks of three sizes. At the tolerance 13 the code is no larger than the 8 × 8 code and the picture is better.
 assert.ok(await page.locator('#pifs-tolerance-row').isHidden()&&await page.locator('#pifs-partition-row').isHidden(),'the quadtree controls show only with the quadtree');
 await page.locator('[data-block="quad"]').click();assert.equal(await text('#pifs-stored'),'—');assert.ok(await page.locator('#pifs-tolerance-row').isVisible());assert.match(await text('#pifs-tolerance-value'),/13 grey levels/);
 await page.locator('[data-start="black"]').click();await page.locator('#pifs-encode').click();await page.waitForSelector('html[data-encoded="quad"]',{timeout:60000});await page.locator('#pifs-pass').fill('16');
 const stored=(await text('#pifs-stored')).match(/^(\d+) maps and (\d+) bits for the tree = (\d+) bytes$/);assert.ok(stored,await text('#pifs-stored'));assert.ok(Number(stored[3])<=736&&Number(stored[1])<256&&Number(stored[2])>=64,`quadtree code: ${stored[0]}`);
 const quad=await number('#pifs-psnr');assert.ok(quad>fromBlack+.5,`quadtree ${quad} dB against ${fromBlack} dB for 8 × 8`);
 await page.locator('[data-start="noise"]').click();assert.ok(Math.abs(await number('#pifs-psnr')-quad)<.6,'quadtree decoding should not depend on the starting image');
 const lines=()=>page.locator('#pifs-decoded').evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]>d[i+1]+25&&d[i+1]>d[i+2]+12)n++;return n;});
 const plain=await lines();await page.locator('#pifs-partition').check();assert.ok(await lines()>plain+800,'the blocks of the partition are drawn');
 await page.locator('#pifs-double').check();assert.match(await text('#pifs-caption'),/256 × 256/);assert.ok(await lines()>plain+800);await page.locator('#pifs-double').uncheck();await page.locator('#pifs-partition').uncheck();assert.ok(await lines()<plain+50);
 await page.locator('#pifs-tolerance').fill('8');assert.equal(await text('#pifs-stored'),'—');await page.locator('#pifs-encode').click();await page.waitForFunction(()=>/bytes/.test(document.querySelector('#pifs-stored').textContent),null,{timeout:60000});
 await page.locator('#pifs-pass').fill('16');assert.ok(await number('#pifs-psnr')>quad+2,'a smaller tolerance gives a better picture');assert.ok(Number((await text('#pifs-stored')).match(/= ([\d,]+) bytes/)[1].replace(',',''))>Number(stored[3]),'and a larger code');
 // 6. Orders of the plane: runs and pages for a window.
 await visit('#hilbert');await page.waitForSelector('#hilbert-table tbody tr');
 await page.locator('#hilbert-level').fill('5');await page.locator('#hilbert-w').fill('2');await page.locator('#hilbert-h').fill('12');
 const cell=async(row,col)=>Number(await page.locator(`#hilbert-table tbody tr:nth-child(${row}) td:nth-child(${col})`).textContent());
 assert.equal(await cell(3,3),12);assert.ok(Math.abs(await cell(1,3)-7)<1.2,'Hilbert runs should be about a quarter of the perimeter');assert.ok(await cell(1,3)<await cell(2,3));assert.equal(await cell(1,4),await cell(2,4));
 await page.locator('#hilbert-canvas').hover({position:{x:40,y:40}});assert.equal(await page.locator('[data-runs="rows"]').textContent(),'12');
 const drawn=await ink('#hilbert-canvas');await page.locator('[data-order="morton"]').click();assert.notEqual(await ink('#hilbert-canvas'),drawn);assert.equal(await text('#hilbert-title'),'Z-order');
 // 7. Terrain: one number sets the roughness, and the figure turns.
 await visit('#terrain');await until('#terrain-surface','\\d');assert.equal(await text('#terrain-surface'),'2.30');assert.equal(await text('#terrain-coast'),'1.30');
 const land=await ink('#terrain-canvas');await page.locator('#terrain-h').fill('0.25');assert.equal(await text('#terrain-surface'),'2.75');assert.notEqual(await ink('#terrain-canvas'),land);
 await page.locator('#terrain-sea').fill('0.6');await page.locator('#terrain-canvas').focus();await page.keyboard.press('ArrowRight');assert.ok(await ink('#terrain-canvas')>5000);
 await page.locator('#fig-terrain .play-button').click();assert.equal(await text('#terrain-h-value'),'0.95');assert.equal(await text('#terrain-surface'),'2.05');
 const flat=await ink('#terrain-canvas');await page.locator('#terrain-turn').click();await pause(400);assert.notEqual(await ink('#terrain-canvas'),flat,'the landscape turns when asked');await page.locator('#terrain-turn').click();assert.match(await text('#terrain-turn'),/Turn slowly/);
 // Two methods. The exponent is measured on the landscape shown: at H = 0.9 spectral synthesis is closer to H than midpoint displacement.
 await page.locator('#terrain-h').fill('0.9');assert.match(await text('#terrain-measured'),/^0\.\d\d · chosen 0\.90$/);const midpoint=await number('#terrain-measured'),midpointInk=await ink('#terrain-canvas');
 assert.equal(await page.locator('[data-method="midpoint"]').getAttribute('aria-pressed'),'true');await page.locator('[data-method="spectral"]').click();assert.equal(await page.locator('[data-method="spectral"]').getAttribute('aria-pressed'),'true');
 const spectral=await number('#terrain-measured');assert.notEqual(await ink('#terrain-canvas'),midpointInk);assert.ok(Math.abs(spectral-.9)<Math.abs(midpoint-.9)-.05&&spectral>.7,`spectral ${spectral}, midpoint ${midpoint}`);
 await page.locator('#terrain-h').fill('0.3');assert.ok(await number('#terrain-measured')<spectral-.3,'a rougher model gives a rougher landscape');assert.equal(await text('#terrain-surface'),'2.70');
 await page.locator('#terrain-new').click();assert.equal(await page.locator('[data-method="spectral"]').getAttribute('aria-pressed'),'true');await page.locator('[data-method="midpoint"]').click();assert.match(await text('#terrain-measured'),/chosen 0\.30$/);
 // 8. Geometry by distance: Walk on Spheres recovers exact linear harmonic potential, and sphere tracing marches empty circles.
 await visit('#fields');await until('#fields-m1','\\d');
 await page.locator('[data-bc="linear"]').click();const wosVal=await number('#fields-m1'),wosExact=await number('#fields-m2');assert.ok(Math.abs(wosVal-wosExact)<.09,`WoS ${wosVal} vs exact ${wosExact}`);
 await page.locator('[data-domain="carpet"]').click();await until('#fields-note',/73 square holes/);
 await page.locator('[data-field-mode="ray"]').click();await until('#fields-m1',/reached/);assert.ok(await number('#fields-m2')>0);
 await page.screenshot({path:'artifacts/work-desktop.png'});
 // Each exhibit keeps its own figure beside its own text; links reach the other topics.
 await visit('#percolation');assert.ok(await page.locator('#fig-percolation').evaluate(f=>{const r=f.getBoundingClientRect();return r.top>=40&&r.left>innerWidth*.35;}),'The figure should sit beside its text');
 assert.equal(await page.locator('.exhibit-lead a[href="/ifs/#moran"]').count(),1);
 // Phone and tablet widths: stacked, nothing overflows.
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await visit('#hilbert');await page.screenshot({path:'artifacts/work-mobile.png'});
 // With motion allowed: the figures turn by themselves until the reader touches them, and a play button moves its slider step by step.
 const moving=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'no-preference'});moving.on('pageerror',e=>errors.push(e.message));
 const inkOf=sel=>moving.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
 await moving.goto(base+'/work/#lorenz');await moving.waitForSelector('html[data-ready="true"]');await moving.evaluate(()=>document.querySelector('#lorenz').scrollIntoView({block:'start'}));await moving.waitForFunction(()=>/\d/.test(document.querySelector('#lorenz-rate').textContent));
 assert.equal(await moving.locator('#lorenz-turn').getAttribute('aria-pressed'),'true');const first=await inkOf('#lorenz-canvas');await moving.waitForTimeout(600);assert.notEqual(await inkOf('#lorenz-canvas'),first,'the figure turns by itself');
 await moving.locator('#lorenz-canvas').dispatchEvent('pointerdown',{pointerId:1,clientX:300,clientY:300});await moving.locator('#lorenz-canvas').dispatchEvent('pointerup',{pointerId:1});assert.equal(await moving.locator('#lorenz-turn').getAttribute('aria-pressed'),'false','a touch stops the turn');
 const rest=await inkOf('#lorenz-canvas');await moving.waitForTimeout(300);assert.equal(await inkOf('#lorenz-canvas'),rest);
 await moving.evaluate(()=>document.querySelector('#percolation').scrollIntoView({block:'start'}));await moving.waitForFunction(()=>/yes|no/.test(document.querySelector('#perc-spans').textContent));
 const play=moving.locator('#fig-percolation .play-button');await play.click();assert.equal(await play.getAttribute('aria-pressed'),'true');await moving.waitForTimeout(700);
 const midway=Number(await moving.locator('#perc-p').inputValue());assert.ok(midway>0.5925&&midway<0.8,`the slider is on its way: ${midway}`);await play.click();assert.equal(await play.getAttribute('aria-pressed'),'false');
 const stopped=await moving.locator('#perc-p').inputValue();await moving.waitForTimeout(300);assert.equal(await moving.locator('#perc-p').inputValue(),stopped,'a second press stops the run');
 await moving.evaluate(()=>document.querySelector('#growth').scrollIntoView({block:'start'}));await moving.waitForFunction(()=>/\d/.test(document.querySelector('#growth-count').textContent));
 await moving.locator('#growth-one').click();await moving.waitForFunction(()=>/made [\d,]+ moves/.test(document.querySelector('#growth-walker').textContent),null,{timeout:15000});await moving.close();
 assert.deepEqual(errors,[]);
 console.log('PASS (At work): box counting against exact dimensions, the coastline effect, DLA growth and exponent, percolation below, at and above the threshold, Lorenz separation rate and rotation, fractal encoding and start-independent decoding at two block sizes, with a quadtree and at two resolutions, range queries along three orders, terrain roughness by two methods with a measured exponent, play buttons on three sliders, one followed walker, slow turning with and without reduced motion, layout at five widths, and runtime errors.');
} finally {await browser.close();}
