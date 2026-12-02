import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text());});
const text=sel=>page.locator(sel).textContent();
const number=async sel=>Number((await text(sel)).replace(/,/g,'').match(/-?[0-9.]+/)[0]);
const until=(sel,test)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test]);
const near=(x,y,tol,what='')=>assert.ok(Math.abs(x-y)<=tol,`${what} ${x} is not within ${tol} of ${y}`);
// Exhibits are built when they come near the screen.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
const ink=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
const cell=async row=>Number(await page.locator(`#fur-table tbody tr:nth-child(${row}) td:last-child`).textContent());
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/projections/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'Shadows, slices and needles');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'Projections');
 assert.equal(await page.locator('#progress-ticks li').count(),7);assert.equal(await page.locator('.status-key .status').count(),4);
 // 1. Marstrand: a typical direction gives min(s, 1); a side and the diagonal give less.
 await visit('#marstrand');await until('#mar-measured','\\d');
 assert.equal(await text('#mar-dim'),'0.861');assert.equal(await text('#mar-typical'),'0.861');near(await number('#mar-measured'),.861,.06,'typical direction');
 assert.ok(await page.locator('#mar-scan polyline').evaluate(p=>p.points.numberOfItems)>300,'the scan covers every direction');
 await page.locator('[data-dir="side"]').click();near(await number('#mar-measured'),.431,.03,'side');assert.match(await text('#mar-name'),/s\/2 = 0\.431/);assert.match(await text('#mar-angle-value'),/^0\.00°/);
 await page.locator('[data-dir="diagonal"]').click();near(await number('#mar-measured'),Math.log(3)/Math.log(5),.03,'diagonal');assert.match(await text('#mar-name'),/0\.683/);
 await page.locator('#mar-ratio').fill('0.25');assert.equal(await text('#mar-dim'),'1.000');near(await number('#mar-measured'),Math.log(3)/Math.log(4),.03,'diagonal at r = 1/4');
 await page.locator('#mar-ratio').fill('0.35');assert.equal(await text('#mar-dim'),'1.321');assert.equal(await text('#mar-typical'),'1.000');assert.match(await text('#mar-name'),/whole interval/);
 await page.locator('[data-dir="typical"]').click();assert.ok(await number('#mar-measured')>.93,'a set of dimension above 1 has a full shadow');
 await page.locator('[data-dir="side"]').click();near(await number('#mar-measured'),Math.log(2)/Math.log(1/.35),.05,'side at r = 0.35');
 const seen=await ink('#mar-canvas');await page.locator('#mar-canvas').focus();await page.keyboard.press('ArrowRight');assert.match(await text('#mar-angle-value'),/^1\.00°/);assert.notEqual(await ink('#mar-canvas'),seen);
 await page.locator('#mar-ratio').fill('0.2');await page.locator('#mar-angle').fill('24');
 // 2. Favard length: exact at stages 0 and 1, falling slowly; thrown lines agree with it.
 await visit('#favard');await page.waitForSelector('html[data-favard="done"]',{timeout:60000});
 await page.locator('#fav-stage').fill('0');near(await number('#fav-length'),4/Math.PI,2e-4,'Fav(K0)');assert.equal(await text('#fav-chance'),'100.0%');
 await page.locator('#fav-stage').fill('1');near(await number('#fav-length'),4/Math.PI*(2+3*Math.SQRT2/4-Math.sqrt(5)),2e-4,'Fav(K1)');
 let last=Infinity;for(let n=0;n<=8;n++){await page.locator('#fav-stage').fill(String(n));const f=await number('#fav-length');assert.ok(f<last);if(n>1)assert.ok(n*f>(n-1)*last,'slower than 1/n');last=f;}
 assert.match(await text('#fav-stage-value'),/65,536 squares/);assert.ok(last>.55&&last<.68,`Fav(K8) = ${last}`);
 await page.locator('#fav-stage').fill('3');const chance=await number('#fav-chance');for(let k=0;k<4;k++)await page.locator('#fav-throw').click();
 assert.equal(await text('#fav-thrown'),'2,000');near(await number('#fav-hit'),chance,4.5,'share of lines that cross');
 await page.locator('#fav-stage').fill('6');assert.ok(await number('#fav-hit')<chance,'fewer of the same lines cross a later stage');
 assert.ok(await page.locator('#fav-profile polyline').evaluate(p=>p.points.numberOfItems)>500);assert.equal(await page.locator('#fav-decay circle').count(),8);
 await page.locator('#fav-clear').click();assert.equal(await text('#fav-thrown'),'0');assert.equal(await text('#fav-hit'),'—');
 // 3. Sums: a resonance with equal ratios, none with ratios 1/5 and 1/8.
 await visit('#sums');await until('#sum-measured','\\d');
 near(await number('#sum-measured'),Math.log(3)/Math.log(5),.03,'C + C at slope 1');assert.match(await text('#sum-name'),/0\.683/);assert.equal(await text('#sum-predicted'),'0.861');
 await page.locator('[data-pair="independent"]').click();assert.equal(await text('#sum-predicted'),'0.764');assert.match(await text('#sum-name'),/no common power/);
 for(const angle of [45,20,70,110,160]){await page.locator('#sum-angle').fill(String(angle));near(await number('#sum-measured'),.764,.05,`ratios 1/5 and 1/8 at ${angle}°`);}
 await page.locator('#sum-angle').fill('0');near(await number('#sum-measured'),.431,.03,'the shadow is A');assert.match(await text('#sum-slope'),/shadow is A/);
 await page.locator('#sum-angle').fill('90');near(await number('#sum-measured'),1/3,.04,'the shadow is B');assert.match(await text('#sum-slope'),/shadow is B/);
 await page.locator('#sum-angle').fill('45');assert.equal(await text('#sum-slope'),'t = 1.000');
 // 4. Slices: the diagonal of C × C stands out; with bases 3 and 4 no line does.
 await visit('#slices');await until('#slice-pieces','\\d');
 assert.equal(await text('#slice-bound'),'0.262 for a typical line');assert.ok(await number('#slice-pieces')<500);near(await number('#slice-measured'),.262,.08,'a line beside the diagonal');
 await page.locator('#slice-find').click();await page.waitForSelector('html[data-search="33"]',{timeout:60000});
 assert.match(await text('#slice-angle-value'),/^(45|135)\.0°/);assert.equal(await text('#slice-pieces'),'65,536');near(await number('#slice-measured'),Math.log(2)/Math.log(3),.03,'the diagonal');assert.match(await text('#slice-note'),/^42,742 · best at (45|135)°, [+−]0\.000$/);
 await page.locator('[data-bases="34"]').click();assert.equal(await text('#slice-bound'),'0.423 for every line');
 await page.locator('#slice-find').click();await page.waitForSelector('html[data-search="34"]',{timeout:90000});
 const crowded=await number('#slice-measured');assert.ok(crowded>.3&&crowded<.48,`the most crowded line has exponent ${crowded}`);
 for(const [angle,offset] of [[45,0],[30,.1],[135,0]]){await page.locator('#slice-angle').fill(String(angle));await page.locator('#slice-offset').fill(String(offset));const e=await number('#slice-measured');assert.ok(e<.46,`${angle}°, ${offset}: ${e}`);}
 await page.locator('#slice-angle').fill('90');assert.match(await text('#slice-measured'),/parallel to an axis/);
 await page.locator('#slice-angle').fill('45');const marks=await ink('#slice-canvas');await page.locator('#slice-canvas').click({position:{x:60,y:60}});assert.notEqual(await text('#slice-offset-value'),'+0.000 from the centre');assert.notEqual(await ink('#slice-canvas'),marks);
 await page.locator('#slice-canvas').focus();await page.keyboard.press('ArrowRight');assert.match(await text('#slice-angle-value'),/^46\.0°/);
 // 5. The Perron tree: area falls as the triangles are cut and slid; the needle keeps its direction.
 await visit('#kakeya');await page.waitForSelector('html[data-kakeya="done"]',{timeout:60000});
 assert.equal(await text('#kak-count'),'32');const five=await number('#kak-area');assert.ok(five>29&&five<31.5,`area at k = 5: ${five}`);assert.ok(await number('#kak-bound')>=five);
 await page.locator('#kak-k').fill('0');assert.equal(await text('#kak-area'),'100.0%');assert.equal(await text('#kak-count'),'1');
 await page.locator('#kak-k').fill('1');near(await number('#kak-area'),66.7,.1,'one cut');assert.match(await text('#kak-alpha-value'),/0\.667/);
 let area=100;for(let k=1;k<=10;k++){await page.locator('#kak-k').fill(String(k));const a=await number('#kak-area');assert.ok(a<area);area=a;}
 assert.equal(await text('#kak-count'),'1,024');assert.ok(area<20&&area>17,`area at k = 10: ${area}`);assert.equal(await page.locator('#kak-plot circle').count(),12);
 await page.locator('#kak-alpha').fill('0.9');assert.equal(await page.locator('#kak-best').isChecked(),false);near(await number('#kak-area'),21.4,.6,'k = 10, α = 0.9');
 await page.locator('#kak-best').check();near(await number('#kak-area'),area,.05);
 const tree=await ink('#kak-canvas');await page.locator('#kak-needle').fill('120');assert.match(await text('#kak-needle-value'),/^120\.0°, in triangle \d+ of 1,024/);assert.notEqual(await ink('#kak-canvas'),tree);
 // 6. Bounds: Kaufman, Falconer, Ren and Wang; Furstenberg sets.
 await visit('#furstenberg');await page.waitForSelector('#fur-table tbody tr');
 assert.equal(await cell(1),.9);assert.equal(await cell(2),.5);assert.equal(await cell(3),.4);
 await page.locator('#fur-s').fill('0.8');assert.equal(await page.locator('#fur-u').getAttribute('max'),'0.8');assert.equal(await page.locator('#fur-table tbody tr:nth-child(2) td:last-child').textContent(),'needs s > 1');
 await page.locator('#fur-u').fill('0.4');assert.equal(await cell(3),0);await page.locator('#fur-u').fill('0.8');assert.equal(await cell(3),.8);assert.equal(await cell(1),.8);
 await page.locator('[data-view="sets"]').click();assert.equal(await cell(1),1.2);assert.equal(await cell(2),1.4);assert.match(await page.locator('#fur-table tbody tr:nth-child(3) td:nth-child(2)').textContent(),/\(3s \+ t\)\/2/);
 await page.locator('#fur-s').fill('1');assert.equal(await cell(2),2);await page.locator('#fur-u').fill('0.5');assert.equal(await cell(2),1.5);assert.equal(await cell(1),1.5);
 // The list of results says how settled each one is; links reach the other topics.
 await visit('#frontier');assert.equal(await page.locator('.frontier li').count(),16);
 assert.equal(await page.locator('.frontier .status-proved').count(),7);assert.equal(await page.locator('.frontier .status-preprint').count(),7);assert.equal(await page.locator('.frontier .status-formal').count(),1);assert.equal(await page.locator('.frontier .status-open').count(),1);
 assert.ok(await page.locator('a[href="/zoom/#frontier"]').count()>=1);assert.equal(await page.locator('.exhibit-lead a[href="/ifs/#moran"]').count(),1);assert.ok(await page.locator('a[href="/space/#marstrand"]').count()>=1);
 await visit('#marstrand');await page.screenshot({path:'artifacts/projections-desktop.png'});
 // Each exhibit keeps its own figure beside its own text.
 await visit('#slices');assert.ok(await page.locator('#fig-slices').evaluate(f=>{const r=f.getBoundingClientRect();return r.top>=40&&r.left>innerWidth*.35;}),'The figure should sit beside its text');
 // Phone and tablet widths: stacked, nothing overflows.
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await visit('#fig-kakeya');await page.screenshot({path:'artifacts/projections-mobile.png'});
 assert.deepEqual(errors,[]);
 console.log('PASS (Projections): Marstrand exponents for typical and special directions at four ratios, Favard lengths against exact values and thrown lines, resonance of sums with equal ratios and none with ratios 1/5 and 1/8, slices of C × C and of the product in bases 3 and 4 with a search over 42,742 lines, Perron tree areas and needle, bounds for exceptional directions and Furstenberg sets, the list of results, layout at five widths, and runtime errors.');
} finally {await browser.close();}
