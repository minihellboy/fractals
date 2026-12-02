import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const text=sel=>page.locator(sel).textContent();
// the first number in a readout, which may be followed by words
const number=async sel=>Number((await text(sel)).replace('−','-').replace(/,/g,'').match(/-?\d+(\.\d+)?/)?.[0]);
const until=(sel,test)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test]);
// Exhibits are built when they come near the screen.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
const ink=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
const near=(x,y,tol,what)=>assert.ok(Math.abs(x-y)<tol,`${what||''} ${x} is not within ${tol} of ${y}`);
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/open/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'Open problems');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'Open problems');
 assert.equal(await page.locator('#progress-ticks li').count(),10);assert.equal(await page.locator('.topics a').count(),10);
 assert.equal(await page.locator('.status-key .status').count(),5,'five marks: the fourth for work of this book, the fifth for what a proof checker accepted');
 // 1. Rough graphs: the count of the Weierstrass function, and the bound of step 2 of the proof.
 await visit('#graphs');await until('#slice-count','\\d');
 assert.equal(await text('#slice-typical'),'0.485');assert.equal(await text('#slice-box'),'1.485');assert.match(await text('#slice-a-value'),/^0\.70 · a·b = 1\.40$/);
 assert.match(await text('#slice-window-value'),/level 3: width R = 1\/8/);assert.match(await text('#slice-mesh-value'),/5 levels finer: r = 1\/256/);
 assert.match(await text('#slice-count'),/^\d+ of 32$/);const met=await number('#slice-count');assert.ok(met>=4&&met<=32);
 assert.ok(await number('#slice-largest')>=met,'the largest count over all windows is at least the count of this level of window');
 assert.ok(await ink('#slice-canvas')>8000);assert.ok(await ink('#slice-map')>1500);
 // wherever the mesh columns are tall, squares = (R/r) × columns met up to a factor between ½ and 4
 let tall=0;
 for(const [m,k] of [[3,5],[6,4],[8,3],[9,2],[2,3],[0,6]]){
  await page.locator('#slice-window').fill(String(m));await page.locator('#slice-mesh').fill(String(k));
  const q=await number('#slice-check');
  if(await text('#slice-matched')==='yes'){tall++;assert.ok(q>=.5&&q<=4,`window ${m}, mesh ${k}: quotient ${q}`);}
 }
 assert.ok(tall>=2,`${tall} pairs with tall mesh columns`);
 await page.locator('#slice-window').fill('0');await page.locator('#slice-mesh').fill('13');
 assert.match(await text('#slice-window-value'),/whole graph/);assert.match(await text('#slice-count'),/of 8,192$/);
 const whole=await number('#slice-count');assert.ok(whole>300&&whole<=412,`fattest line of the whole graph at level 13: ${whole}`);
 near(await number('#slice-growth'),.52,.08,'growth of the largest count');assert.equal(await text('#slice-matched'),'no');
 assert.ok(await page.locator('#slice-plot circle').count()>=20);
 // Yu's example: the fattest slice grows much faster than an average slice.
 await page.locator('#slice-yu').click();assert.equal(await page.locator('#slice-yu').getAttribute('aria-pressed'),'true');
 assert.equal(await text('#slice-typical'),'0.231');assert.match(await text('#slice-a-value'),/^0\.2023 · a·b = 1\.62$/);assert.match(await text('#slice-count'),/^88 of 4,096$/);
 assert.ok(await number('#slice-growth')>await number('#slice-typical')+.1,'Yu: the fattest slice outgrows the average');
 await page.locator('[data-wave="tent"]').click();await page.locator('[data-base="2"]').click();assert.equal(await page.locator('#slice-yu').getAttribute('aria-pressed'),'false');
 await page.locator('#slice-a').fill('0.8');assert.equal(await text('#slice-box'),'1.678');
 await page.locator('[data-wave="cos"]').click();await page.locator('#slice-a').fill('0.7');
 // the static table of the long run
 assert.equal(await page.locator('#deep-table tbody tr').count(),4);
 // 2. A formula: the tilts form an interval up to a·b = 2 and a Cantor set beyond.
 await visit('#formula');await until('#tilt-kind','\\w');
 assert.equal(await text('#tilt-kind'),'a whole interval');assert.equal(await text('#tilt-reach'),'±2.500');assert.equal(await text('#tilt-ratio'),'0.714');
 const full=await ink('#tilt-canvas');
 await page.locator('[data-product="2.4"]').click();assert.equal(await text('#tilt-kind'),'a Cantor set');assert.equal(await text('#tilt-dim'),'0.792');assert.ok(await ink('#tilt-canvas')<full*.7,'a Cantor set of tilts leaves gaps');
 await page.locator('[data-product="1.618"]').click();assert.equal(await text('#tilt-product-value'),'1.62');assert.equal(await text('#tilt-kind'),'a whole interval');
 assert.equal(await page.locator('#bound-table tbody tr').count(),5);assert.match(await text('#formula .theorem'),/dimA graph\(f\) = 1 \+ lim/);
 // 3. The spectrum: the box dimension at θ = 0, the Assouad dimension from θ = α on.
 await visit('#spectrum');await until('#spec-value','\\d');
 assert.equal(await text('#spec-alpha'),'0.515');assert.equal(await text('#spec-box'),'1.485');assert.equal(await text('#spec-assouad'),'1.743');
 assert.equal(await text('#spec-value'),'1.589');assert.equal(await text('#spec-upper'),'1.693');assert.match(await text('#spec-side'),/^below the corner/);
 await page.locator('[data-known="takagi"]').click();assert.equal(await text('#spec-assouad'),'1.503');assert.equal(await page.locator('[data-known="takagi"]').getAttribute('aria-pressed'),'true');
 await page.locator('#spec-theta').fill('0.8');assert.equal(await text('#spec-value'),'1.503');assert.match(await text('#spec-side'),/^above the corner/);assert.equal(await text('#spec-upper'),'2.000');
 await page.locator('#spec-level').fill('1');assert.equal(await text('#spec-assouad'),'2.000');await page.locator('#spec-theta').fill('0.3');assert.equal(await text('#spec-value'),await text('#spec-upper'),'with A = 2 the spectrum is the largest possible');
 await page.locator('#spec-level').fill('0');assert.equal(await text('#spec-value'),'1.485','with A = D the spectrum is level');
 await page.locator('[data-known="yu"]').click();assert.equal(await text('#spec-box'),'1.231');assert.equal(await text('#spec-assouad'),'1.333');assert.equal(await text('#spec-alpha'),'0.769');assert.ok(await ink('#spec-canvas')>3000);
 // 4. The density of heights: the root mean square is the same at 256 and at 2,048 bins.
 await visit('#density');await until('#dens-l2','\\d');
 near(await number('#dens-l2'),1.47,.03,'Takagi, root mean square');const coarse=await number('#dens-l2'),peak=await number('#dens-sup');assert.ok(peak>3.4&&peak<5,`largest density ${peak}`);
 assert.equal(await text('#dens-reach'),'±2.50');assert.equal(await text('#dens-bins-value'),'256');
 await page.locator('#dens-bins').fill('11');near(await number('#dens-l2'),coarse,.03,'the root mean square has settled');assert.ok(await number('#dens-sup')>=peak,'finer bins can only show a larger peak');
 await page.locator('#dens-tilt').fill('1');assert.equal(await text('#dens-tilt-value'),'1.00');near(await number('#dens-l2'),1.47,.06,'tilted column');
 const bars=await ink('#dens-canvas');await page.locator('[data-dwave="cos"]').click();assert.equal(await text('#dens-reach'),'not only tilts');near(await number('#dens-l2'),1.34,.05,'Weierstrass, root mean square');assert.notEqual(await ink('#dens-canvas'),bars);
 await page.locator('#dens-a').fill('0.9');await page.locator('[data-dwave="tent"]').click();assert.equal(await text('#dens-reach'),'±1.25');near(await number('#dens-l2'),1.6,.12,'a = 0.9');
 assert.equal(await page.locator('#density-table tbody tr').count(),5);assert.match(await text('#density .theorem'),/dimA graph\(f\) = 2 − α δ/);
 // 5. A count on a grid: the bound falls with the steps and with the grid, and stays above the box dimension.
 await visit('#fig-grid');await until('#grid-dimension','\\d');
 assert.equal(await text('#grid-level-value'),'60');assert.equal(await text('#grid-box'),'1.485');assert.equal(await text('#grid-half'),'1.743');assert.equal(await text('#grid-verdict'),'yes');
 const rough=await number('#grid-dimension');assert.ok(rough>1.6&&rough<1.7,`100 × 200 cells, 60 steps: ${rough}`);assert.ok(await ink('#grid-canvas')>40000);
 await page.locator('#grid-level').fill('5');assert.equal(await text('#grid-count'),'25','on this coarse grid a slice of level 5 meets at most 25 columns; the true number is at most 24');const early=await number('#grid-dimension');assert.ok(early>rough);
 await page.locator('#grid-level').fill('120');const settled=await number('#grid-dimension');assert.ok(settled<=rough&&settled>1.6,`120 steps: ${settled}`);near(await number('#grid-ratio'),1.5768,.01,'largest factor on the coarse grid');
 await page.locator('[data-gsize="fine"]').click();const finer=await number('#grid-dimension');assert.ok(finer<settled-.02&&finer>1.485,`200 × 400 cells: ${finer}`);near(finer,1.611,.004);assert.ok(await number('#grid-cells')>50000);
 await page.locator('[data-gsize="coarse"]').click();await page.locator('#grid-a').fill('0.9');assert.equal(await text('#grid-box'),'1.848');assert.ok(await number('#grid-dimension')<1.93&&await number('#grid-dimension')>1.848);
 await page.locator('#grid-a').fill('0.7');await page.locator('#grid-level').fill('60');
 assert.equal(await page.locator('#grid-table tbody tr').count(),5);assert.equal(await page.locator('#grid-takagi tbody tr').count(),7);assert.ok(await page.locator('#grid-weier tbody tr').count()>=6);
 assert.match(await text('#grid .theorem'),/dimA graph\(T\) ≤ 1 \+ log2 ρ/);assert.match(await text('#formal-takagi'),/AssouadDimLE \(graphOn \(takagi \(7 \/ 10\)\)\) \(\d+ \/ 100\)/);
 // every ratio at once: the bound lies between the box dimension and 2 − α/2 on every piece
 await visit('#fig-sweep');await until('#sweep-bound','\\d');
 for(const a of ['0.55','0.7','0.85','0.95']){await page.locator('#sweep-a').fill(a);const bound=await number('#sweep-bound');assert.ok(bound>await number('#sweep-box')&&bound<await number('#sweep-half'),`a = ${a}: bound ${bound}`);}
 assert.ok(await ink('#sweep-canvas')>2500);
 // 6. Shadows: the shadow of the square collapses only when the plane stands at a right angle to it.
 await visit('#shadows');await until('#square-dim','\\d');
 assert.equal(await text('#square-dim'),'2');assert.equal(await text('#square-verdict'),'not exceptional');near(await number('#square-area'),4*Math.cos(55*Math.PI/180),.01,'area of the shadow');
 const before=await ink('#square-canvas');await page.locator('#square-tilt').fill('90');
 assert.equal(await text('#square-dim'),'1');assert.match(await text('#square-verdict'),/^exceptional/);assert.equal(await text('#square-area'),'0.00');assert.notEqual(await ink('#square-canvas'),before);
 await page.locator('#square-turn').fill('140');assert.equal(await text('#square-dim'),'1','a segment for every turn of the plane');
 await page.locator('#square-tilt').fill('30');assert.equal(await text('#square-dim'),'2');
 const turned=await ink('#square-canvas');await page.locator('#square-canvas').focus();await page.keyboard.press('ArrowRight');await page.keyboard.press('ArrowRight');assert.notEqual(await ink('#square-canvas'),turned,'the arrow keys turn the view');
 // 7 and 8: the tables and the formal statement.
 await visit('#beyond');assert.equal(await page.locator('#fig-status tbody tr').count(),7);
 await visit('#machines');assert.equal(await page.locator('#fig-claims tbody tr').count(),7);assert.match(await text('#formal-kakeya'),/IsKakeyaSet F → dimH F = n/);
 await visit('#frontier');assert.ok(await page.locator('#frontier .frontier li').count()>=5);
 assert.ok(await overflow(),'no sideways scroll at desktop width');
 // every link inside the book leads to a page that exists, and to an exhibit that exists there
 const links=await page.locator('main a[href^="/"]').evaluateAll(as=>[...new Set(as.map(a=>a.getAttribute('href')))]);
 for(const href of links){const [path,hash]=href.split('#');const res=await page.request.get(base+path);assert.equal(res.status(),200,href);if(hash)assert.ok((await res.text()).includes(`id="${hash}"`),`${href}: no such exhibit`);}
 await page.goto(base+'/open/');await page.waitForSelector('html[data-ready="true"]');await page.screenshot({path:'artifacts/open-desktop.png'});
 await visit('#graphs');await page.screenshot({path:'artifacts/open-graphs.png'});
 await visit('#formula');await page.screenshot({path:'artifacts/open-formula.png'});
 await visit('#spectrum');await page.screenshot({path:'artifacts/open-spectrum.png'});
 await visit('#density');await page.screenshot({path:'artifacts/open-density.png'});
 await visit('#grid');await page.screenshot({path:'artifacts/open-grid.png'});await visit('#fig-sweep');await page.screenshot({path:'artifacts/open-sweep.png'});
 await visit('#shadows');await page.screenshot({path:'artifacts/open-shadows.png'});
 await visit('#machines');await page.screenshot({path:'artifacts/open-machines.png'});
 // a narrow screen
 await page.setViewportSize({width:390,height:844});await page.goto(base+'/open/');await page.waitForSelector('html[data-ready="true"]');
 assert.ok(await overflow(),'no sideways scroll on a phone');await visit('#fig-slices');await until('#slice-count','\\d');assert.ok(await overflow(),'no sideways scroll at the first exhibit');
 await visit('#grid-weier');assert.ok(await overflow(),'no sideways scroll at the tables of the grid');await visit('#fig-sweep');assert.ok(await overflow(),'no sideways scroll at the plot of all ratios');await visit('#machines');assert.ok(await overflow(),'no sideways scroll at the tables');await page.screenshot({path:'artifacts/open-mobile.png'});
 assert.deepEqual(errors,[]);
 console.log('PASS (Open problems): the count of the Weierstrass function and the bound of step 2 for windows with tall mesh columns, Yu\'s example, the set of tilts as an interval and as a Cantor set, the spectrum between the box dimension and the largest possible one, the density of heights and its settled root mean square, the count on a grid and its bound for every ratio, the square whose shadow collapses for every turn of the plane, the tables and the formal statement, every link into the other topics, layout on desktop and phone, and runtime errors.');
} finally { await browser.close(); }
