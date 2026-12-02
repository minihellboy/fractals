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
 await page.goto(base+'/zoom/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.equal(await text('h1'),'Zooming in');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'Zooming in');
 assert.equal(await page.locator('#progress-ticks li').count(),9);assert.equal(await page.locator('.topics a').count(),11);
 // 1. Two scales: a self-similar set has the same exponent in every window that holds a piece of it.
 await visit('#two-scales');await until('#scale-fit','\\d');
 assert.equal(await text('#scale-exact'),'1.585');near(await number('#scale-fit'),1.585,.2,'gasket window');
 const coarse=await number('#scale-n');await page.locator('#scale-mesh').fill('6');assert.ok(await number('#scale-n')>coarse*3,'a finer mesh needs more squares');assert.equal(await text('#scale-mesh-value'),'R/64');
 await page.locator('#scale-window').fill('5');near(await number('#scale-fit'),1.585,.25,'small gasket window');assert.equal(await text('#scale-window-value'),'1/32 of the set');
 const before=await ink('#scale-canvas');await page.locator('#scale-map').focus();await page.keyboard.press('ArrowRight');await page.keyboard.press('ArrowUp');assert.notEqual(await ink('#scale-canvas'),before,'the arrow keys move the window');
 const map=await page.locator('#scale-map').boundingBox();await page.locator('#scale-map').click({position:{x:map.width*.15,y:map.height*.8}});near(await number('#scale-fit'),1.585,.3,'another gasket window');
 await page.locator('[data-set="dust"]').click();assert.equal(await text('#scale-exact'),'1.262');await page.locator('#scale-window').fill('0');near(await number('#scale-fit'),1.262,.15,'whole dust');
 await page.locator('[data-set="carpet"]').click();assert.equal(await text('#scale-exact'),'1.893');near(await number('#scale-fit'),1.893,.15,'whole carpet');
 // 2. The sequence: box dimension 1/(1+p), but shrinking windows are covered like a solid segment.
 await visit('#sequence');await until('#seq-box','exact');
 assert.match(await text('#seq-box'),/^0\.50\d · exact 0\.500$/);assert.match(await text('#seq-local'),/^(0\.9[5-9]\d|1\.0[0-4]\d) · exact 1$/);
 const wide=await number('#seq-gap');await page.locator('#seq-row').fill('5');assert.ok(await number('#seq-gap')<wide/4,'deeper windows have smaller gaps');
 const needed=await number('#seq-n'),solid=await number('#seq-full');assert.ok(needed<=solid&&needed>=solid/2,`${needed} against ${solid}`);
 await page.locator('#seq-p').fill('2');assert.match(await text('#seq-box'),/^0\.33\d · exact 0\.333$/);assert.match(await text('#seq-local'),/exact 1$/);assert.ok(await ink('#seq-canvas')>20000);
 // 3. Tangents: at the thickest place the exponent climbs to 1.631, at the thinnest it falls to 1.
 await visit('#tangents');await until('#tangent-fit','\\d');
 near(await number('#tangent-fit'),1.35,.08,'whole carpet');assert.equal(await text('#tangent-dim'),'1.631');assert.equal(await text('#tangent-box'),'1.369');
 await page.locator('#tangent-zoom').fill('8');near(await number('#tangent-fit'),1.631,.1,'thick place');const lines=await ink('#tangent-limit');assert.ok(lines>3000);
 await page.locator('[data-place="thin"]').click();assert.equal(await text('#tangent-dim'),'1.000');near(await number('#tangent-fit'),1,.1,'thin place');assert.ok(await ink('#tangent-limit')<lines/4);assert.ok(await ink('#tangent-limit')>100);
 assert.match(await text('#tangent-where'),/1, ½/);
 // 4. Carpets: four dimensions, equal exactly when the columns hold the same number of cells.
 await visit('#carpets');await page.waitForSelector('#carpet-table tbody tr');
 const dim=async name=>Number(await page.locator(`[data-dim="${name}"]`).textContent());
 assert.deepEqual([await dim('assouad'),await dim('box'),await dim('hausdorff'),await dim('lower')],[1.6309,1.3691,1.3497,1]);
 await page.locator('[data-cell="1,0"]').click();assert.match(await text('#carpet-count'),/columns hold 2, 2/);
 assert.deepEqual([await dim('assouad'),await dim('box'),await dim('hausdorff'),await dim('lower')],[1.6309,1.6309,1.6309,1.6309]);
 for(const cell of ['1,0','1,1','0,0','0,2'])await page.locator(`[data-cell="${cell}"]`).click();
 assert.equal(await page.locator('#carpet-editor [aria-pressed="true"]').count(),1,'the last cell cannot be removed');assert.equal(await dim('assouad'),0);
 await page.locator('#carpet-reset').click();assert.equal(await dim('hausdorff'),1.3497);
 await page.locator('[data-grid="3x4"]').click();assert.equal(await page.locator('#carpet-editor button').count(),12);
 const d=[await dim('lower'),await dim('hausdorff'),await dim('box'),await dim('assouad')];assert.ok(d[0]<d[1]&&d[1]<d[2]&&d[2]<d[3],d.join(' '));assert.ok(await ink('#carpet-thick')>await ink('#carpet-thin'));
 await page.locator('[data-grid="2x3"]').click();
 // 5. The spectrum: the corner sits where the formula puts it.
 await visit('#spectrum');await until('#spectrum-value','\\d');
 assert.equal(await text('#spectrum-value'),'0.833');assert.match(await text('#spectrum-corner'),/0\.500$/);assert.equal(await text('#spectrum-ends'),'0.500 · 1.000');
 await page.locator('#spectrum-theta').fill('0.8');assert.equal(await text('#spectrum-value'),'1.000');assert.match(await text('#spectrum-scales'),/16 meshes/);
 await page.locator('#spectrum-p').fill('2');assert.match(await text('#spectrum-corner'),/0\.667$/);
 assert.equal(await page.locator('#spectrum-plot circle').count(),9,'eight measured values and the marker');
 await page.locator('[data-spectrum="mcmullen"]').click();assert.equal(await text('#spectrum-ends'),'1.369 · 1.631');assert.match(await text('#spectrum-corner'),/log 2 \/ log 3 = 0\.631$/);assert.ok(await page.locator('#spectrum-p-row').isHidden());
 await page.locator('#spectrum-theta').fill('0.2');assert.equal(await text('#spectrum-value'),'1.407');
 await page.locator('[data-spectrum="own"]').click();assert.equal(await text('#spectrum-value'),'1.407');
 await page.locator('[data-cell="1,0"]').click();await visit('#spectrum');assert.match(await text('#spectrum-corner'),/none/);assert.equal(await text('#spectrum-value'),'1.631');
 await page.locator('#carpet-reset').click();
 // 6. Overlaps: independent ratios fill the window, dependent ratios never do.
 await visit('#overlaps');await until('#overlap-share','%');
 assert.equal(await text('#overlap-share'),'14%');assert.equal(await text('#overlap-moran'),'0.857');assert.equal(await page.locator('#overlap-table tbody tr').count(),6);
 await page.locator('#overlap-zoom').fill('30');assert.ok(await number('#overlap-share')>=99);const full=await ink('#overlap-canvas');
 await page.locator('[data-ratios="tied"]').click();assert.ok(await number('#overlap-share')<=20);assert.match(await text('#overlap-table'),/1 exactly/);assert.ok(await ink('#overlap-canvas')<full*.6);
 await page.locator('#overlap-zoom').fill('60');assert.ok(await number('#overlap-share')<=20);
 // 7. The snowflake: plane distance divided by snowflake distance stays between 0.48 and 1.02.
 await visit('#embedding');await until('#koch-ratio','\\d');
 for(const [s,t] of [[0,4096],[1024,3072],[2000,2001],[100,3900],[7,4000]]){await page.locator('#koch-s').fill(String(s));await page.locator('#koch-t').fill(String(t));const ratio=await number('#koch-ratio');assert.ok(ratio>.48&&ratio<1.02,`ratio ${ratio} for ${s}, ${t}`);}
 await page.locator('#koch-s').fill('0');await page.locator('#koch-t').fill('1024');assert.equal(await text('#koch-plane'),'0.3333');assert.equal(await text('#koch-snow'),'0.3333');
 await page.locator('#koch-canvas').click({position:{x:300,y:100}});assert.notEqual(await text('#koch-t-value'),'0.2500');
 await page.locator('#koch-s').fill('500');await page.locator('#koch-t').fill('500');assert.match(await text('#koch-ratio'),/coincide/);
 // 8. The Heisenberg group: the height gained is the area swept.
 await visit('#heisenberg');await until('#heis-height','\\d');
 near(await number('#heis-height'),Math.PI*.64,.01,'circle');near(await number('#heis-length'),2*Math.PI*.8,.01);assert.match(await text('#heis-short'),/= 5\.03$/);
 await page.locator('[data-path="turns"]').click();near(await number('#heis-height'),3*Math.PI*.36,.01,'three turns');
 await page.locator('[data-path="eight"]').click();assert.match(await text('#heis-short'),/cancel/);
 await page.locator('[data-path="square"]').click();near(await number('#heis-height'),1.96,.01,'square');
 const seen=await ink('#heis-canvas');await page.locator('#heis-canvas').focus();await page.keyboard.press('ArrowLeft');await page.keyboard.press('ArrowLeft');assert.notEqual(await ink('#heis-canvas'),seen);
 // a clockwise loop drawn on the pad goes down
 const pad=await page.locator('#heis-pad').boundingBox();await page.mouse.move(pad.x+pad.width*.3,pad.y+pad.height*.5);await page.mouse.down();
 for(let k=1;k<=40;k++){const a=Math.PI-2*Math.PI*k/40;await page.mouse.move(pad.x+pad.width*(.5+.2*Math.cos(a)),pad.y+pad.height*(.5-.2*Math.sin(a)));}
 await page.mouse.up();assert.equal(await text('#heis-name'),'your path');near(await number('#heis-height'),-Math.PI*.64,.12,'drawn loop');assert.match(await text('#heis-short'),/2√/);
 assert.match(await text('#heis-table'),/141,225/);assert.equal(await page.locator('#heis-table tbody tr:last-child td:last-child').textContent(),'15.9');
 await page.screenshot({path:'artifacts/zoom-desktop.png'});
 // Each exhibit keeps its own figure beside its own text; the frontier marks how settled each result is.
 await visit('#carpets');assert.ok(await page.locator('#fig-carpets').evaluate(f=>{const r=f.getBoundingClientRect();return r.top>=40&&r.left>innerWidth*.35;}),'The figure should sit beside its text');
 assert.equal(await page.locator('.frontier .status-proved').count(),4);assert.equal(await page.locator('.frontier .status-preprint').count(),8);assert.equal(await page.locator('.frontier .status-open').count(),2);
 assert.equal(await page.locator('.exhibit-lead a[href="/ifs/#moran"]').count(),2);
 // Phone and tablet widths: stacked, nothing overflows.
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await visit('#fig-carpets');await page.screenshot({path:'artifacts/zoom-mobile.png'});
 assert.deepEqual(errors,[]);
 console.log('PASS (Zooming in): local counts on three self-similar sets, the sequence under box counting and under shrinking windows, weak tangents of a carpet at its thickest and thinnest place, four dimensions of an edited carpet, the Assouad spectrum of a sequence and of two carpets, overlaps with independent and dependent ratios, the snowflake embedding, lifted paths in the Heisenberg group, layout at five widths, and runtime errors.');
} finally {await browser.close();}
