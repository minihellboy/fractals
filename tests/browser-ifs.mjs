import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1100},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const text=sel=>page.locator(sel).textContent();
const until=(sel,value)=>page.waitForFunction(([s,v])=>document.querySelector(s).textContent.includes(v),[sel,value]);
// Read a passage: bring it to the top of the reading column and wait for the plate to show its scene.
const read=async(sel,where,value)=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);if(where)await until(where,value);else await page.waitForTimeout(500);};
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/ifs');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.match(page.url(),/\/ifs\/#/);assert.equal(await text('h1'),'Iterated function systems');
 assert.equal(await text('#stage-title'),'Sierpiński gasket');assert.equal(await text('#dimension'),'1.5850');
 await page.screenshot({path:'artifacts/ifs-desktop.png'});
 // One contraction: every orbit ends at the fixed point, and a click moves the starting point.
 await read('#contraction','#stage-title','One contraction');assert.equal(await text('#map-fixed'),'(0.5, 0.5)');assert.equal(await text('#map-ratio'),'0.8');assert.equal(await text('#dimension'),'0.0000');
 const before=await text('#mode-controls');await page.locator('#fractal').click({position:{x:60,y:60}});assert.notEqual(await text('#mode-controls'),before);
 // The orbit can be followed point by point. With reduced motion the action goes straight to its last step.
 await page.locator('#amount').fill('2');assert.equal(await text('#amount-value'),'3');await page.locator('[data-act="orbit"]').click();assert.equal(await text('#amount-value'),'24');
 // The Hutchinson operator, applied step by step.
 await read('#hutchinson','#amount-value','n = 1 · 3 pieces');
 await page.locator('[data-act="deeper"]').click();assert.match(await text('#amount-value'),/n = 2 · 9 pieces/);
 await page.locator('[data-act="restart"]').click();assert.match(await text('#amount-value'),/n = 0 · 1 piece$/);
 // The button beside Depth runs the slider through its range.
 const play=page.locator('#amount-label + .play-button');assert.match(await play.getAttribute('title'),/apply the maps/);await play.click();assert.match(await text('#amount-value'),/n = 9 · 19,683 pieces/);
 // Any seed gives the same limit, with a live error bound.
 await read('#attractor','#stage-detail','seed: letter');
 await page.locator('#attractor [data-seed="disc"]').click();assert.match(await text('#stage-detail'),/seed: disc/);
 await page.locator('[data-depth="7"]').click();assert.match(await text('#bound-line'),/n = 7 give rⁿ = 0\.0078/);
 const picture=()=>page.locator('#fractal').evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let ink=0;for(let i=0;i<d.length;i+=4)if(d[i]<200)ink++;return ink;});
 const fromDisc=await picture();await page.locator('#attractor [data-seed="letter"]').click();const fromLetter=await picture();
 assert.ok(fromDisc>2000&&Math.abs(fromDisc-fromLetter)/fromDisc<.6,'at n = 7 the two seeds should draw nearly the same set');
 // Addresses: in the text and under the pointer.
 await read('#addresses','#amount-value','n = 3 · 27 pieces');
 // An address is built map by map, last digit first. The next address under the pointer replaces the finished build.
 await page.locator('[data-act="build"]').click();assert.equal(await text('#address-label'),'132 · T₁ ∘ T₃ ∘ T₂');assert.match(await text('#address-reason'),/Step 3 of 3: apply T₁\. This is the piece 132\./);
 await page.locator('#addresses .addr[data-addr="132"]').hover();assert.match(await text('#address-label'),/132 · T₁ ∘ T₃ ∘ T₂/);assert.match(await text('#address-reason'),/Apply T₂, then T₃, then T₁/);
 const box=await page.locator('#fractal').boundingBox(),at=(u,v)=>({x:box.width*(.07+u)/1.14,y:box.height*(1-(.07+v)/1.14)});
 await page.locator('#fractal').hover({position:at(.0625,.0625)});assert.match(await text('#address-label'),/^111 · /);
 await page.locator('#fractal').hover({position:at(.5,.9)});assert.match(await text('#address-label'),/^33[1-3] · /);
 // The chaos game.
 await read('#chaos','#amount-value','12');assert.equal(await page.locator('[data-mode="chaos"]').getAttribute('aria-selected'),'true');
 await page.locator('[data-act="game"]').click();assert.equal(await text('#amount-value'),'100,000');assert.match(await page.locator('#amount-label + .play-button').getAttribute('title'),/add the points/);
 await page.locator('[data-points="3000"]').click();assert.equal(await text('#amount-value'),'3,000');
 // Moran's equation, and where it stops telling the truth.
 await read('#moran','#dimension','1.2619');assert.equal((await page.locator('#dimension-table tbody tr').count()),6);
 await page.locator('label[for="dust-ratio"] + .play-button').click();assert.equal(await text('#dust-r'),'r = 0.620');assert.match(await text('#dust-verdict'),/overlap/);assert.equal(await text('#stage-title'),'Four corner maps, r = 0.620');
 await page.locator('#dust-ratio').fill('0.5');assert.equal(await text('#dimension'),'2.0000');assert.match(await text('#dust-verdict'),/tile the square/);
 await page.locator('#dust-ratio').fill('0.6');assert.match(await text('#dimension-note'),/overlap/);assert.ok(Number(await text('#dust-s'))>2);
 await page.locator('[data-load="koch"]').click();assert.equal(await text('#dimension'),'1.2619');assert.equal(await text('#stage-title'),'Koch curve');
 await page.locator('[data-load="carpet"]').click();assert.equal(await text('#dimension'),'1.8928');
 // The collage: a fern is 24 numbers, and they can be edited.
 await read('#collage','#stage-title','Barnsley fern');assert.equal(await text('#dimension'),'—');assert.equal(await page.locator('#map-table tbody tr').count(),4);
 assert.match(await text('#collage-factor'),/r = 0\.851.*6\.7 ε/);
 // The fern in the wind: one angle of the collage changes, the frame stays, and the classic angle is the classic fern again.
 assert.equal(await text('#fern-angle'),'−2.7°');assert.equal(await text('#fern-bound'),'0');const frame=await text('#corner-tr');
 await page.locator('#fern-turn').fill('5');assert.equal(await text('#stage-title'),'Barnsley fern, map 2 turned by 5.0°');assert.equal(await text('#corner-tr'),frame);assert.equal(await text('#dimension'),'—');
 const moved=Number((await text('#fern-bound')).replace(' units',''));assert.ok(moved>5&&moved<9,`bound ${moved}`);assert.ok(!(await page.locator('#resume').isVisible()),'a turned fern is part of the text, not the reader\'s own system');
 await page.locator('#fern-turn').fill('-2.2');const slight=Number((await text('#fern-bound')).replace(' units',''));assert.ok(slight>.2&&slight<.8,`bound ${slight}`);
 await page.locator('label[for="fern-turn"] + .play-button').click();assert.equal(await text('#stage-title'),'Barnsley fern, map 2 turned by 12.0°');assert.match(await text('#fern-verdict'),/of no use/);
 await page.locator('#fern-turn').fill('-2.7');assert.equal(await text('#stage-title'),'Barnsley fern');assert.equal(await text('#fern-bound'),'0');assert.match(await text('#fern-verdict'),/Barnsley's fern/);
 await page.locator('#collage [data-act="blueprint"]').click();assert.ok(await page.locator('#show-blueprint').isChecked());
 const cell=page.locator('#map-table input[data-map="1"][data-entry="0"]');
 await cell.fill('0.8');await cell.press('Enter');assert.equal(await text('#stage-title'),'Your own system');
 // A system the reader typed in stays while they read on; the text's figure is one click away.
 await read('#moran');assert.equal(await text('#stage-title'),'Your own system');assert.ok(await page.locator('#resume').isVisible());
 await page.locator('#resume').click();assert.equal(await text('#stage-title'),'Cantor dust');await read('#collage','#stage-title','Barnsley fern');
 await cell.fill('1.2');await cell.press('Enter');assert.match(await text('#map-error'),/T₂ has ratio 1\.2.*not a contraction/);assert.equal(await text('#maps-kind'),'not contractive');
 await cell.fill('0.85');await cell.press('Enter');assert.equal(await text('#map-error'),'');assert.equal(await text('#stage-title'),'Barnsley fern');
 await page.locator('#add-map').click();assert.equal(await page.locator('#map-table tbody tr').count(),5);await page.locator('[data-remove="4"]').click();assert.equal(await page.locator('#map-table tbody tr').count(),4);
 // The lab keeps its system through a detour into the text; pinned, the square ignores the text.
 await read('#lab');await page.locator('[data-preset="dragon"]').click();assert.equal(await text('#dimension'),'2.0000');
 await read('#moran','#stage-title','Cantor dust');await read('#lab','#stage-title','Heighway dragon');
 await page.locator('#follow').click();await read('#hutchinson');assert.equal(await text('#stage-title'),'Heighway dragon');
 await page.locator('[data-mode="iterate"]').focus();await page.keyboard.press('ArrowRight');assert.equal(await page.locator('[data-mode="chaos"]').getAttribute('aria-selected'),'true');
 const download=page.waitForEvent('download');await page.locator('#export').click();assert.match((await download).suggestedFilename(),/^ifs-dragon-/);
 await page.locator('#follow').click();await until('#stage-title','Sierpiński gasket');
 // Phone: the square rides above the text and nothing overflows.
 await page.setViewportSize({width:390,height:844});await page.evaluate(()=>window.scrollTo(0,0));await page.waitForTimeout(300);
 assert.ok(await overflow(),'Phone page overflows horizontally');
 await read('#collage','#stage-title','Barnsley fern');assert.ok(await overflow(),'The map table widens the page');
 assert.ok(await page.locator('#fractal').evaluate(c=>{const r=c.getBoundingClientRect();return r.top>=0&&r.bottom<innerHeight*.7;}),'The square should stay pinned above the text on a phone');
 await page.screenshot({path:'artifacts/ifs-mobile.png'});
 for(const width of [320,768,1024]){await page.setViewportSize({width,height:780});await page.waitForTimeout(150);assert.ok(await overflow(),`${width}px viewport overflows`);}
 // A link that carries maps opens on that system: two halves of a segment have dimension 1.
 await page.setViewportSize({width:1440,height:1100});
 await page.goto(base+'/ifs/#maps=0.5,0,0,0.5,0,0;0.5,0,0,0.5,0.5,0&mode=iterate&depth=3&seed=disc');await page.reload();await page.waitForSelector('html[data-ready="true"]');
 assert.equal(await text('#stage-title'),'Your own system');assert.equal(await text('#dimension'),'1.0000');assert.match(await text('#amount-value'),/n = 3 · 8 pieces/);assert.match(await text('#stage-detail'),/seed: disc/);
 await page.goto(base+'/ifs/#maps=9,9&mode=x');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.notEqual(await text('#stage-title'),'Your own system');assert.match(await text('#dimension'),/^\d\.\d{4}$/);
 // The two topics lead to each other.
 await page.locator('.menu summary',{hasText:'Theory'}).click();await page.locator('.topics a',{hasText:'IFS with memory'}).click();await page.waitForSelector('html[data-ready="true"]');assert.equal(await text('h1'),'IFS with memory');assert.equal(await text('#dimension'),'1.9000');
 await page.locator('.menu summary',{hasText:'Theory'}).click();await page.locator('.topics a',{hasText:/^IFS$/}).click();await page.waitForFunction(()=>document.querySelector('h1')?.textContent==='Iterated function systems');
 assert.deepEqual(errors,[]);
 console.log('PASS (IFS): scenes for all eight chapters, orbit start and orbit step by step, Hutchinson steps and the play button, seeds and error bound, an address built map by map, addresses in text and under the pointer, chaos game, Moran equation and the overlap case, collage and map editing, the fern in the wind, lab memory, pinning, keyboard tabs, export, phone layout, link restoration, topic navigation, and runtime errors.');
} finally {await browser.close();}
