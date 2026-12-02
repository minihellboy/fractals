import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox','--autoplay-policy=no-user-gesture-required']});
const errors=[];
const open=async(options,path='/')=>{const page=await browser.newPage({deviceScaleFactor:1,...options});page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text());});await page.goto(base+path);await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);return page;};
const ink=(page,sel)=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<235||d[i+2]<235)n++;return n;});
const snapshot=(page,sel)=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let h=0;for(let i=0;i<d.length;i+=16)h=(h*31+d[i]+d[i+2])>>>0;return h;});
await mkdir('artifacts',{recursive:true});
try {
 // With reduced motion every tile shows one finished picture and nothing moves.
 let page=await open({viewport:{width:1440,height:1000},reducedMotion:'reduce'});
 assert.equal(await page.locator('h1').textContent(),'Self-similarity');assert.equal(await page.locator('.topics a').count(),11);assert.equal(await page.locator('.topics [aria-current]').count(),0);
 assert.equal(await page.locator('.brand').getAttribute('aria-current'),'page');
 const tiles=await page.locator('.feed .tile').count(),pictures=await page.locator('canvas[data-anim]').count(),films=await page.locator('.tile video').count();
 assert.ok(tiles>=38,`${tiles} tiles`);assert.equal(pictures+films,tiles-3,'every tile but the three notes has a picture or a film');assert.equal(films,3);
 assert.equal(await page.locator('#motion').getAttribute('aria-pressed'),'false');assert.match(await page.locator('#motion').textContent(),/Run the pictures/);
 // every tile leads to a chapter that exists
 const links=await page.locator('.feed a').evaluateAll(list=>list.map(a=>a.getAttribute('href')));assert.ok(links.length>=50);
 for(const href of new Set(links)){const [path,id]=href.split('#');const html=await (await page.request.get(base+path)).text();assert.ok(!id||html.includes(`id="${id}"`),`${href} has no target`);}
 // the tiles are dealt into columns in reading order: the first row starts with the contents and the film
 const columns=await page.locator('.feed-column').count();assert.ok(columns>=4,`${columns} columns`);
 assert.match(await page.locator('.feed-column').nth(0).locator('.tile').first().textContent(),/Eleven topics/);assert.match(await page.locator('.feed-column').nth(1).locator('.tile').first().textContent(),/forbidden things/);
 // scroll through the page: every picture is drawn, and none is empty
 const height=await page.evaluate(()=>document.documentElement.scrollHeight);for(let y=0;y<height;y+=700){await page.evaluate(v=>scrollTo(0,v),y);await page.waitForTimeout(350);}
 assert.equal(await page.locator('canvas[data-drawn]').count(),pictures);
 for(const name of await page.locator('canvas[data-anim]').evaluateAll(list=>list.map(c=>c.dataset.anim)))assert.ok(await ink(page,`canvas[data-anim="${name}"]`)>300,`the ${name} tile is empty`);
 const still=await snapshot(page,'canvas[data-anim="lorenz"]');await page.waitForTimeout(500);assert.equal(await snapshot(page,'canvas[data-anim="lorenz"]'),still,'nothing moves under reduced motion');
 // the filter keeps the tiles of one part
 await page.evaluate(()=>scrollTo(0,0));await page.locator('[data-show="research"]').click();
 assert.equal(await page.locator('.feed .tile:not([hidden])').count(),await page.locator('.feed .tile[data-part~="research"]').count());assert.equal(await page.locator('.feed a.tile:not([hidden]):not(.research)').count(),0);
 await page.locator('[data-show="film"]').click();assert.equal(await page.locator('.feed .tile:not([hidden])').count(),3);
 await page.locator('[data-show="all"]').click();assert.equal(await page.locator('.feed .tile[hidden]').count(),0);
 await page.screenshot({path:'artifacts/overview-desktop.png'});
 // a tile opens its chapter
 await page.locator('a.tile[href="/zoom/#tangents"]').click();await page.waitForSelector('html[data-ready="true"]');assert.equal(await page.locator('h1').textContent(),'Zooming in');
 // the wordmark of a topic leads back
 await page.locator('.brand').click();await page.waitForSelector('.feed');assert.equal(new URL(page.url()).pathname,'/');
 for(const width of [320,390,768,1024]){await page.setViewportSize({width,height:820});await page.waitForTimeout(250);assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),`${width}px viewport overflows`);}
 await page.setViewportSize({width:390,height:844});await page.waitForTimeout(250);assert.equal(await page.locator('.feed-column').count(),2);await page.screenshot({path:'artifacts/overview-mobile.png'});
 await page.close();
 // With motion allowed the pictures move, the films play, and one button stops everything.
 page=await open({viewport:{width:1440,height:1000}});
 assert.equal(await page.locator('#motion').getAttribute('aria-pressed'),'true');
 const first=await snapshot(page,'canvas[data-anim="fern"]');await page.waitForTimeout(900);const second=await snapshot(page,'canvas[data-anim="fern"]');assert.notEqual(second,first,'the fern grows');
 await page.waitForFunction(()=>{const v=document.querySelector('.tile video');return v&&!v.paused&&v.currentTime>0;},null,{timeout:10000});
 await page.locator('#motion').click();assert.match(await page.locator('#motion').textContent(),/Run the pictures/);await page.waitForTimeout(200);
 const held=await snapshot(page,'canvas[data-anim="fern"]');await page.waitForTimeout(700);assert.equal(await snapshot(page,'canvas[data-anim="fern"]'),held,'paused pictures stand still');assert.ok(await page.locator('.tile video').first().evaluate(v=>v.paused));
 // the choice is remembered, and can be undone
 await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.equal(await page.locator('#motion').getAttribute('aria-pressed'),'false');
 await page.locator('#motion').click();await page.waitForTimeout(600);assert.notEqual(await snapshot(page,'canvas[data-anim="fern"]'),held);
 await page.close();
 // A link made before the overview existed still opens the topic it was made for.
 page=await browser.newPage();await page.goto(base+'/#rules=41&depth=6&mode=geometry');await page.waitForSelector('html[data-ready="true"]');assert.equal(new URL(page.url()).pathname,'/memory/');assert.equal(await page.locator('h1').textContent(),'IFS with memory');
 await page.close();
 assert.deepEqual(errors,[]);
 console.log('PASS (Overview): every tile has a picture or a film and leads to a chapter that exists, the tiles are dealt in reading order, pictures stand still under reduced motion and move otherwise, the filter, the pause button and its memory, navigation to a chapter and back, old links to the first topic, layout at five widths, and runtime errors.');
} finally {await browser.close();}
