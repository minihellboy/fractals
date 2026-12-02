// Browser checks for the topic "With data". Each exhibit has its own checks in tests/browser-data/<key>.mjs.
//   node tests/browser-data.mjs            all exhibits on the page /data/
//   node tests/browser-data.mjs search     one exhibit on the development page /data/dev.html?x=search
import {chromium} from 'playwright';
import assert from 'node:assert/strict';
const base=process.env.LAB_URL||'http://127.0.0.1:8765',only=process.argv[2];
const keys=['search','attractor','roughness','spectrum','interpolate','subdivide'];
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const text=sel=>page.locator(sel).textContent();
// the first number in a readout, which may be followed by words
const number=async sel=>Number((await text(sel)).replace(/−/g,'-').replace(/,/g,'').match(/-?\d+(\.\d+)?(e-?\d+)?/)?.[0]);
const pause=ms=>page.waitForTimeout(ms);
const until=(sel,test)=>page.waitForFunction(([s,t])=>new RegExp(t).test(document.querySelector(s).textContent),[sel,test]);
// Exhibits are built when they come near the screen.
const visit=async sel=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);await page.waitForTimeout(250);};
// the number of pixels of a canvas that are not paper
const ink=sel=>page.locator(sel).evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]<215||d[i+2]<215)n++;return n;});
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
const tools={page,assert,text,number,pause,until,visit,ink};
try {
 await page.goto(base+(only?`/data/dev.html?x=${only}`:'/data/'));
 if(only){await visit('#'+only);await page.waitForSelector('html[data-ready="true"]');}
 else {
  await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
  assert.equal(await text('h1'),'Fractals with data');assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'With data');
  assert.equal(await page.locator('#progress-ticks li').count(),keys.length+1);
 }
 for(const key of only?[only]:keys){
  const {check}=await import(`./browser-data/${key}.mjs`);
  await visit('#'+key);await page.waitForSelector(`#fig-${key}[data-built="true"]`);
  await check(tools);
  assert.deepEqual(errors,[],`page errors in the exhibit ${key}`);
 }
 if(!only)for(const width of [1440,1100,820,390]){await page.setViewportSize({width,height:900});await pause(150);assert.ok(await overflow(),`the page is wider than a window of ${width} pixels`);}
 console.log(only?`browser-data: the exhibit ${only} passed`:`browser-data: ${keys.length} exhibits passed`);
} finally { await browser.close(); }
