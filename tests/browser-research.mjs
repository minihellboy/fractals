import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1000},reducedMotion:'reduce'}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
page.on('response',r=>{if(r.status()>=400&&r.url().startsWith(base))errors.push(`${r.status()} ${r.url()}`);});
const text=s=>page.locator(s).textContent();
const visit=async s=>{await page.locator(s).scrollIntoViewIfNeeded();await page.waitForTimeout(200);};
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth>innerWidth+1);
await mkdir('artifacts',{recursive:true});
try{
 await page.goto(base+'/open/research/');await page.waitForSelector('html[data-ready=true]');await page.evaluate(()=>document.fonts.ready);
 await visit('#fig-evidence');assert.match(await text('#evidence-range'),/1.5736/);
 await page.locator('[data-parameter="0.5"]').click();assert.equal(await text('#evidence-range'),'A = 1');
 await page.locator('[data-parameter="gap"]').click();assert.match(await text('#evidence-range'),/1.1429/);assert.match(await text('#evidence-a-value'),/algebraic/);
 await page.locator('#evidence-a').fill('0.544');assert.doesNotMatch(await text('#evidence-range'),/1.1429/);
 await page.locator('[data-parameter="0.7"]').click();await page.locator('#evidence-numerics').check();await page.waitForTimeout(400);assert.equal(await text('#evidence-load'),'');
 await page.screenshot({path:'artifacts/research-parameters.png'});
 await visit('#fig-uniform');await page.waitForFunction(()=>document.querySelector('#uniform-one').textContent!=='—');
 const norm=Number(await text('#uniform-all'));await page.locator('#uniform-resolution').fill('8');assert.ok(Number(await text('#uniform-all'))>=norm-.001);
 await page.locator('#uniform-tilt').fill('0');const left=await text('#uniform-one');await page.locator('#uniform-tilt').fill('40');assert.equal(await text('#uniform-one'),left);
 await page.locator('#uniform-a').fill('0.85');assert.equal(await text('#uniform-a-value'),'0.85');assert.match(await text('#uniform-description'),/Finite sampling/);
 await page.screenshot({path:'artifacts/research-densities.png'});
 await visit('#fig-audit');assert.equal(await text('#audit-false'),'1.1667');await page.locator('#audit-theta').fill('0.4');assert.equal(await text('#audit-false'),'1.3333');
 await visit('#catalogue');assert.equal(await page.locator('.question:not([hidden])').count(),28);
 await page.locator('#research-topic').selectOption('Graphs');assert.equal(await page.locator('.question:not([hidden])').count(),6);
 await page.locator('#research-search').fill('Jiang');assert.equal(await page.locator('.question:not([hidden])').count(),1);
 await page.locator('#research-status').selectOption('Open');assert.equal(await page.locator('.question:not([hidden])').count(),0);assert.equal(await page.locator('#research-empty').isVisible(),true);
 await page.locator('#research-reset').click();assert.equal(await page.locator('.question:not([hidden])').count(),28);
 await page.locator('#research-search').fill('Markov');assert.ok(await page.locator('.question:not([hidden])').count()>=1);await page.locator('#research-reset').click();
 const links=await page.locator('main a').evaluateAll(as=>[...new Set(as.map(a=>a.getAttribute('href')).filter(h=>!h.startsWith('http')))]);
 for(const href of links){const url=new URL(href,base+'/open/research/');const response=await page.request.get(url.href);assert.equal(response.status(),200,href);if(url.pathname.endsWith('.pdf'))assert.equal((await response.body()).subarray(0,4).toString(),'%PDF');else if(url.hash)assert.ok((await response.text()).includes(`id="${url.hash.slice(1)}"`),href);}
 assert.equal(await overflow(),false,'desktop overflow');
 await page.setViewportSize({width:390,height:844});await page.goto(base+'/open/research/');await page.waitForSelector('html[data-ready=true]');
 for(const s of ['#fig-evidence','#fig-uniform','#fig-audit','#catalogue','#bernoulli']){await visit(s);assert.equal(await overflow(),false,`mobile overflow at ${s}`);}
 await visit('#parameter-map');await page.screenshot({path:'artifacts/research-mobile.png'});
 await page.locator('#research-search').fill('nothingmatches');await page.emulateMedia({media:'print'});assert.equal(await page.locator('.question').first().isVisible(),true,'print includes questions hidden by filters');
 await page.emulateMedia({media:'screen'});assert.equal(await page.locator('.question:not([hidden])').count(),0,'printing preserves the screen filters');
 await visit('#fig-audit');await page.getByRole('button',{name:'Play Scale parameter θ',exact:true}).click();assert.equal(await text('#audit-theta-value'),'0.49','reduced motion jumps to the final state');
 await page.emulateMedia({reducedMotion:'no-preference'});await page.reload();await page.waitForSelector('html[data-ready=true]');await visit('#fig-evidence');
 const play=page.getByRole('button',{name:'Play Amplitude a',exact:true});await play.click();await page.waitForFunction(()=>Number(document.querySelector('#evidence-a').value)>.7);assert.equal(await play.getAttribute('aria-pressed'),'true');
 await page.locator('[data-parameter="gap"]').click();assert.equal(await play.getAttribute('aria-pressed'),'false','choosing a special parameter stops the animation');assert.match(await text('#evidence-a-value'),/algebraic/);
 const plain=await browser.newContext({javaScriptEnabled:false});const nojs=await plain.newPage();await nojs.goto(base+'/open/research/');assert.equal(await nojs.locator('.question').count(),28);await plain.close();
 assert.deepEqual(errors,[]);console.log('PASS: research guide parameters, density invariants, filters, offline PDFs, chapter links, no-JS reading, print, mobile layout and runtime errors');
}finally{await browser.close();}
