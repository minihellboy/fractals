import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir, copyFile} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1300,height:1000},reducedMotion:'reduce'}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
page.on('response',r=>{if(r.status()>=400&&r.url().startsWith(base))errors.push(`${r.status()} ${r.url()}`);});
const url=base+'/open/research/contributions/print.html';
const txt=id=>page.locator('#'+id).textContent();
try{
 await page.goto(url);await page.waitForSelector('html[data-ready=true]');
 for(const [n,lower,upper,corners] of [[3,2,2,1],[4,2,2,1],[5,6,6,2],[6,10,10,2],[7,12,20,3],[8,16,26,3],[40,112,1406,19]]){
  await page.locator('#map-count').fill(String(n));
  assert.equal(await txt('bound-lower'),String(lower));assert.equal(await txt('bound-upper'),String(upper));assert.equal(await txt('bound-corners'),String(corners));
 }
 await page.locator('#pressure-split').fill('1');assert.match(await txt('pressure-description'),/four second-order/);
 await page.locator('#pressure-split').fill('0');assert.match(await txt('pressure-description'),/two first-order/);
 await page.locator('main summary').click();assert.equal(await page.locator('main details').getAttribute('open'),'');
 const links=await page.locator('main a').evaluateAll(as=>[...new Set(as.map(a=>a.getAttribute('href')).filter(h=>!h.startsWith('http')))]);
 for(const href of links){const u=new URL(href,url),r=await page.request.get(u.href);assert.equal(r.status(),200,href);if(u.hash)assert.ok((await r.text()).includes(`id="${u.hash.slice(1)}"`),href);}
 const source=await (await page.request.get(new URL('Shadows.lean', url).href)).text();assert.doesNotMatch(source,/\bsorry\b|\badmit\b/);assert.match(source,/isGδ_setOf_shadow_assouadDim_ge/);
 const log=await (await page.request.get(new URL('lean-replay.log', url).href)).text();assert.match(log,/REPLAY COMPLETE/);assert.doesNotMatch(log,/sorryAx|FAILED|error:/);
 await mkdir('artifacts',{recursive:true});await page.locator('#results').scrollIntoViewIfNeeded();await page.screenshot({path:'artifacts/contributions-desktop.png'});
 for(const width of [390,768,1300]){await page.setViewportSize({width,height:900});assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth+1),false,`overflow ${width}`);}
 await page.setViewportSize({width:390,height:844});await page.locator('#sharp').scrollIntoViewIfNeeded();await page.screenshot({path:'artifacts/contributions-mobile.png'});
 const plain=await browser.newContext({javaScriptEnabled:false});const p=await plain.newPage();await p.goto(url);assert.match(await p.locator('#carpets').textContent(),/Exponential zero lemma/);assert.match(await p.locator('#shadows').textContent(),/countable intersection/);await plain.close();
 await page.setViewportSize({width:1300,height:1000});await page.evaluate(()=>document.querySelectorAll('main details').forEach(d=>d.open=true));
 await page.pdf({path:'artifacts/proof-note.pdf',format:'A4',printBackground:true,margin:{top:'14mm',bottom:'14mm',left:'12mm',right:'12mm'}});
 assert.deepEqual(errors,[]);
 if (process.argv.includes('--export-pdf')) {
   await copyFile('artifacts/proof-note.pdf', 'research/2026-11-15-contributions/proof-note.pdf');
 }
 console.log('PASS: contribution controls, proof downloads, source audit, links, mobile layout, no-JS text and PDF export');
}finally{await browser.close();}
