import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir,copyFile} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1300,height:1000},reducedMotion:'reduce'}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
page.on('response',r=>{if(r.status()>=400&&r.url().startsWith(base))errors.push(`${r.status()} ${r.url()}`);});
const url=base+'/open/research/structural/print.html';
try{
 await page.goto(url);await page.waitForSelector('html[data-ready=true]');
 for(const n of [3,12,24]){
  await page.locator('#block-n').fill(String(n));
  assert.match(await page.locator('#block-reading').textContent(),new RegExp(`${n} points`));
  assert.match(await page.locator('#block-reading').textContent(),/Inside the proved/);
 }
 await page.locator('#block-away').click();assert.match(await page.locator('#block-angle-value').textContent(),/90/);
 await page.locator('#block-aligned').click();assert.match(await page.locator('#block-angle-value').textContent(),/grid direction/);
 await page.locator('#block-play').click();assert.equal(await page.locator('#block-play').getAttribute('aria-pressed'),'true');
 await page.waitForTimeout(150);await page.locator('#block-play').click();assert.equal(await page.locator('#block-play').getAttribute('aria-pressed'),'false');
 for(const k of [1,4,9]){
  await page.locator('#column-count').fill(String(k));
  const text=await page.locator('#envelope-reading').textContent();
  assert.ok(text.includes(`${2*k-1} pressure pieces`));assert.ok(text.includes(`${4*k-2} transitions`));
 }
 await page.locator('#block-n').fill('12');await page.locator('#block-aligned').click();await page.locator('#column-count').fill('4');
 await mkdir('artifacts',{recursive:true});
 await page.locator('#block-lab').scrollIntoViewIfNeeded();await page.screenshot({path:'artifacts/structural-block-desktop.png'});
 await page.locator('#envelope-canvas').scrollIntoViewIfNeeded();await page.screenshot({path:'artifacts/structural-envelope-desktop.png'});
 for(const width of [390,768,1300]){await page.setViewportSize({width,height:900});assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth>innerWidth+1),false,`overflow ${width}`);}
 await page.setViewportSize({width:390,height:844});await page.locator('#results').scrollIntoViewIfNeeded();await page.screenshot({path:'artifacts/structural-mobile.png'});
 await page.setViewportSize({width:1300,height:1000});
 await page.pdf({path:'artifacts/structural-note.pdf',format:'A4',printBackground:true,margin:{top:'14mm',bottom:'14mm',left:'12mm',right:'12mm'}});
 const links=await page.locator('main a').evaluateAll(as=>[...new Set(as.map(a=>a.getAttribute('href')).filter(h=>!h.startsWith('http')))]);
 for(const href of links){const u=new URL(href,url),r=await page.request.get(u.href);assert.equal(r.status(),200,href);if(u.hash)assert.ok((await r.text()).includes(`id="${u.hash.slice(1)}"`),href);}
 const cert=await (await page.request.get(new URL('six-map-certificate.json', url).href)).json();assert.deepEqual(cert.sample_signs,[1,-1,1,-1]);assert.equal(cert.crossing_upper_certificate.K_prime_terms.length,4);
 const plain=await browser.newContext({javaScriptEnabled:false});const p=await plain.newPage();await p.goto(url);
 for(const [id,text] of [['binary','Keeping'],['gluing','Lemma.'],['six','There are exactly three crossings.']]){
  if(id==='binary')assert.match(await p.locator('#binary').textContent(),/cardinality tied to n/);
  else assert.ok((await p.locator('#'+id).textContent()).includes(text));
 }
 await plain.close();assert.deepEqual(errors,[]);
 if (process.argv.includes('--export-pdf')) {
   await copyFile('artifacts/structural-note.pdf', 'research/2026-11-15-structural/structural-note.pdf');
   await copyFile('artifacts/structural-note.pdf', 'memory-lab/open/research/structural/structural-note.pdf');
 }
 console.log('PASS: structural proof links, exact certificate, interactive blocks and dents, animation controls, responsive layout, no-JS proofs and PDF export');
}finally{await browser.close();}
