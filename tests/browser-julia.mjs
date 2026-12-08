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
// How much of the square is the ink of the bounded set, and how much is ochre marks.
const pixels=()=>page.locator('#fractal').evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let ink=0,ochre=0;for(let i=0;i<d.length;i+=4){if(d[i]<70&&d[i+1]<110&&d[i+2]>140)ink++;if(d[i]>140&&d[i+1]>50&&d[i+1]<100&&d[i+2]<60)ochre++;}return {ink,ochre};});
const canvas=page.locator('#fractal');
const at=async(fx,fy)=>{const b=await canvas.boundingBox();return {x:b.width*fx,y:b.height*fy};};
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/julia');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.match(page.url(),/\/julia\/#/);assert.equal(await text('h1'),'Julia and Mandelbrot sets');
 assert.equal(await text('#stage-title'),'Douady’s rabbit');assert.equal(await text('#fate'),'period 3');assert.equal(await text('#c-kind'),'in M');
 assert.ok((await pixels()).ink>60000,'The filled Julia set should be drawn in ink');
 await page.screenshot({path:'artifacts/julia-desktop.png'});
 // The corner map chooses c: a click at c = −1 turns the rabbit into the basilica.
 await canvas.click({position:await at((818+.36667*360)/1200,(22+180)/1200)});assert.equal(await text('#fate'),'period 2');assert.ok(Math.abs(Number(await page.locator('#c-re').inputValue())+1)<.02);
 // One map, iterated: a bounded orbit, an escaping one, and a click that chooses z₀.
 await read('#orbit','#stage-title','A spiral sink');assert.match(await text('#address-label'),/z₀ = 0\.75 − 0\.55i/);assert.match(await text('#address-reason'),/still inside the escape radius/);
 await page.locator('[data-z0="0.85,-0.2"]').click();assert.match(await text('#address-reason'),/leaves the escape radius at step 5/);
 await canvas.click({position:await at(.5,.5)});assert.match(await text('#address-label'),/z₀ = 0/);assert.match(await text('#address-reason'),/still inside/);
 // The orbit can be stepped through: fewer steps, fewer marks, and a sentence about the newest point.
 await page.locator('[data-z0="0.75,-0.55"]').click();assert.equal(await text('#orbit-steps-value'),'all 60 steps');const whole=(await pixels()).ink;
 await page.locator('#orbit-steps').fill('5');assert.equal(await text('#orbit-steps-value'),'5 steps');assert.match(await text('#orbit-steps-note'),/^After 5 steps the orbit is at z₅ = .* from 0\.$/);assert.notEqual((await pixels()).ink,whole,'a shorter orbit covers less of the set');
 await page.locator('#orbit-steps').fill('0');assert.match(await text('#orbit-steps-note'),/^The orbit starts at z₀ = 0\.75 − 0\.55i\.$/);
 await page.locator('[data-z0="0.85,-0.2"]').click();await page.locator('#orbit-steps').fill('8');assert.match(await text('#orbit-steps-note'),/It passed the escape radius at step 5\.$/);
 assert.equal(await page.locator('label[for="orbit-steps"] + .play-button').count(),1);await page.locator('label[for="orbit-steps"] + .play-button').click();assert.equal(await text('#orbit-steps-value'),'all 60 steps');
 // The filled Julia set and twelve classic parameters.
 await read('#filled','#stage-title','Basilica');assert.equal(await page.locator('#presets .preset').count(),12);
 await page.locator('[data-preset="dendrite"]').click();assert.equal(await text('#stage-title'),'Dendrite');assert.equal(await text('#fate'),'bounded');assert.equal(await page.locator('#c-im').inputValue(),'1');
 await page.locator('[data-preset="dust"]').click();assert.equal(await text('#fate'),'escapes');assert.equal(await text('#c-kind'),'outside M');assert.match(await text('#fate-note'),/after 15 steps: J is a Cantor dust/);
 // The Julia set as an attractor: the backward orbit drawn over the escape-time picture.
 await read('#inverse','#stage-title','Douady’s rabbit');assert.equal(await page.locator('[data-points="3000"]').getAttribute('aria-pressed'),'true');
 const few=(await pixels()).ochre;await page.locator('[data-points="60000"]').click();const many=(await pixels()).ochre;assert.ok(few>2000&&many>few*1.5,`backward orbit marks: ${few} then ${many}`);
 await page.locator('[data-points="12"]').click();assert.ok((await pixels()).ochre>500);
 // A complex ratio: magnifying by the multiplier at a fixed point.
 await read('#similar','#pivot-point','1.618');assert.equal(await text('#pivot-abs'),'3.2361');assert.match(await text('#pivot-kind'),/β, repelling/);assert.match(await text('#stage-detail'),/^×5\.7$/);
 const before=await pixels();await page.locator('[data-act="lambda-in"]').click();assert.match(await text('#stage-detail'),/^×18$/);
 const after=await pixels();assert.ok(Math.abs(after.ink-before.ink)/before.ink<.08,`magnifying by λ should reproduce the picture: ${before.ink} → ${after.ink}`);
 await page.locator('[data-act="lambda-out"]').click();assert.match(await text('#stage-detail'),/^×5\.7$/);
 await page.locator('[data-pivot="alpha"]').click();assert.equal(await text('#stage-title'),'Douady’s rabbit');assert.match(await text('#pivot-kind'),/α, repelling/);assert.match(await text('#pivot-turn'),/0\.333 of a turn/);
 const ears=await pixels();await page.locator('[data-act="lambda-in"]').click();assert.match(await text('#stage-detail'),/^×16 · turned −120°$/);
 assert.ok(Math.abs((await pixels()).ink-ears.ink)/ears.ink<.05,'each ear of the rabbit should land on the next');
 await page.locator('[data-act="reset-view"]').click();assert.match(await text('#stage-detail'),/^×1$/);
 // The dichotomy: through c = ¼ the set goes from one piece to dust.
 await read('#dichotomy','#stage-title','Julia set, c = 0.2');assert.equal(await text('#c-slider-fate'),'stays bounded');assert.ok(await page.locator('#show-critical').isChecked());
 await page.locator('#c-slider').fill('0.25');assert.equal(await text('#c-slider-fate'),'stays bounded');assert.equal(await text('#stage-title'),'Cauliflower');
 await page.locator('#c-slider').fill('0.3');assert.match(await text('#c-slider-fate'),/escapes after \d+ steps/);assert.match(await text('#c-slider-verdict'),/Cantor dust/);assert.equal(await text('#fate'),'escapes');
 await page.locator('#c-slider').fill('0.2');assert.equal(await text('#c-slider-verdict'),'the set is in one piece');
 await page.locator('label[for="c-slider"] + .play-button').click();assert.equal(await text('#c-slider-value'),'c = 0.400');assert.match(await text('#c-slider-fate'),/escapes after 7 steps/);
 // The Mandelbrot set: every point is a parameter.
 await read('#dichotomy h3','#stage-title','The Mandelbrot set');assert.equal(await page.locator('[data-mode="mandel"]').getAttribute('aria-selected'),'true');
 await canvas.hover({position:await at(.7,.5)});assert.match(await text('#address-label'),/^c = /);assert.match(await text('#address-reason'),/attracting fixed point/);
 await canvas.click({position:await at(.7,.5)});assert.equal(await text('#fate'),'period 1');assert.ok(Math.abs(Number(await page.locator('#c-re').inputValue()))<.02);
 await canvas.click({position:await at(.36667,.5)});assert.equal(await text('#fate'),'period 2');
 await canvas.click({position:await at(.92,.9)});assert.equal(await text('#fate'),'escapes');
 // Components, periods and centres.
 await read('#inside','#fate','period 2');assert.equal(await page.locator('#component-table tbody tr').count(),7);
 // The multiplier μ of α chooses c: inside the cardioid α attracts, beyond its edge at a third of a turn a 3-cycle does.
 await page.locator('#mu-turn').fill('0.334');assert.equal(await text('#mu-fate'),'spirals into α');assert.match(await text('#mu-verdict'),/inside the cardioid$/);assert.match(await text('#mu-turn-value'),/^0\.334 of a full turn, near 1\/3$/);
 assert.equal(await page.locator('[data-mode="julia"]').getAttribute('aria-selected'),'true');assert.equal(await text('#fate'),'period 1');assert.ok(await page.locator('#show-critical').isChecked());
 await page.locator('#mu-size').fill('1');assert.equal(await text('#mu-fate'),'stays bounded');assert.match(await text('#mu-verdict'),/on the edge of the cardioid$/);
 await page.locator('#mu-size').fill('1.04');assert.equal(await text('#mu-fate'),'settles on a cycle of period 3');assert.match(await text('#mu-verdict'),/in a bulb$/);assert.equal(await text('#fate'),'period 3');assert.equal(await text('#mu-size-value'),'|μ| = 1.04');
 await page.locator('#mu-turn').fill('0.5');assert.equal(await text('#mu-fate'),'settles on a cycle of period 2');
 await page.locator('#mu-turn').fill('0.29');assert.match(await text('#mu-fate'),/^escapes after \d+ steps$/);assert.match(await text('#mu-verdict'),/outside M$/);assert.equal(await text('#fate'),'escapes');
 await page.locator('label[for="mu-turn"] + .play-button').click();assert.match(await text('#mu-turn-value'),/^1\.000 of a full turn$/);assert.equal(await text('#mu-fate'),'spirals into α');
 await page.locator('[data-act="show-m"]').click();assert.equal(await page.locator('[data-mode="mandel"]').getAttribute('aria-selected'),'true');
 await page.getByRole('button',{name:'Bulb at angle 2/5'}).click();assert.equal(await text('#fate'),'period 5');assert.match(await text('#fate-note'),/superattracting/);
 await page.getByRole('button',{name:'Bulb at angle 1/6'}).click();assert.equal(await text('#fate'),'period 6');
 // Tan Lei: the map near c = i beside the Julia set of i near i; and a small copy of M.
 await read('#alike','#stage-title','M near c = i');assert.equal(await text('#fate'),'bounded');assert.match(await text('#stage-detail'),/^×13$/);
 // one step by the true ratio 4 + 4i: magnify by 4√2 and turn by an eighth of a turn; the corner view takes the same step
 const hashBefore=await page.evaluate(()=>location.hash);await page.locator('[data-act="ratio-in"]').click();assert.match(await text('#stage-detail'),/^×71 · turned −45°$/);
 await page.waitForFunction(h=>location.hash!==h,hashBefore);assert.match(decodeURIComponent(await page.evaluate(()=>location.hash)),/vm=0,1,0\.0212\d*,-0\.785\d*/);
 await page.locator('[data-act="ratio-out"]').click();assert.match(await text('#stage-detail'),/^×13$/);await page.locator('[data-act="ratio-in"]').click();
 await page.locator('[data-view]').click();assert.equal(await text('#stage-title'),'The Mandelbrot set');assert.equal(await text('#fate'),'period 3');assert.ok(Math.abs(Number(await page.locator('#c-re').inputValue())+1.754878)<1e-5);
 assert.ok((await pixels()).ink>20000,'the small copy of M should fill part of the view');
 // A view the reader navigated to is kept while they read on; the text's figure is one click away.
 await read('#filled','#stage-title','Basilica');await page.locator('#zoom-in').click();assert.match(await text('#stage-detail'),/^×2$/);
 await read('#inverse');assert.equal(await text('#stage-title'),'Basilica');assert.ok(await page.locator('#resume').isVisible());
 await page.locator('#resume').click();assert.equal(await text('#stage-title'),'Douady’s rabbit');assert.ok(await page.locator('#resume').isHidden());
 // The wheel scrolls the page until the square has been clicked; then it zooms.
 await read('#filled','#stage-title','Basilica');
 const box=await canvas.boundingBox();await page.mouse.move(box.x+box.width*.3,box.y+box.height*.7);
 const y0=await page.evaluate(()=>scrollY);await page.mouse.wheel(0,200);await page.waitForTimeout(200);assert.ok(await page.evaluate(()=>scrollY)>y0,'an unfocused square must not capture the wheel');assert.match(await text('#stage-detail'),/^×1$/);
 await read('#filled');await canvas.click({position:await at(.3,.7)});const y1=await page.evaluate(()=>scrollY);
 await page.mouse.wheel(0,-600);await page.waitForTimeout(200);assert.equal(await page.evaluate(()=>scrollY),y1);assert.notEqual(await text('#stage-detail'),'×1');
 await page.keyboard.press('0');assert.match(await text('#stage-detail'),/^×1$/);await page.keyboard.press('+');assert.match(await text('#stage-detail'),/^×1\.5$/);await page.keyboard.press('Escape');
 // The lab: exponent, typed parameters, tabs, export.
 await read('#lab');await page.locator('#degree').fill('3');assert.match(await text('#stage-detail'),/d = 3/);assert.ok(await page.locator('#show-fixed').isDisabled());
 await page.locator('#degree').fill('2');await page.locator('[data-mode="julia"]').click();
 await page.locator('#c-re').fill('-0.75');await page.locator('#c-re').press('Enter');await page.locator('#c-im').fill('0');await page.locator('#c-im').press('Enter');assert.equal(await text('#stage-title'),'San Marco');assert.equal(await text('#fate'),'bounded');
 await page.locator('#c-re').fill('9');await page.locator('#c-re').press('Enter');assert.match(await text('#c-error'),/at most 4/);assert.equal(await text('#stage-title'),'San Marco');
 await page.locator('#c-re').fill('0.05');await page.locator('#c-re').press('Enter');assert.equal(await text('#c-error'),'');assert.match(await text('#c-note'),/Ruelle, to second order: dim J ≈ 1\.0009/);
 // Ruelle's estimate for another exponent: 4 log d in place of 4 log 2
 await page.locator('#degree').fill('3');assert.match(await text('#c-note'),/Ruelle, to second order for d = 3: dim J ≈ 1\.0006/);await page.locator('#degree').fill('2');assert.match(await text('#c-note'),/Ruelle, to second order: dim J ≈ 1\.0009/);
 await page.locator('[data-mode="julia"]').focus();await page.keyboard.press('ArrowRight');assert.equal(await page.locator('[data-mode="mandel"]').getAttribute('aria-selected'),'true');
 const download=page.waitForEvent('download');await page.locator('#export').click();assert.match((await download).suggestedFilename(),/^mandel-/);
 await page.locator('#follow').click();assert.equal(await page.locator('#follow').getAttribute('aria-pressed'),'false');await read('#orbit');assert.equal(await page.locator('[data-mode="mandel"]').getAttribute('aria-selected'),'true');
 // Unpinned, a view the reader zoomed by hand is still theirs until they ask for the passage.
 await page.locator('#follow').click();assert.ok(await page.locator('#resume').isVisible());await page.locator('#resume').click();await until('#stage-title','A spiral sink');
 // Phone: the square rides above the text and nothing overflows.
 await page.setViewportSize({width:390,height:844});await page.evaluate(()=>window.scrollTo(0,0));await page.waitForTimeout(400);
 assert.ok(await overflow(),'Phone page overflows horizontally');
 await read('#inside','#fate','period 2');assert.ok(await overflow(),'The component table widens the page');
 assert.ok(await canvas.evaluate(c=>{const r=c.getBoundingClientRect();return r.top>=0&&r.bottom<innerHeight*.7;}),'The square should stay pinned above the text on a phone');
 await page.screenshot({path:'artifacts/julia-mobile.png'});
 for(const width of [320,768,1024]){await page.setViewportSize({width,height:780});await page.waitForTimeout(150);assert.ok(await overflow(),`${width}px viewport overflows`);}
 // A link that carries a parameter opens on it; a broken link opens on the text's own figure.
 await page.setViewportSize({width:1440,height:1100});
 await page.goto(base+'/julia/#mode=mandel&c=-1,0&d=2&iter=400&vj=0,0,1.7,0&vm=-0.6,0,0.75');await page.reload();await page.waitForSelector('html[data-ready="true"]');
 assert.equal(await text('#fate'),'period 2');assert.equal(await text('#iter-value'),'400');assert.equal(await page.locator('[data-mode="mandel"]').getAttribute('aria-selected'),'true');assert.match(await text('#stage-detail'),/^×2$/);
 await page.goto(base+'/julia/#c=99,1&d=7');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.match(await text('#fate'),/period|bounded|escapes/);assert.match(await text('#stage-detail'),/^×/);
 // The top bar leads to the other topics.
 await page.locator('.menu summary',{hasText:'Theory'}).click();await page.locator('.topics a',{hasText:/^IFS$/}).click();await page.waitForFunction(()=>document.querySelector('h1')?.textContent==='Iterated function systems');
 await page.locator('.menu summary',{hasText:'Theory'}).click();await page.locator('.topics a',{hasText:'Julia & Mandelbrot'}).click();await page.waitForFunction(()=>document.querySelector('h1')?.textContent==='Julia and Mandelbrot sets');
 assert.deepEqual(errors,[]);
 console.log('PASS (Julia): scenes for all eight chapters, corner view, orbits and stepping through one, presets, backward-orbit chaos game, magnifying by λ at β and α, the dichotomy slider and its play button, picking c on the Mandelbrot set, choosing the multiplier of α, components and periods, the linked view at c = i, kept views, wheel only after a click, keyboard, exponent, typed c, export, pinning, phone layout, link restoration, topic navigation, and runtime errors.');
} finally {await browser.close();}
