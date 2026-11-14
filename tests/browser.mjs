import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox']});
const page=await browser.newPage({viewport:{width:1440,height:1100},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const text=sel=>page.locator(sel).textContent();
// Read a passage: bring it to the top of the reading column and wait for the plate to show its scene.
const read=async(sel,dimension)=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);if(dimension)await page.waitForFunction(v=>document.querySelector('#dimension').textContent===v,dimension);else await page.waitForTimeout(500);};
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/memory/');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 await page.screenshot({path:'artifacts/desktop.png',fullPage:true});
 assert.equal(await text('#dimension'),'1.9000');
 // The plate stays in view and follows the passage being read.
 await read('#addresses','2.0000');assert.equal(await text('#surviving'),'16');assert.match(await text('#progress-label'),/Every place has a name/);
 assert.ok(await page.locator('#fractal').evaluate(c=>{const r=c.getBoundingClientRect();return r.top>=0&&r.bottom<=innerHeight&&r.width>400;}),'The square is not fully in view beside the text');
 await read('#address-input');await page.waitForSelector('#address-step');
 await page.locator('#address-step').click();assert.equal(await text('#address-tape'),'3');await page.locator('#address-step').click();assert.equal(await text('#address-tape'),'23');await page.locator('#address-step').click();assert.equal(await text('#address-tape'),'123');
 await read('#forbidden','1.9000');assert.equal(await text('#surviving'),'15');
 await read('#transitions');await page.waitForFunction(()=>document.querySelector('#surviving').textContent==='40,545');
 // Mauldin and Williams: the measure is finite for one forbidden word, and infinite when two parts of the graph with the same growth are chained.
 await read('#counting');assert.equal(await text('#dimension'),'1.9000');assert.equal(await text('#measure'),'finite');
 await page.locator('[data-act="chain"]').click();assert.equal(await text('#dimension'),'1.0000');assert.equal(await text('#measure'),'infinite');assert.equal(await text('#surviving'),'2,304');assert.equal(await text('#stage-title'),'A row of lines');
 await page.locator('[data-act="unchain"]').click();assert.equal(await text('#dimension'),'1.9000');assert.equal(await text('#measure'),'finite');assert.equal(await text('#stage-title'),'One forbidden word');
 await page.locator('[data-act="chain"]').click();assert.equal(await text('#measure'),'infinite');
 // The text put these rules on the square, so the square still follows the text afterwards.
 assert.ok(await page.locator('#resume').isHidden());await read('#transitions','1.9000');assert.equal(await text('#measure'),'finite');
 await read('#memory','1.8833');assert.equal(await text('#stage-title'),'A longer memory');
 await read('#rome','1.7507');assert.match(await text('#mode-controls'),/8 composite maps/);
 // Moran's equation for the eight composite maps gives the dimension of the counts again.
 assert.equal(await text('#rome-moran'),await text('#dimension'));
 await read('#chance','1.9000');assert.equal(await page.locator('[data-mode="chance"]').getAttribute('aria-selected'),'true');
 // One run, step by step: the token follows allowed arrows only, and the point's address is the list of maps, newest first.
 const ochre=()=>page.locator('#fractal').evaluate(c=>{const d=c.getContext('2d').getImageData(0,0,c.width,c.height).data;let n=0;for(let i=0;i<d.length;i+=4)if(d[i]===161&&d[i+1]===76&&d[i+2]===35)n++;return n;});
 assert.equal(await text('#walk-count'),'no step yet');assert.equal(await ochre(),0);
 await page.locator('#walk-step').click();assert.equal(await text('#walk-count'),'step 1');assert.equal(await page.locator('#walk-graph [data-at]').count(),1);assert.match(await text('#walk-tape'),/^[1-4]$/);assert.ok(await ochre()>100,'The newest point should be marked on the square');
 for(let k=0;k<5;k++)await page.locator('#walk-run').click();assert.equal(await text('#walk-count'),'step 201');
 const history=await page.locator('#walk').getAttribute('data-history');assert.equal(history.length,201);assert.ok(!history.includes('41'),'The forbidden word must never appear in the run');assert.ok(history.includes('14'));
 assert.equal(await text('#walk-tape'),history.slice(0,9)+'…');assert.equal(await page.locator('#walk-graph [data-step]').getAttribute('data-step'),history[1]+history[0]);assert.match(await text('#walk-text'),new RegExp(`^Map ${history[0]} is applied after map ${history[1]}\\.`));
 await page.locator('#walk-reset').click();assert.equal(await text('#walk-count'),'no step yet');assert.equal(await text('#walk-tape'),'∅');assert.equal(await ochre(),0);
 // The play button runs the weight of map 4 through its range. With reduced motion it goes to the far end at once.
 await page.locator('#mode-controls .play-button').click();assert.match(await text('#bias-value'),/^30×/);
 await page.locator('#bias').fill('18');assert.match(await text('#bias-value'),/18×/);await page.locator('#more-points').click();assert.match(await text('#sample-number'),/32,000/);
 // The lab leaves the square alone, and gives a built world back after a detour through the text.
 await read('#lab');assert.equal(await page.locator('[data-mode="geometry"]').getAttribute('aria-selected'),'true');
 await page.locator('#walk-step').click();assert.equal(await text('#walk-count'),'step 1');assert.equal(await page.locator('[data-mode="chance"]').getAttribute('aria-selected'),'true','A step shows the run on the square');
 await page.locator('[data-mode="geometry"]').click();
 await page.locator('[data-preset="no-repeat"]').click();assert.equal(await text('#dimension'),'1.5850');assert.equal(await text('#walk-count'),'no step yet','New rules start a new run');
 await page.locator('[data-preset="two-lines"]').click();assert.equal(await text('#dimension'),'1.0000');
 await page.locator('[data-preset="full"]').click();assert.equal(await text('#dimension'),'2.0000');
 await page.locator('#rule-input').fill('41');await page.locator('#rule-form button').click();assert.equal(await text('#dimension'),'1.9000');assert.equal(await text('#stage-title'),'Your own rules');
 await page.locator('#rule-input').fill('13');await page.locator('#rule-form button').click();const built=await text('#dimension');
 // Rules the reader built are never replaced by scrolling; the text's figure is one click away, and the lab gives the rules back.
 await read('#memory');assert.equal(await text('#dimension'),built);assert.ok(await page.locator('#resume').isVisible());
 await page.locator('#resume').click();assert.equal(await text('#dimension'),'1.8833');assert.ok(await page.locator('#resume').isHidden());
 await read('#rome','1.7507');await read('#lab',built);assert.equal(await text('#stage-title'),'Your own rules');
 // Pinned, the square ignores the text; every control still works on it.
 await page.locator('#follow').click();assert.equal(await page.locator('#follow').getAttribute('aria-pressed'),'false');
 await read('#addresses');assert.equal(await text('#dimension'),built);
 await page.locator('[data-preset="one-rule"]').click();
 const transition=page.getByRole('button',{name:'Transition 1 to 4, spatial 41: forbidden',exact:true});await transition.click();assert.equal(await text('#dimension'),'2.0000');
 await page.getByRole('button',{name:'Transition 1 to 4, spatial 41: allowed',exact:true}).click();assert.equal(await text('#dimension'),'1.9000');
 // Addresses printed in the text are places on the square, and answer to the current rules.
 const token=page.locator('#forbidden .addr[data-addr="141"]');await token.hover();assert.match(await text('#address-label'),/141 · forbidden/);assert.ok(await token.evaluate(e=>e.classList.contains('is-forbidden')));
 await page.locator('#fractal').hover({position:{x:5,y:5}});assert.match(await text('#address-label'),/^3{5}[1-4]{3} · /);
 await page.locator('#address-input').fill('41');await page.locator('#inspect-address').click();assert.match(await text('#address-label'),/41 · forbidden/);
 await page.locator('#address-input').fill('123');await page.locator('#inspect-address').click();assert.match(await text('#coordinate-reading'),/0.25000, 0.12500/);assert.match(await text('#temporal-reading'),/T₃ → T₂ → T₁/);
 // Colour by memory: cells in the same state hold the same picture.
 await page.locator('[data-mode="geometry"]').click();await page.locator('#transitions [data-act="tiles"]').click();assert.match(await text('#tile-key'),/copy of the whole/);
 assert.ok(await page.locator('#fractal').evaluate(c=>{const p=(x,y)=>[...c.getContext('2d').getImageData(x,y,1,1).data].join();return p(2,1021)!==p(1021,2)&&p(2,1021)===p(1021,1021);}),'Quadrant 4 should be coloured differently from the three copies of the whole');
 await page.locator('[data-tiles="0"]').click();assert.ok(await page.locator('#tile-key').isHidden());
 // The arrow keys move a marked cell across the square.
 await page.locator('#fractal').focus();await page.keyboard.press('ArrowRight');assert.equal(await text('#address-label'),'41111111 · forbidden');
 await page.keyboard.press('ArrowRight');assert.equal(await text('#address-label'),'41111112 · forbidden');
 await page.keyboard.press('ArrowLeft');await page.keyboard.press('ArrowLeft');assert.equal(await text('#address-label'),'32222222 · allowed');
 await page.keyboard.press('Shift+ArrowDown');assert.equal(await text('#address-label'),'14444222 · allowed');
 await page.keyboard.press('Escape');assert.equal(await text('#address-label'),'Every blue cell is an allowed address.');
 await page.locator('#depth').fill('2');assert.equal(await text('#surviving'),'15');await page.locator('#show-grid').check();await page.locator('#show-holes').check();
 await page.locator('#grow').click();await page.waitForTimeout(1800);assert.ok(Number(await page.locator('#depth').inputValue())>=2);await page.locator('#grow').click();
 const download=page.waitForEvent('download');await page.locator('#export').click();assert.match((await download).suggestedFilename(),/^memory-/);
 await page.locator('#reset').click();assert.equal(await text('#dimension'),'1.9000');
 await page.locator('#follow').click();await read('#transitions','1.9000');await page.locator('#transitions [data-act="tiles"]').click();await page.screenshot({path:'artifacts/desktop-final.png'});
 // Keyboard tabs and no horizontal overflow on narrow screens; the square rides above the text.
 await page.setViewportSize({width:390,height:844});await page.evaluate(()=>window.scrollTo(0,0));await page.waitForTimeout(300);
 assert.ok(await overflow(),'Mobile page overflows horizontally');
 await page.screenshot({path:'artifacts/mobile.png',fullPage:true});
 await read('#forbidden','1.9000');assert.ok(await page.locator('#fractal').evaluate(c=>{const r=c.getBoundingClientRect();return r.top>=0&&r.bottom<innerHeight*.7;}),'The square should stay pinned above the text on a phone');
 await page.locator('#plate-more').click();assert.ok(await page.locator('#depth').isVisible());await page.locator('#plate-more').click();assert.ok(await page.locator('#depth').isHidden());
 await page.locator('[data-mode="geometry"]').focus();await page.keyboard.press('ArrowRight');assert.equal(await page.locator('[data-mode="address"]').getAttribute('aria-selected'),'true');
 await page.screenshot({path:'artifacts/mobile-final.png'});
 // A link that carries rules opens on that world. Empty limit never produces NaN and is visible to users.
 await page.setViewportSize({width:1440,height:1100});
 await page.goto(base+'/memory/#rules=1,2,3,4&depth=8&mode=geometry');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.equal(await text('#dimension'),'∅');assert.equal(await text('#surviving'),'0');
 // Hidden-rule inference: absence is ambiguous; one example proves possibility.
 await page.goto(base+'/memory/#rules=41&depth=8&mode=geometry');
 assert.equal(await text('#evidence-pair'),'0');
 await page.locator('[data-answer="uncertain"]').click();assert.match(await text('#detective-feedback'),/Exactly/);
 await page.locator('#more-evidence').click();assert.equal(await text('#evidence-pair'),'1');
 await page.locator('[data-answer="possible"]').click();assert.match(await text('#detective-feedback'),/Exactly/);
 await page.locator('#reveal-generator').click();assert.match(await text('#generator-reveal'),/Rare, but allowed/);
 await page.locator('[data-stream="1"]').click();await page.locator('#more-evidence').click();assert.equal(await text('#evidence-pair'),'0');
 await page.locator('[data-answer="impossible"]').click();assert.match(await text('#detective-feedback'),/cannot prove/);
 // The Rome view says in plain words why the construction does not apply to other rules.
 await page.goto(base+'/memory/#rules=22,23,33&depth=6&mode=rome');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.match(await text('#mode-controls'),/Romes: 1 & 4/);
 await page.getByRole('button',{name:'Remove forbidden word 22',exact:true}).click();assert.match(await text('#mode-controls'),/A loop runs through nodes that are not Romes/);
 for(const rule of ['11','44']){await page.locator('#rule-input').fill(rule);await page.locator('#rule-form button').click();}assert.match(await text('#mode-controls'),/No node is a Rome here/);
 await page.locator('#rule-input').fill('144');await page.locator('#rule-form button').click();assert.match(await text('#mode-controls'),/exactly two symbols/);
 // The rendered local film actually loads and plays.
 await page.locator('video').scrollIntoViewIfNeeded();
 await page.waitForFunction(()=>document.querySelector('video').readyState>=2);
 const duration=await page.locator('video').evaluate(v=>v.duration);assert.ok(duration>90&&duration<110);
 await page.locator('video').evaluate(async v=>{v.muted=true;await v.play();});await page.waitForTimeout(350);
 assert.ok(await page.locator('video').evaluate(v=>v.currentTime>0));await page.locator('video').evaluate(v=>v.pause());
 for(const width of [320,768,1024]){await page.setViewportSize({width,height:780});await page.waitForTimeout(150);assert.ok(await overflow(),`${width}px viewport overflows`);}
 assert.deepEqual(errors,[]);
 console.log('PASS: the plate follows the text on desktop and phone, lab memory, pinning, presets, rule edits, transition edits, live address tokens, address reversal, memory colouring, a run stepped along the graph, the play button, cells reached with the arrow keys, the Rome maps against Moran\'s equation, growth, export, empty limit, keyboard tabs, hidden-stream inference, local film playback, and runtime errors.');
} finally {await browser.close();}
