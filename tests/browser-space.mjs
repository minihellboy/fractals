import {chromium} from 'playwright';
import assert from 'node:assert/strict';
import {mkdir} from 'node:fs/promises';
const base=process.env.LAB_URL||'http://127.0.0.1:8765';
// Headless Chrome draws WebGL with its software renderer (SwiftShader); no extra flag is needed.
const launch=(extra=[])=>chromium.launch({executablePath:process.env.CHROME_PATH||'/usr/bin/google-chrome',headless:true,args:['--no-sandbox',...extra]});
const browser=await launch();
const page=await browser.newPage({viewport:{width:1440,height:1100},deviceScaleFactor:1,reducedMotion:'reduce'});
const errors=[];page.on('pageerror',e=>errors.push(e.message));page.on('console',m=>{if(m.type()==='error')errors.push(m.text());});
const text=sel=>page.locator(sel).textContent();
const until=(sel,value)=>page.waitForFunction(([s,v])=>document.querySelector(s).textContent.includes(v),[sel,value]);
// Read a passage: bring it to the top of the reading column and wait for the plate to show its scene.
const read=async(sel,where,value)=>{await page.evaluate(s=>document.querySelector(s).scrollIntoView({block:'start'}),sel);if(where)await until(where,value);else await page.waitForTimeout(500);await page.waitForTimeout(350);};
const overflow=()=>page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth+1);
// What is on the plate: the share of pixels that are not paper, and the share that are the ochre of a picked piece,
// inside a centred window covering `part` of the picture's width.
const picture=(part=1)=>page.evaluate(async part=>{
 await new Promise(r=>requestAnimationFrame(()=>requestAnimationFrame(r)));
 const gl=document.querySelector('#fractal'),c=document.createElement('canvas');c.width=gl.width;c.height=gl.height;const g=c.getContext('2d');g.drawImage(gl,0,0);
 const side=Math.round(gl.width*part),from=Math.round((gl.width-side)/2),d=g.getImageData(from,from,side,side).data;let ink=0,ochre=0;const tones=new Float64Array(24*24);
 for(let i=0;i<d.length;i+=4){const x=(i/4)%side,y=Math.floor(i/4/side);tones[Math.floor(y*24/side)*24+Math.floor(x*24/side)]+=d[i]+d[i+1]+d[i+2];if(Math.abs(d[i]-255)+Math.abs(d[i+1]-254)+Math.abs(d[i+2]-250)>30)ink++;if(d[i]>140&&d[i]>d[i+2]+50&&d[i+1]<140)ochre++;}
 const centre=g.getImageData(gl.width>>1,gl.height>>1,1,1).data;
 return {ink:ink/(side*side),ochre:ochre/(side*side),tones:[...tones].map(t=>t/(side*side/576)),centreIsPaper:Math.abs(centre[0]-255)+Math.abs(centre[1]-254)+Math.abs(centre[2]-250)<12,size:gl.width};
},part);
// How far apart two pictures are: the mean difference of their tones on a 24 × 24 grid (0 to 765).
const apart=(a,b)=>a.tones.reduce((sum,t,i)=>sum+Math.abs(t-b.tones[i]),0)/a.tones.length;
const act=(scope,part)=>page.locator(`${scope} [data-do*='${part}']`).first();
await mkdir('artifacts',{recursive:true});
try {
 await page.goto(base+'/space');await page.waitForSelector('html[data-ready="true"]');await page.evaluate(()=>document.fonts.ready);
 assert.match(page.url(),/\/space\/#/);assert.equal(await text('h1'),'Fractals in space');
 assert.equal(await page.locator('.topics a[aria-current="page"]').textContent(),'In space');
 assert.equal(await text('#stage-title'),'Menger sponge');assert.equal(await text('#dimension'),'2.7268');
 assert.equal(await page.locator('[data-mode="solid"]').getAttribute('aria-selected'),'true');
 assert.ok(await page.evaluate(()=>!!document.querySelector('#fractal').getContext('webgl')),'WebGL should be available in this browser');
 const hero=await picture();assert.ok(hero.ink>.25&&hero.ink<.8,`the solid sponge should be on the plate, got ${hero.ink}`);
 await page.screenshot({path:'artifacts/space-desktop.png'});
 // The tetrahedron: a system in space, with addresses that pick out its pieces.
 await read('#theorem','#stage-title','Sierpiński tetrahedron');assert.equal(await text('#dimension'),'2.0000');assert.equal(await text('#r-maps'),'4');assert.equal(await text('#r-volume'),'0.5');assert.equal(await text('#r-dimension'),'2.0000');
 assert.equal(await page.locator('[data-mode="points"]').getAttribute('aria-selected'),'true');
 // With the pieces in one ink, a picked piece is the only ochre on the plate.
 await page.locator('#show-colour').uncheck();assert.equal((await picture()).ochre,0);
 await page.locator('#theorem .addr[data-addr="13"]').hover();assert.match(await text('#address-label'),/13 · T₁ ∘ T₃/);assert.match(await text('#address-reason'),/Apply T₃, then T₁/);
 const picked=await picture();assert.ok(picked.ochre>.002&&picked.ochre<.05,`piece 13 should be printed in ochre, got ${picked.ochre}`);
 await page.locator('#theorem .addr[data-addr="1"]').hover();assert.ok((await picture()).ochre>3*picked.ochre,'piece 1 is four times piece 13');
 await page.locator('h2').first().hover();assert.equal((await picture()).ochre,0);
 // Along a cube axis its shadow is a filled square; a few degrees away it is not.
 await read('#shadow','#address-label','turned -90°, raised 90°');assert.match(await text('#address-label'),/Parallel rays/);assert.ok(await page.locator('#show-ortho').isChecked());
 const square=await picture(.7);assert.ok(square.ink>.995,`the shadow should cover the square, covered ${square.ink}`);
 await act('#shadow','"yaw":-82').click();await until('#address-label','turned -82°, raised 80°');
 const tilted=await picture(.6);assert.ok(tilted.ink<.97,`the tilted shadow should show gaps, covered ${tilted.ink}`);
 await act('#shadow','"view":"top"').click();await until('#address-label','raised 90°');assert.ok((await picture(.7)).ink>.995);
 // The tilt slider leaves the axis by degrees; its play button runs it (at once, where motion is reduced).
 assert.equal(await text('#tilt-value'),'0.0°');assert.equal(await page.locator('.play-button').count(),4);
 await page.locator('#tilt').fill('10');await until('#address-label','turned -86°, raised 80°');assert.equal(await text('#tilt-value'),'10.0°');const half=await picture(.6);assert.ok(half.ink<.97,`ten degrees off the axis the shadow should show gaps, covered ${half.ink}`);
 await page.locator('#shadow .play-button').click();await until('#address-label','turned -82°, raised 70°');assert.equal(await text('#tilt-value'),'20.0°');assert.ok((await picture(.6)).ink<.97);
 await page.locator('#tilt').fill('0');await until('#address-label','raised 90°');assert.ok((await picture(.7)).ink>.995);
 await page.locator('[data-view="home"]').click();assert.equal(await text('#tilt-value'),'another view');await act('#shadow','"view":"top"').click();await until('#address-label','raised 90°');
 // The sponge, stage by stage, and its star-pierced section.
 await read('#menger','#stage-title','Menger sponge');assert.match(await text('#amount-value'),/n = 3/);assert.equal(await page.locator('#sponge-table tbody tr').count(),7);
 assert.match(await page.locator('#sponge-table tbody tr').nth(2).textContent(),/400.*0\.5487.*13\.04/);
 const stage3=await picture();await act('#menger','"levels":1').click();assert.match(await text('#amount-value'),/n = 1/);await page.waitForTimeout(400);const stage1=await picture();assert.ok(apart(stage1,stage3)>4,`stage 1 and stage 3 should be different pictures, apart ${apart(stage1,stage3)}`);
 await act('#menger','"points"').click();assert.equal(await page.locator('[data-mode="points"]').getAttribute('aria-selected'),'true');assert.equal(await text('#stage-detail'),'600,000 points');
 await read('#menger .step + .step','#address-label','turned 45°, raised 35°');assert.ok(await page.locator('#show-cut').isChecked());assert.ok(await page.locator('#cut-row').isVisible());assert.match(await text('#amount-value'),/n = 4/);
 const cut=await picture();assert.ok(cut.ink>.3&&cut.ink<.8,`the cut sponge should be on the plate, got ${cut.ink}`);
 await page.locator('#cut-at').fill('0.4');assert.match(await text('#cut-value'),/\+0\.40 from the centre/);await page.waitForTimeout(500);const moved=await picture();assert.ok(apart(moved,cut)>4,'moving the cut changes the section');
 await page.locator('#cut-row .play-button').click();assert.match(await text('#cut-value'),/\+0\.80 from the centre/);await page.locator('#cut-at').fill('0');
 // Moran in space.
 await read('#moran','#stage-title','Octahedron flake');assert.equal(await text('#dimension'),'2.5850');assert.equal(await page.locator('#dimension-table tbody tr').count(),7);
 await page.locator('[data-load="pyramid"]').click();assert.equal(await text('#dimension'),'2.3219');assert.match(await text('#dimension-note'),/log 5 \/ log 2/);
 await page.locator('[data-load="cross"]').click();assert.equal(await text('#dimension'),'1.7712');
 await act('#moran','0.3535').click();assert.equal(await text('#dimension'),'2.0000');assert.match(await text('#stage-title'),/Eight corner maps, r = 0\.354/);assert.match(await text('#corner-verdict'),/dimension of a surface/);
 await page.locator('#corner-ratio').fill('0.4');assert.equal(await text('#corner-s'),(Math.log(8)/Math.log(2.5)).toFixed(4));assert.equal(await text('#dimension'),(Math.log(8)/Math.log(2.5)).toFixed(4));assert.ok(await page.locator('[data-mode="solid"]').isDisabled());
 await page.locator('#moran .play-button').click();assert.equal(await text('#stage-title'),'The cube');assert.equal(await text('#corner-s'),'3.0000');assert.match(await text('#corner-verdict'),/fill the cube/);await page.locator('#corner-ratio').fill('0.4');
 await act('#moran','"ratio":0.5').click();assert.equal(await text('#stage-title'),'The cube');assert.equal(await text('#dimension'),'3.0000');assert.equal(await text('#stat-volume'),'1');
 // Exceptional shadows: daylight through the sponge along a face axis.
 await read('#marstrand','#stage-title','Sierpiński tetrahedron');const generic=await picture(.5);
 await act('#marstrand','"menger"').click();await until('#address-label','turned -90°, raised 0°');assert.equal(await page.locator('[data-mode="solid"]').getAttribute('aria-selected'),'true');
 const carpet=await picture(.8);assert.ok(carpet.centreIsPaper,'daylight should pass through the middle of the sponge');assert.ok(carpet.ink>.5&&carpet.ink<.95);
 await act('#marstrand','"view":"top"').click();await until('#stage-title','Sierpiński tetrahedron');await until('#address-label','raised 90°');assert.ok((await picture(.7)).ink>.995);assert.ok(generic.ink<.99);
 // Along an edge the shadow is a gasket; from a corner and along (2, 1, 0) it is solid again, with holes.
 await act('#marstrand','"yaw":45').click();await until('#address-label','turned 45°, raised 0°');const gasket=await picture(.8);assert.ok(gasket.ink>.05&&gasket.ink<.25,`along an edge the shadow should be a thin gasket, covered ${gasket.ink}`);
 await act('#marstrand','"view":"diagonal"').click();await until('#address-label','turned 45°, raised 35°');const corner=await picture(.4);assert.ok(corner.ink>.6&&corner.ink>3*gasket.ink,`seen from a corner the shadow should be mostly solid, covered ${corner.ink}`);
 await act('#marstrand','26.565').click();await until('#address-label','turned 27°, raised 0°');const slanted=await picture(.3);assert.ok(slanted.ink>.35&&slanted.ink>2*gasket.ink,`along (2, 1, 0) the shadow should be mostly solid, covered ${slanted.ink}`);
 // Sphere tracing and the folded distance estimate.
 await read('#solid','#stage-title','Menger sponge');assert.equal(await page.locator('[data-mode="solid"]').getAttribute('aria-selected'),'true');assert.match(await text('.code'),/p = abs\(p\)/);
 await act('#solid','"levels":2').click();assert.match(await text('#amount-value'),/n = 2/);
 await act('#solid','"tetra"').click();assert.equal(await text('#stage-title'),'Sierpiński tetrahedron');assert.equal(await page.locator('[data-mode="solid"]').getAttribute('aria-selected'),'true');const solidTetra=await picture();assert.ok(solidTetra.ink>.05&&solidTetra.ink<.5);
 // The Mandelbulb is not an IFS: no points, no dimension.
 await read('#bulb','#stage-title','Mandelbulb');assert.equal(await text('#dimension'),'—');assert.ok(await page.locator('[data-mode="points"]').isDisabled());assert.ok(await page.locator('#power-row').isVisible());assert.equal(await text('#maps-kind'),'not an IFS');
 const bulb8=await picture();assert.ok(bulb8.ink>.1&&bulb8.ink<.6);
 await act('#bulb','"power":4').click();assert.equal(await text('#power-value'),'n = 4');await page.waitForTimeout(400);assert.ok(apart(await picture(),bulb8)>4,'power 4 and power 8 are different pictures');
 await page.locator('#power').fill('6.5');assert.equal(await text('#power-value'),'n = 6.5');
 await page.locator('#power-row .play-button').click();assert.equal(await text('#power-value'),'n = 12');await page.locator('#power').fill('8');
 // Quaternion Julia in 4D: slice slider and preset.
 await page.locator('#bulb [data-do*=\'"quat"\']').first().click();
 assert.equal(await text('#stage-title'),'Quaternion Julia');assert.ok(await page.locator('#slice-row').isVisible());assert.equal(await text('#slice-value'),'w = +0.00');
 const quat0=await picture();assert.ok(quat0.ink>.05&&quat0.ink<.8,`quaternion Julia should render on plate, got ${quat0.ink}`);
 await page.locator('#slice').fill('0.28');assert.equal(await text('#slice-value'),'w = +0.28');await page.waitForTimeout(350);assert.ok(apart(await picture(),quat0)>2,'shifting 4D w-slice changes the 3D cross-section');
 // The lab keeps its system through a detour into the text; pinned, the plate ignores the text.
 await read('#lab');assert.equal(await page.locator('#presets .preset').count(),10);
 await page.locator('[data-preset="tree"]').click();assert.equal(await text('#stage-title'),'A tree');assert.equal(await text('#dimension'),'—');assert.equal(await text('#maps-kind'),'affine');assert.ok(await page.locator('[data-mode="solid"]').isDisabled());assert.ok((await picture()).ink>.03);
 await page.locator('[data-preset="octa"]').click();assert.equal(await text('#dimension'),'2.5850');
 await read('#theorem','#stage-title','Sierpiński tetrahedron');await read('#lab','#stage-title','Octahedron flake');
 await page.locator('#follow').click();await read('#bulb');assert.equal(await text('#stage-title'),'Octahedron flake');
 // Turning: a drag turns the figure and leaves the page where it was; the wheel belongs to the page unless Ctrl is held.
 const box=await page.locator('#fractal').boundingBox(),before=await text('#address-label'),scrollBefore=await page.evaluate(()=>scrollY);
 await page.mouse.move(box.x+box.width/2,box.y+box.height/2);await page.mouse.down();await page.mouse.move(box.x+box.width/2+90,box.y+box.height/2+30,{steps:6});await page.mouse.up();
 assert.notEqual(await text('#address-label'),before);assert.equal(await page.evaluate(()=>scrollY),scrollBefore);
 const zoomOf=()=>page.evaluate(()=>Number(new URLSearchParams(location.hash.slice(1)).get('zoom')));
 const zoom=await zoomOf();await page.keyboard.down('Control');await page.mouse.wheel(0,-240);await page.keyboard.up('Control');await page.waitForTimeout(250);assert.ok(await zoomOf()>zoom,'Ctrl + wheel zooms');assert.equal(await page.evaluate(()=>scrollY),scrollBefore);
 await page.mouse.wheel(0,-300);await page.waitForTimeout(250);assert.ok(await page.evaluate(()=>scrollY)<scrollBefore,'a plain wheel over the figure scrolls the page');
 await page.locator('#fractal').focus();const turned=await text('#address-label');await page.keyboard.press('ArrowLeft');assert.notEqual(await text('#address-label'),turned);
 await page.locator('[data-view="diagonal"]').click();await until('#address-label','turned 45°, raised 35°');await page.locator('#zoom-in').click();await page.waitForTimeout(200);assert.ok(await zoomOf()>1.3);
 await page.locator('#show-colour').check();assert.equal(await page.locator('#maps-chips .map-chip').count(),6);await page.locator('#amount').fill('1');assert.equal(await text('#amount-value'),'50,000');
 await page.locator('[data-preset="menger"]').click();await page.locator('[data-mode="points"]').focus();await page.keyboard.press('ArrowRight');assert.equal(await page.locator('[data-mode="solid"]').getAttribute('aria-selected'),'true');
 const download=page.waitForEvent('download');await page.locator('#export').click();assert.match((await download).suggestedFilename(),/^space-menger-solid\.png$/);
 await page.locator('#reset').click();await page.locator('#follow').click();
 // Phone: the figure rides above the text, a touch on it cannot scroll the page, and nothing overflows.
 await page.setViewportSize({width:390,height:844});await page.evaluate(()=>window.scrollTo(0,0));await page.waitForTimeout(500);
 assert.ok(await overflow(),'Phone page overflows horizontally');
 await read('#moran','#stage-title','Octahedron flake');assert.ok(await overflow(),'A table widens the page');
 assert.ok(await page.locator('#fractal').evaluate(c=>{const r=c.getBoundingClientRect();return r.top>=0&&r.bottom<innerHeight*.7;}),'The figure should stay pinned above the text on a phone');
 assert.equal(await page.locator('#fractal').evaluate(c=>getComputedStyle(c).touchAction),'none');
 assert.ok(await page.locator('.view-row').isHidden());await page.locator('#plate-more').click();assert.ok(await page.locator('.view-row').isVisible());await page.locator('#plate-more').click();
 assert.ok((await picture()).ink>.05);await page.screenshot({path:'artifacts/space-mobile.png'});
 for(const width of [320,768,1024]){await page.setViewportSize({width,height:780});await page.waitForTimeout(200);assert.ok(await overflow(),`${width}px viewport overflows`);}
 // A link that carries a view opens on that view; nonsense in a link is ignored.
 await page.setViewportSize({width:1440,height:1100});
 await page.goto(base+'/space/#sys=octa&mode=points&points=100000&yaw=10&pitch=20&zoom=2&ortho=1&colour=1');await page.reload();await page.waitForSelector('html[data-ready="true"]');
 assert.equal(await text('#stage-title'),'Octahedron flake');assert.equal(await text('#amount-value'),'100,000');assert.ok(await page.locator('#show-ortho').isChecked());assert.match(await text('#address-label'),/Parallel rays · turned 10°, raised 20°/);
 await page.goto(base+'/space/#sys=dust&r=0.42&mode=points');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.match(await text('#stage-title'),/Eight corner maps, r = 0\.420/);
 await page.goto(base+'/space/#sys=nonsense&points=1e99&mode=x');await page.reload();await page.waitForSelector('html[data-ready="true"]');assert.match(await text('#dimension'),/^\d\.\d{4}$/);
 await page.locator('.menu summary',{hasText:'Theory'}).click();await page.locator('.topics a',{hasText:/^IFS$/}).click();await page.waitForFunction(()=>document.querySelector('h1')?.textContent==='Iterated function systems');
 assert.deepEqual(errors,[]);
 // With motion allowed, the first chapter turns slowly on its own and stops for good at the first touch.
 const moving=await browser.newPage({viewport:{width:1280,height:900}});const movingErrors=[];moving.on('pageerror',e=>movingErrors.push(e.message));
 await moving.goto(base+'/space/');await moving.waitForSelector('html[data-ready="true"]');
 await moving.evaluate(()=>document.querySelector('#theorem').scrollIntoView({block:'start'}));await moving.waitForFunction(()=>document.querySelector('#stage-title').textContent.includes('tetrahedron'));
 assert.ok(await moving.locator('#show-spin').isChecked());assert.match(await moving.locator('#address-label').textContent(),/turning slowly/);
 const frame=()=>moving.evaluate(()=>document.querySelector('#fractal').toDataURL().length+document.querySelector('#fractal').toDataURL().slice(-400));
 const first=await frame();await moving.waitForTimeout(700);assert.notEqual(await frame(),first,'the figure should be turning');
 const spot=await moving.locator('#fractal').boundingBox();await moving.mouse.click(spot.x+spot.width/2,spot.y+spot.height/2);
 assert.ok(!await moving.locator('#show-spin').isChecked());await moving.waitForTimeout(300);const still=await frame();await moving.waitForTimeout(500);assert.equal(await frame(),still,'a touch stops the turning');
 // A play button runs its slider and stops as soon as the reader touches the slider.
 await moving.evaluate(()=>document.querySelector('#moran').scrollIntoView({block:'start'}));await moving.waitForFunction(()=>document.querySelector('#stage-title').textContent.includes('Octahedron'));await moving.waitForTimeout(300);
 const ratioNow=()=>moving.locator('#corner-ratio').inputValue().then(Number),playing=()=>moving.locator('#moran .play-button').getAttribute('aria-pressed');
 await moving.locator('#moran .play-button').click();await moving.waitForTimeout(900);const running=await ratioNow();assert.ok(running>.335&&running<.5,`the ratio should be on its way, at ${running}`);assert.equal(await playing(),'true');assert.match(await moving.locator('#stage-title').textContent(),/Eight corner maps/);
 await moving.locator('#corner-ratio').press('ArrowLeft');assert.equal(await playing(),'false');const stopped=await ratioNow();await moving.waitForTimeout(500);assert.equal(await ratioNow(),stopped,'touching the slider stops the run');
 // A drag on the figure ends a run as well.
 await moving.locator('#moran .play-button').click();await moving.waitForTimeout(300);assert.equal(await playing(),'true');const place=await moving.locator('#fractal').boundingBox();await moving.mouse.click(place.x+place.width/2,place.y+place.height/2);assert.equal(await playing(),'false');
 assert.deepEqual(movingErrors,[]);await moving.close();
 // Without WebGL the page says so and everything else still works.
 const plain=await launch(['--disable-3d-apis']),bare=await plain.newPage({viewport:{width:1280,height:900}});const bareErrors=[];bare.on('pageerror',e=>bareErrors.push(e.message));
 try {
  await bare.goto(base+'/space/');await bare.waitForSelector('html[data-ready="true"]');
  assert.match(await bare.locator('.no-webgl').textContent(),/needs WebGL/);assert.equal(await bare.locator('#dimension').textContent(),'2.7268');assert.equal(await bare.locator('#dimension-table tbody tr').count(),7);
  await bare.locator('[data-load="tetra"]').click();assert.equal(await bare.locator('#dimension').textContent(),'2.0000');assert.deepEqual(bareErrors,[]);
 } finally {await plain.close();}
 console.log('PASS (In space): scenes for all eight chapters, picked pieces, the square shadow, its tilt slider and play button, sponge stages and the played cut, Moran table and played corner ratio, exceptional shadows of sponge, dust and tetrahedron (gasket along an edge, solid from a corner and along (2, 1, 0)), solid tetrahedron, Mandelbulb power and its play button, lab memory, pinning, drag/wheel/keyboard, slow turning, a play run that stops at a touch, export, phone layout, link restoration, no-WebGL fallback, and runtime errors.');
} finally {await browser.close();}
