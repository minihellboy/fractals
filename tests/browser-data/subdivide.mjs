// Browser checks for the exhibit "Smooth curves from the same maps". Run by tests/browser-data.mjs.
import {record} from '../../memory-lab/data/engine-subdivide.mjs';
export async function check({page, assert, text, number, pause, until, visit, ink}) {
  const figure = page.locator('#fig-subdivide'), canvas = page.locator('#subdivide-canvas'), steps = page.locator('#subdivide-steps'), w = page.locator('#subdivide-w');
  const scheme = kind => page.locator(`#fig-subdivide [data-scheme="${kind}"]`), maps = page.locator('#subdivide-maps'), play = k => page.locator('#fig-subdivide .play-button').nth(k);
  // the number of pixels of the canvas that have about the given colour
  const pixels = ([r, g, b]) => canvas.evaluate((c, [r, g, b]) => { const d = c.getContext('2d').getImageData(0, 0, c.width, c.height).data; let n = 0; for (let i = 0; i < d.length; i += 4) if (Math.abs(d[i] - r) < 24 && Math.abs(d[i + 1] - g) < 24 && Math.abs(d[i + 2] - b) < 24) n++; return n; }, [r, g, b]);
  const BLUE = [49, 94, 180], OCHRE = [161, 76, 35];
  // the last number of the reading "7 × 16 = 112"
  const points = async () => Number((await text('#subdivide-points')).replace(/,/g, '').match(/= (\d+)$/)[1]);
  // The control polygon of the figure at its start, and the place of a point of the unit square on the screen.
  const START = [[.2, .51], [.3, .22], [.52, .33], [.74, .21], [.81, .5], [.64, .72], [.35, .73]];
  const screen = async ([x, y]) => { const b = await canvas.boundingBox(); return [b.x + x * b.width, b.y + y * b.height]; };

  // 1. The start: corner cutting, 4 steps. The readings are those of the Node test for this polygon.
  await visit('#subdivide');
  assert.equal(await scheme('corner').getAttribute('aria-pressed'), 'true'); assert.equal(await scheme('four').getAttribute('aria-pressed'), 'false'); assert.equal(await maps.getAttribute('aria-pressed'), 'false');
  assert.equal(await text('#subdivide-steps-value'), '4 of 7'); assert.equal(await text('#subdivide-points'), '7 × 16 = 112');
  assert.equal(await text('#subdivide-turn'), '9.39°'); assert.equal(await text('#subdivide-ratio'), '× 0.9986');
  assert.ok(Math.abs(await number('#subdivide-box') - 1) < .04); assert.match(await text('#subdivide-theorem'), /^continuous: arcs of parabolas$/);
  assert.ok(await page.locator('#subdivide-w-row').isHidden(), 'corner cutting has no parameter');
  assert.ok(await ink('#subdivide-canvas') > 1500, 'the polygon is drawn'); assert.ok(await pixels(BLUE) > 800, 'the polygon is blue'); assert.equal(await pixels(OCHRE), 0);
  assert.equal(await page.locator('#subdivide-plot circle').count(), 13, 'the plot has one dot for each step from 0 to 12');

  // 2. The slider for the steps. Corner cutting halves the largest turn in the long run. The play button runs to the last step.
  await steps.fill('0'); assert.equal(await text('#subdivide-points'), '7 × 1 = 7'); assert.equal(await text('#subdivide-turn'), '105.0°'); assert.equal(await text('#subdivide-ratio'), 'no step yet');
  const coarse = await ink('#subdivide-canvas');
  await steps.fill('6'); const six = await number('#subdivide-turn'); assert.equal(await points(), 448); assert.notEqual(await ink('#subdivide-canvas'), coarse, 'the picture changes with the step');
  await play(0).click(); assert.equal(await text('#subdivide-steps-value'), '7 of 7'); assert.equal(await points(), 896);
  const seven = await number('#subdivide-turn'); assert.ok(Math.abs(seven / six - .5) < .02, `the turn goes from ${six}° to ${seven}°`);
  assert.ok(Math.abs(await number('#subdivide-ratio') - 1) < 1e-4);

  // 3. Four points with w = 1/16: smooth. The old points stay, so the polygon is never shorter than before.
  await scheme('four').click(); assert.equal(await scheme('four').getAttribute('aria-pressed'), 'true'); assert.equal(await scheme('corner').getAttribute('aria-pressed'), 'false');
  assert.ok(await page.locator('#subdivide-w-row').isVisible()); assert.equal(await text('#subdivide-w-value'), '0.0625 = 1/16');
  assert.match(await text('#subdivide-theorem'), /^continuous, for every polygon$/);
  const smooth = await number('#subdivide-turn'); assert.ok(smooth > 5 && smooth < 6, `w = 1/16, step 7: ${smooth}°`); assert.ok(await number('#subdivide-ratio') >= 1); assert.ok(Math.abs(await number('#subdivide-box') - 1) < .04);

  // 4. The slider for w. The readings after 7 steps do not show where the smooth range ends, and the text says so.
  await w.fill('0.15'); assert.equal(await text('#subdivide-w-value'), '0.1500'); assert.match(await text('#subdivide-theorem'), /^continuous, for every polygon$/); assert.ok(Math.abs(await number('#subdivide-turn') - 31.7) < .2);
  await w.fill('0.19'); assert.match(await text('#subdivide-theorem'), /^continuous, for every polygon$/); assert.ok(Math.abs(await number('#subdivide-turn') - 105.9) < .2);
  await w.fill('0.195'); assert.match(await text('#subdivide-theorem'), /^not continuous for some polygons$/); assert.ok(Math.abs(await number('#subdivide-turn') - 118.3) < .2);
  await w.fill('0'); assert.match(await text('#subdivide-theorem'), /^not continuous: the corners stay$/); assert.equal(await text('#subdivide-turn'), '105.0°'); assert.equal(await text('#subdivide-ratio'), '× 1.0000');
  const still = await ink('#subdivide-canvas');
  // the play button of w runs to the largest w: a rough curve that grows by 14% at step 7
  await play(1).click(); assert.equal(await text('#subdivide-w-value'), '0.3000'); assert.match(await text('#subdivide-theorem'), /^not continuous for some polygons$/);
  assert.ok(Math.abs(await number('#subdivide-ratio') - 1.1435) < 2e-4); assert.ok(await number('#subdivide-turn') > 160);
  const slope = await number('#subdivide-box'); assert.ok(slope > 1.12 && slope < 1.3, `box-counting slope ${slope} at w = 0.3`);
  assert.ok(await ink('#subdivide-canvas') > 1.5 * still, 'the rough curve covers more of the picture');
  assert.equal(await figure.getAttribute('data-view'), '0.500');

  // 5. The two maps of the four-point scheme: one piece in two colours, and the picture is not enlarged.
  await maps.click(); assert.equal(await maps.getAttribute('aria-pressed'), 'true');
  assert.match(await text('#subdivide-note'), /six filled control points/); assert.match(await text('#subdivide-note'), /not maps of the plane/);
  assert.ok(await pixels(BLUE) > 150 && await pixels(OCHRE) > 150, 'the two halves of the piece have two colours'); assert.equal(await figure.getAttribute('data-view'), '0.500');

  // 6. The two maps of corner cutting: maps of the plane. The picture is enlarged around A, B and C.
  await scheme('corner').click(); await steps.fill('4');
  assert.ok(Number(await figure.getAttribute('data-view')) < .3, 'the picture is enlarged'); assert.match(await text('#subdivide-note'), /affine maps of the plane/); assert.match(await text('#subdivide-note'), /16 compositions of 4 maps/);
  assert.ok(await pixels(BLUE) > 150 && await pixels(OCHRE) > 150);
  await steps.fill('1'); assert.match(await text('#subdivide-note'), /under the two maps\.$/);

  // 7. The keyboard. The space bar selects the next point, and the arrow keys move it.
  await canvas.focus(); assert.equal(await figure.getAttribute('data-selected'), '1');
  await page.keyboard.press('Space'); assert.equal(await figure.getAttribute('data-selected'), '2'); await page.keyboard.press('Shift+Space'); assert.equal(await figure.getAttribute('data-selected'), '1');
  // With Shift an arrow key moves the point by 0.05: B goes from (0.30, 0.22) to (0.30, 0.17). The readings are those of the engine for the new polygon.
  const lifted = START.map(p => [...p]); lifted[1] = [.3, .22 - .05]; const expected = record(lifted, {kind: 'corner'}, 1)[1];
  await page.keyboard.press('Shift+ArrowUp'); assert.equal(await text('#subdivide-ratio'), `× ${expected.ratio.toFixed(4)}`); assert.equal(await text('#subdivide-turn'), `${expected.turn.toFixed(1)}°`);
  assert.notEqual(expected.ratio.toFixed(4), record(START, {kind: 'corner'}, 1)[1].ratio.toFixed(4));
  await page.keyboard.press('Shift+ArrowDown'); assert.equal(await text('#subdivide-ratio'), `× ${record(START, {kind: 'corner'}, 1)[1].ratio.toFixed(4)}`);
  await steps.fill('0'); await canvas.focus();
  // Where the method fails: move B to (0.36, 0.42), which is on the line through A and C. No affine maps of the plane exist then.
  for (let k = 0; k < 6; k++) await page.keyboard.press('ArrowRight'); for (let k = 0; k < 20; k++) await page.keyboard.press('ArrowDown');
  assert.match(await text('#subdivide-note'), /lie on one line/); assert.equal(await text('#subdivide-steps-value'), '0 of 7', 'the keys went to the picture, not to the slider');
  await page.keyboard.press('ArrowUp'); assert.match(await text('#subdivide-note'), /affine maps of the plane/);

  // 8. Reset, and drag a point with the pointer in the whole picture.
  await page.locator('#subdivide-reset').click(); assert.equal(await text('#subdivide-turn'), '105.0°');
  await maps.click(); assert.equal(await maps.getAttribute('aria-pressed'), 'false'); assert.equal(await figure.getAttribute('data-view'), '0.500'); assert.match(await text('#subdivide-note'), /not shown/);
  const [x0, y0] = await screen(START[4]), [x1, y1] = await screen([.6, .45]);
  await page.mouse.move(x0, y0); await page.mouse.down(); await page.mouse.move((x0 + x1) / 2, (y0 + y1) / 2); await page.mouse.move(x1, y1); await page.mouse.up();
  assert.equal(await figure.getAttribute('data-selected'), '4', 'the dragged point is the selected point');
  // The polygon now has a point that is pushed in: its largest turn is at the two neighbours of this point.
  const dragged = await number('#subdivide-turn'); assert.ok(Math.abs(dragged - 148.9) < 4, `largest turn after the drag: ${dragged}°`);
  assert.equal(await text('#subdivide-points'), '7 × 1 = 7');
  // a press on the empty paper moves nothing
  const [ex, ey] = await screen([.5, .93]); await page.mouse.move(ex, ey); await page.mouse.down(); await page.mouse.move(ex + 40, ey - 30); await page.mouse.up();
  assert.equal(await number('#subdivide-turn'), dragged);
  await page.locator('#subdivide-reset').click(); assert.equal(await text('#subdivide-turn'), '105.0°'); await steps.fill('4'); assert.equal(await text('#subdivide-turn'), '9.39°');
}
