// Fractals with data: six exhibits. Each has its text in sections/<key>.html, its figure in
// fig-<key>.mjs and its mathematics in engine-<key>.mjs. The code of a figure is loaded when the
// figure first comes near the screen.
import {$$, trackReading} from '../book.mjs';
import {exhibit, playable} from '../exhibit.mjs';

export const KEYS = ['search', 'attractor', 'roughness', 'spectrum', 'interpolate', 'subdivide'];

for (const key of KEYS) exhibit(`#fig-${key}`, async el => {
  const {build} = await import(`./fig-${key}.mjs`);
  await build(el);
  playable(el);                    // sliders marked data-play get a button that runs them through their range
  el.dataset.built = 'true';
});
trackReading($$('.atlas .opening, .atlas .chapter'));
document.documentElement.dataset.ready = 'true';
