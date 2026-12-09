// Browser checks for the topic "Zooming in".
//   node tests/browser-zoom.mjs                every chapter on the page /zoom/
//   node tests/browser-zoom.mjs two-scales     one chapter on /zoom/dev.html?x=two-scales
import {runArticle} from './article-harness.mjs';
await runArticle({
  topic: 'zoom',
  title: 'Zooming in',
  menu: 'Zooming in',
  keys: ['two-scales', 'sequence', 'tangents', 'carpets', 'spectrum', 'overlaps', 'bending', 'embedding', 'heisenberg'],
  only: process.argv[2]
});
