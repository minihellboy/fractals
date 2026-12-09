// Browser checks for the topic "Noise and chance".
//   node tests/browser-noise.mjs           every chapter on the page /noise/
//   node tests/browser-noise.mjs colors    one chapter on the development page /noise/dev.html?x=colors
import {runArticle} from './article-harness.mjs';
await runArticle({topic: 'noise', title: 'Noise and chance', menu: 'Noise and chance', keys: ['colors', 'clocks', 'hurst', 'ruin', 'arcsine', 'zeros', 'levy', 'petersburg', 'sandpile'], only: process.argv[2]});
