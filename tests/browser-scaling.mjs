// Browser checks for the topic "Scaling laws".
//   node tests/browser-scaling.mjs          every chapter on the page /scaling/
//   node tests/browser-scaling.mjs hall     one chapter on the development page /scaling/dev.html?x=hall
import {runArticle} from './article-harness.mjs';
await runArticle({topic: 'scaling', title: 'Scaling laws', menu: 'Scaling laws', keys: ['hall', 'symmetry', 'trial', 'benford', 'kepler', 'collapse', 'zipf', 'branch', 'rough'], only: process.argv[2]});
