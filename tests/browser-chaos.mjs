// Browser checks for the topic "Chaos from one rule".
//   node tests/browser-chaos.mjs            every chapter on the page /chaos/
//   node tests/browser-chaos.mjs cobweb     one chapter on the development page /chaos/dev.html?x=cobweb
import {runArticle} from './article-harness.mjs';
await runArticle({topic: 'chaos', title: 'Chaos from one rule', menu: 'Chaos', keys: ['cobweb', 'cascade', 'lyapunov', 'rotation', 'fold', 'finite'], only: process.argv[2]});
