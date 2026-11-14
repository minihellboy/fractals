// How many columns can one horizontal line meet? The count behind the chapter "Open problems".
//
//   node scripts/fattest_slices.mjs [cos|tent] [a] [b] [depth] [spare]
//
// The function is f(x) = Σ aʲ φ(bʲ x) with the cosine or the tent as φ. It is sampled at b^depth
// points. A window is a column of level m, the mesh is the columns of level m + k. For each k the
// script prints the largest number of mesh columns in one window that one line meets:
//   all      over the windows of every level m
//   tall     over the windows whose mesh columns are at least as tall as the window is wide
//            (m + k ≤ m / α): the pairs that decide the Assouad dimension directly
//   whole    for the whole graph as the window (m = 0)
//   average  the mean over all heights of the number of columns that a line meets (m = 0)
// These are counts on samples. They are lower estimates of the numbers S_k of the text, not bounds.
// With depth 25 the script needs about 1 GB and half a minute.
import {windowGrowth, holderExponent} from '../memory-lab/open/engine.mjs';

const [wave = 'cos', a = '.7', b = '2', depth = '22', spare = '5'] = process.argv.slice(2);
const opt = {wave, a: Number(a), b: Number(b), depth: Number(depth), spare: Number(spare)};
const alpha = holderExponent(opt.a, opt.b), rows = windowGrowth(opt), byK = new Map();
for (const r of rows) {
  const k = r.n - r.m, e = byK.get(k) || {all: 0, tall: 0, whole: 0, mean: 0, m: 0};
  if (r.count > e.all) { e.all = r.count; e.m = r.m; }
  if (r.admissible && r.count > e.tall) e.tall = r.count;
  if (r.m === 0) { e.whole = r.count; e.mean = r.mean; }
  byK.set(k, e);
}
const log = v => Math.log(v) / Math.log(opt.b), cell = (v, w) => String(v).padStart(w);
console.log(`${wave === 'tent' ? 'Takagi' : 'Weierstrass'} function, a = ${opt.a}, b = ${opt.b}, ${opt.b}^${opt.depth} samples`);
console.log(`α = ${alpha.toFixed(4)}, average slice 1 − α = ${(1 - alpha).toFixed(4)}, box dimension ${(2 - alpha).toFixed(4)}`);
console.log('   k      all  (at m)     tall    whole  average    ratio   1 + log(all)/k   step');
let previous = 0;
for (const k of [...byK.keys()].sort((x, y) => x - y)) {
  const e = byK.get(k);
  console.log(`${cell(k, 4)} ${cell(e.all, 8)} ${cell(`(${e.m})`, 7)} ${cell(e.tall || '–', 8)} ${cell(e.whole, 8)} ${cell(e.mean.toFixed(1), 8)} ${cell((e.whole / e.mean).toFixed(2), 8)} ${cell((1 + log(e.all) / k).toFixed(4), 13)} ${cell(previous ? log(e.all / previous).toFixed(3) : '', 9)}`);
  previous = e.all;
}
