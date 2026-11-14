// The density of the heights of a Takagi or Weierstrass graph: the numbers of the chapter
// "Where the graph spends its time".
//
//   node scripts/height_density.mjs [depth]
//
// For each function and each tilt t, the values of f(u) + t·u at 2^depth points are sorted into
// 2^6 … 2^14 equal bins between the lowest and the highest value. A function that spends equal
// time at every height has the density 1 everywhere. The script prints the largest density and the
// root mean square of the density. If the root mean square stops growing as the bins shrink, the
// density has an integrable square. If the largest density stops growing, the density is bounded.
// These are measurements on samples at a finite depth, not proofs.
import {sampleGraph, closeUp, heightDensity} from '../memory-lab/open/engine.mjs';

const depth = Number(process.argv[2] || 22), LEVELS = [6, 8, 10, 12, 14];
for (const [wave, a] of [['tent', .9], ['tent', .7], ['tent', .6], ['cos', .7], ['cos', .6]]) {
  const samples = sampleGraph({wave, a, b: 2, depth}), reach = 1 / (2 * a - 1);
  console.log(`\n${wave === 'tent' ? 'Takagi' : 'Weierstrass'} function, a = ${a}, b = 2, 2^${depth} points`);
  console.log(`    tilt | largest density at 2^6 … 2^14 bins     | root mean square at 2^6 … 2^14 bins`);
  for (const tilt of wave === 'tent' ? [0, .1, .2, .3, .5, 1, reach / 2, reach] : [0, .5, 1, 2, 4]) {
    const rows = LEVELS.map(j => heightDensity(closeUp(samples, {tilt}), 2 ** j));
    console.log(`  ${tilt.toFixed(3).padStart(6)} | ${rows.map(r => r.sup.toFixed(2).padStart(6)).join(' ')}  | ${rows.map(r => r.l2.toFixed(3).padStart(6)).join(' ')}`);
  }
}
