// Turns the output of compute/sweep.sh into the data file of the plot "Every ratio at once"
// on the page /open/.
//   node compute/sweep_json.mjs results.tsv [more.tsv …] > memory-lab/open/takagi-sweep.json
// Each line of the input: a_lo, a_hi, bound for the rate, bound for the Assouad dimension, cells,
// steps. The pieces must follow one another without a gap. The bounds are rounded up to four
// decimals, so that the file never says less than the run found.
import {readFileSync} from 'node:fs';
const rows = process.argv.slice(2).flatMap(file => readFileSync(file, 'utf8').trim().split('\n').map(line => line.split('\t').map(Number)));
rows.sort((r, s) => r[0] - s[0] || r[3] - s[3]);
// A piece that was run twice keeps its lower bound; both are valid.
for (let k = rows.length - 1; k > 0; k--) if (Math.abs(rows[k][0] - rows[k - 1][0]) < 1e-9) rows.splice(k, 1);
const step = Number((rows[0][1] - rows[0][0]).toFixed(8));
rows.forEach((r, k) => {
  if (Math.abs(r[1] - r[0] - step) > 1e-9) throw new Error(`piece ${k} has another width`);
  if (k && Math.abs(r[0] - rows[k - 1][1]) > 1e-9) throw new Error(`gap before the piece that starts at ${r[0]}`);
});
const bounds = rows.map(r => Math.ceil(r[3] * 1e4 - 1e-9) / 1e4);
// What the page claims: on every piece the bound is below 2 − α/2 at the left end, where that curve is lowest.
const worst = rows.reduce((w, r, k) => Math.max(w, bounds[k] - (2 + Math.log2(r[0]) / 2)), -Infinity);
console.error(`${rows.length} pieces from ${rows[0][0]} to ${rows.at(-1)[1]}, width ${step}; the bound minus (2 − α/2) is at most ${worst.toFixed(4)}`);
console.log(JSON.stringify({from: rows[0][0], step, bounds}));
