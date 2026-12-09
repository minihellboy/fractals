// Noise and chance, chapter 8, "The St. Petersburg game": the mathematics of the chapter, without the page.
//
// The game: toss a fair coin until the first head. If the first head comes at toss J, the game pays 2^J.
// This is the convention of Feller's weak law as Gut and Martin-Löf state it: P(X = 2^k) = 2^−k, k = 1, 2, …
// The chapter uses it everywhere. Each toss index j adds 2^−j · 2^j = 1 to the expectation, so the expectation is
// infinite; a bank that pays at most 2^m makes it m + 1. The mean of n games grows like log₂ n.
import {seededRandom} from './engine.mjs';

export const payout = j => 2 ** j;                 // the game pays 2^J
export const probability = j => 2 ** -j;           // P(J = j)
export const contribution = j => probability(j) * payout(j);   // = 1 for every j
const POW = Float64Array.from({length: 64}, (_, j) => 2 ** j);

// One game. One call of the generator gives 32 coin tosses: its bits, from the highest down, with 0 for tails.
// The number of leading zeros is the number of tails before the first head. If all 32 are tails, toss on.
// So P(J = j) = 2^−j exactly, for every j, and a game costs one call on average (1 + 2^−32).
export function tosses(random) {
  let j = 1;
  for (;;) {
    const bits = random() * 4294967296 >>> 0;
    if (bits) return j + Math.clz32(bits);
    j += 32;
  }
}

// n games from one seed: the toss of the first head J and the payout 2^J of each.
export function games(n, seed = 1) {
  const random = seededRandom(seed), js = new Int32Array(n), pays = new Float64Array(n);
  for (let i = 0; i < n; i++) { js[i] = tosses(random); pays[i] = payout(js[i]); }
  return {js, pays};
}

// The middle value of a list: the value of rank ⌈n/2⌉ in increasing order (the lower median).
export function median(values) {
  const a = Float64Array.from(values).sort();
  return a.length ? a[Math.ceil(a.length / 2) - 1] : NaN;
}

// The games where the payout is larger than every payout before it (index from 0).
export function records(pays) {
  const out = []; let best = 0;
  for (let i = 0; i < pays.length; i++) if (pays[i] > best) { best = pays[i]; out.push(i); }
  return out;
}

// The distribution of the payout Y = 2^J. P(Y ≤ y) and P(Y ≥ y) for any y > 0.
export const below = y => y < 2 ? 0 : 1 - 2 ** -Math.floor(Math.log2(y) + 1e-12);
export const atLeast = y => y <= 2 ? 1 : 2 ** -(Math.ceil(Math.log2(y) - 1e-12) - 1);
// The population median: P(Y ≤ 2) = 1/2 and P(Y ≥ 4) = 1/2, so every value in [2, 4] is a median; the lower is 2.
export const MEDIAN = 2;

// ——— A bank that pays at most 2^m ———
// The capped game pays min(2^J, 2^m). Its expectation is a sum of m + 1 terms: one term for each j = 1 … m, and
// one for all J > m together (probability 2^−m, payout 2^m). Every term is 1, so the sum is m + 1.
export function cappedTerms(m) {
  const terms = [];
  for (let j = 1; j <= m; j++) terms.push({j, p: probability(j), pay: payout(j), part: contribution(j)});
  terms.push({j: m + 1, tail: true, p: 2 ** -m, pay: 2 ** m, part: 2 ** -m * 2 ** m});
  return terms;
}
export const cappedExpectation = m => cappedTerms(m).reduce((s, t) => s + t.part, 0);
// The same by enumeration, in integers: all 2^m sequences of m tosses are equally likely. A sequence whose first
// head is at toss j pays 2^j; a sequence of m tails pays 2^m. Returns the total payout over all sequences, which is
// (m + 1) · 2^m exactly when the expectation is m + 1.
export function cappedByEnumeration(m) {
  let total = 0n;
  for (let s = 0; s < 2 ** m; s++) {
    let j = 1; while (j <= m && !(s >> (j - 1) & 1)) j++;   // bit j − 1 of s is toss j; 1 = heads
    total += 2n ** BigInt(Math.min(j, m));
  }
  return total;
}

// ——— Many games: the running mean ———
// The points n of a grid that is even on a log scale (perOctave points per doubling), plus the given marks.
export function logGrid(nMax, perOctave = 48, marks = []) {
  const set = new Set(marks.filter(n => n >= 1 && n <= nMax));
  for (let i = 0; 2 ** (i / perOctave) <= nMax * (1 + 1e-12); i++) set.add(Math.min(nMax, Math.round(2 ** (i / perOctave))));
  set.add(nMax);
  return Int32Array.from([...set].sort((a, b) => a - b));
}

// One run of n games from a seed, played in slices. After play(), the run holds the mean S_n/n at every point of
// the grid, and the record games: n, the payout, and the mean just before and just after (for the jumps).
export function run(seed, grid) {
  const random = seededRandom(seed), means = new Float64Array(grid.length), recs = [];
  let n = 0, S = 0, best = 0, g = 0;
  return {
    seed, means, records: recs,
    get n() { return n; }, get filled() { return g; },
    // play until n games are done or the budget of games runs out; returns true when the grid is complete
    play(budget = Infinity) {
      const end = grid[grid.length - 1];
      let next = grid[g];
      while (n < end && budget-- > 0) {
        const j = tosses(random), y = j < POW.length ? POW[j] : payout(j);
        n++; S += y;
        if (y > best) { best = y; recs.push({n, pay: y, before: n > 1 ? (S - y) / (n - 1) : 0, after: S / n}); }
        if (n === next) { means[g++] = S / n; next = grid[g]; }
      }
      return n >= end;
    }
  };
}

// A study: runs with the seeds first, first + 1, …, each to the end of the grid. A generator that plays at most
// `slice` games per step, so that a figure can spread the work over frames. Returns the runs.
export function* study(seeds, grid, slice = 50000) {
  const runs = seeds.map(s => run(s, grid));
  for (const r of runs) while (!r.play(slice)) yield runs;
  return runs;
}
export function runStudy(seeds, grid) {
  const it = study(seeds, grid, Infinity); let step;
  do step = it.next(); while (!step.done);
  return step.value;
}
export const seedList = (first, count) => Array.from({length: count}, (_, i) => first + i);

// The q-quantile of a list (q in [0, 1]), by the value of rank ⌈q · n⌉ (rank 1 at q = 0).
export function quantile(values, q) {
  const a = Float64Array.from(values).sort();
  return a[Math.min(a.length - 1, Math.max(0, Math.ceil(q * a.length) - 1))];
}
// Across runs, at grid point g: the median of the means, and of the ratio S_n / (n log₂ n) its quantiles.
export const meansAt = (runs, g) => runs.map(r => r.means[g]);
export function ratioAt(runs, grid, g, qs = [.1, .5, .9]) {
  const L = Math.log2(grid[g]), xs = meansAt(runs, g).map(m => m / L);
  return qs.map(q => quantile(xs, q));
}

// ——— The price of n games ———
// For each n: the fee log₂ n + offset per game, the median over the runs of the mean payout S_n / n, and the share
// of runs whose mean payout is above the fee (the player who pays that fee per game ends ahead).
export function priceTable(runs, grid, sizes, offset = 0) {
  return sizes.map(n => {
    const g = grid.indexOf(n), means = meansAt(runs, g), fee = Math.log2(n) + offset;
    return {n, fee, median: median(means), ahead: means.filter(m => m > fee).length / means.length};
  });
}

// The sizes and seeds that the figures and the text use.
export const N_MAX = 2 ** 20;                       // 1,048,576 games, log₂ n = 20
export const GAMES = 200;                           // games in the first figure
export const PRICE = {sizes: [10, 100, 1000, 10000, 100000], runs: 200, first: 1};
export const MEANS = {first: 1, runs: [1, 6, 24]};  // the running-mean figure: seeds first … first + runs − 1
export const RATIO = {first: 1001, runs: 64};       // the ratio figure
