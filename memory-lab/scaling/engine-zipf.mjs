// Rank and frequency of words in a random text. Pure functions and one deterministic typist; no DOM.
//
// The model (Miller 1957): a typist hits one of M letters, each with the same probability, or the space bar.
// After a letter the space comes with probability q. Two spaces never follow each other, so a word is a run of
// n ≥ 1 letters. A given word of n letters then has the probability
//     p(n) = q (1 − q)^(n − 1) / M^n = (q / (1 − q)) ((1 − q) / M)^n.
// Words of n letters fill the ranks R(n − 1) + 1, …, R(n), with R(n) = M + M² + … + M^n.
import {seededRandom} from '../engine.mjs';

export const M_MIN = 2, M_MAX = 26, Q_MIN = .05, Q_MAX = .5;
export const MIN_COUNT = 5;                  // the fit uses only ranks whose words occur at least this often
export const LETTERS = 'abcdefghijklmnopqrstuvwxyz';

// The number of words for the slider value k: 10^k rounded to two digits (1,000, 1,800, 3,200, 5,600, 10,000, …).
export const wordsFor = k => { const unit = 10 ** (Math.floor(k + 1e-9) - 1); return Math.round(10 ** k / unit) * unit; };

// The exponent a with p(n) ∝ (M^n)^(−a): M^(−a) = (1 − q)/M, so a = 1 − ln(1 − q)/ln M.
export const exponent = (M, q) => 1 - Math.log(1 - q) / Math.log(M);

// The probability of one given word of n letters, and of all words of n letters together.
export const wordProbability = (M, q, n) => q / (1 - q) * ((1 - q) / M) ** n;
export const lengthProbability = (M, q, n) => q * (1 - q) ** (n - 1);

// R(n) = M + M² + … + M^n = M (M^n − 1)/(M − 1): the number of words with at most n letters.
export const lastRank = (M, n) => M * (M ** n - 1) / (M - 1);

// The length of the words at rank r in the model: the n with R(n − 1) < r ≤ R(n).
export function lengthAtRank(M, r) {
  let n = 1;
  while (lastRank(M, n) < r) n++;
  return n;
}
export const modelFrequency = (M, q, r) => wordProbability(M, q, lengthAtRank(M, r));

// The curve C (r + B)^(−a), with B = M/(M − 1) and C = (q/(1 − q)) (M/(M − 1))^a. It touches every step of the
// model at the last rank R(n) of the step and stays below the step before: p(n) ≤ C (r + B)^(−a) < p(n − 1).
export function envelope(M, q) {
  const a = exponent(M, q), B = M / (M - 1), C = q / (1 - q) * B ** a;
  return {a, B, C, at: r => C * (r + B) ** -a};
}

// The steps of the model for ranks up to rMax: [{n, from, to, p}].
export function modelSteps(M, q, rMax) {
  const out = [];
  for (let n = 1; lastRank(M, n - 1) < rMax; n++) out.push({n, from: lastRank(M, n - 1) + 1, to: lastRank(M, n), p: wordProbability(M, q, n)});
  return out;
}

// A typist for the model, deterministic for a given seed. type(k) adds k words. Each word gets a numeric key in
// bijective base M (letters 1 … M); a word too long for an exact number gets a string key instead.
const LIMIT = 2 ** 52;
export function createTypist(M, q, seed = 1) {
  const random = seededRandom(seed), counts = new Map(), letters = new Uint8Array(4096);
  const lengths = [];                        // lengths[n] = number of typed words with n letters
  let words = 0, characters = 0, sample = '';
  function type(k) {
    for (let w = 0; w < k; w++) {
      let n = 0, key = 0, exact = true, u = random();
      for (;;) {                             // the first symbol of a word is a letter: u is uniform on [0, 1)
        const letter = Math.min(M - 1, Math.floor(u * M));
        if (n < letters.length) letters[n] = letter;
        n++;
        if (exact) { key = key * M + letter + 1; if (key > LIMIT / M) exact = false; }
        u = random();
        if (u < q) break;                    // a space ends the word
        u = (u - q) / (1 - q);               // otherwise a letter, uniform among the M letters
      }
      const id = exact ? key : 'w' + Array.from(letters.subarray(0, Math.min(n, letters.length)), c => LETTERS[c]).join('');
      counts.set(id, (counts.get(id) || 0) + 1);
      lengths[n] = (lengths[n] || 0) + 1;
      if (sample.length < 240) sample += (sample ? ' ' : '') + Array.from(letters.subarray(0, Math.min(n, 60)), c => LETTERS[c]).join('');
      words++; characters += n + 1;
    }
  }
  return {M, q, seed, counts, lengths, type, get words() { return words; }, get characters() { return characters; }, get sample() { return sample; }};
}

// The word that a key stands for.
export function wordOf(M, key) {
  if (typeof key === 'string') return key.slice(1);
  let s = '';
  while (key > 0) { const d = (key - 1) % M; s = LETTERS[d] + s; key = (key - 1 - d) / M; }
  return s;
}

// The rank–frequency staircase of a table of counts: [{count, from, to}] in order of decreasing count. All words
// with the same count share one step; the ranks among them are arbitrary.
export function rankSteps(counts) {
  const classes = new Map();
  for (const c of counts.values()) classes.set(c, (classes.get(c) || 0) + 1);
  const out = []; let rank = 0;
  for (const c of [...classes.keys()].sort((x, y) => y - x)) { const m = classes.get(c); out.push({count: c, from: rank + 1, to: rank + m}); rank += m; }
  return out;
}

// The k most frequent words as [{word, count}].
export function topWords(M, counts, k = 5) {
  const top = [];
  for (const [key, c] of counts) {
    if (top.length < k || c > top[top.length - 1].count) {
      top.push({key, count: c}); top.sort((x, y) => y.count - x.count || (typeof x.key === 'number' && typeof y.key === 'number' ? x.key - y.key : 0));
      if (top.length > k) top.pop();
    }
  }
  return top.map(t => ({word: wordOf(M, t.key), count: t.count}));
}

// The value of a staircase at rank r (null past its end).
export function stepValue(steps, r) {
  let lo = 0, hi = steps.length - 1;
  while (lo <= hi) { const mid = (lo + hi) >> 1; if (steps[mid].to < r) lo = mid + 1; else if (steps[mid].from > r) hi = mid - 1; else return steps[mid]; }
  return null;
}

// Ranks spread evenly in log r: 1, 2, 3, …, then about `perDecade` ranks per factor 10, up to and with rMax.
export function logRanks(rMax, perDecade = 20) {
  const out = [];
  for (let k = 0; ; k++) {
    const r = Math.round(10 ** (k / perDecade));
    if (r > rMax) break;
    if (r !== out[out.length - 1]) out.push(r);
  }
  if (out[out.length - 1] !== rMax) out.push(rMax);    // the range always ends at rMax
  return out;
}

// Least squares line through points [x, y].
export function leastSquares(points) {
  const n = points.length, mx = points.reduce((s, p) => s + p[0], 0) / n, my = points.reduce((s, p) => s + p[1], 0) / n;
  let sxy = 0, sxx = 0;
  for (const [x, y] of points) { sxy += (x - mx) * (y - my); sxx += (x - mx) ** 2; }
  const slope = sxx ? sxy / sxx : NaN;
  return {slope, intercept: my - slope * mx};
}

// The fitted slope of log₁₀(frequency) against log₁₀(rank), on log-spaced ranks from 1 to the last rank whose words
// occur at least minCount times. `steps` is a staircase [{from, to, count}] and `total` the number of words.
export function fitSlope(steps, total, minCount = MIN_COUNT, perDecade = 20) {
  let rMax = 0;
  for (const s of steps) if (s.count >= minCount) rMax = s.to;
  if (rMax < 3) return null;
  const points = logRanks(rMax, perDecade).map(r => [Math.log10(r), Math.log10(stepValue(steps, r).count / total)]);
  return {...leastSquares(points), rMax, points: points.length};
}

// The same fit for the model itself: its steps, with exact probabilities, on ranks 1 … rMax.
export function modelFit(M, q, rMax, perDecade = 20) {
  const steps = modelSteps(M, q, rMax).map(s => ({from: s.from, to: s.to, count: s.p}));
  const points = logRanks(rMax, perDecade).map(r => [Math.log10(r), Math.log10(stepValue(steps, r).count)]);
  return leastSquares(points);
}

// ---- Real texts -------------------------------------------------------------------------------------------------
// The words of a text: runs of letters, with apostrophes inside a word ("alice’s", "don't"), in lower case.
export const wordsOf = text => text.toLowerCase().match(/[a-z]+(?:['’][a-z]+)*/g) || [];

// A table of counts as [{word, count}], the largest count first; equal counts in alphabetical order.
export function ranked(counts) {
  return [...counts].map(([word, count]) => ({word, count})).sort((x, y) => y.count - x.count || (x.word < y.word ? -1 : x.word > y.word ? 1 : 0));
}

// The least-squares line of slope −1 through log f against log r: log₁₀ C = mean of log₁₀(r f) over log-spaced
// ranks up to the last rank with at least minCount occurrences. Returns C, so that f ≈ C / r.
export function zipfConstant(steps, minCount = MIN_COUNT, perDecade = 20) {
  let rMax = 0;
  for (const s of steps) if (s.count >= minCount) rMax = s.to;
  if (rMax < 1) return null;
  const rs = logRanks(rMax, perDecade);
  return 10 ** (rs.reduce((sum, r) => sum + Math.log10(r * stepValue(steps, r).count), 0) / rs.length);
}

// Zipf (1949), Table 2-1: ranks and frequencies of words in James Joyce's Ulysses (260,430 words, 29,899 different),
// from the index of M. L. Hanley. [rank, frequency].
export const ULYSSES = {words: 260430, different: 29899, table: [[10, 2653], [20, 1311], [30, 926], [40, 717], [50, 556], [100, 265], [200, 133], [300, 84], [400, 62], [500, 50], [1000, 26], [2000, 12], [3000, 8], [4000, 6], [5000, 5], [10000, 2], [20000, 1], [29899, 1]]};
