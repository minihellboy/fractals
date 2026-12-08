import test from 'node:test';
import assert from 'node:assert/strict';
import {M_MIN, M_MAX, Q_MIN, Q_MAX, MIN_COUNT, wordsFor, exponent, wordProbability, lengthProbability, lastRank, lengthAtRank, modelFrequency, envelope, modelSteps, createTypist, wordOf, rankSteps, topWords, stepValue, logRanks, leastSquares, fitSlope, modelFit} from '../memory-lab/scaling/engine-zipf.mjs';
const near = (x, y, tol, what = '') => assert.ok(Math.abs(x - y) <= tol, `${what} ${x} is not within ${tol} of ${y}`);
const CASES = [[2, 1 / 3], [2, .05], [3, .3], [5, .2], [10, .1], [26, .18], [26, 1 / 27], [26, .5]];

test('the exponent a = 1 − ln(1 − q)/ln M and the numbers of Miller (1957) and Li (1992)', () => {
  assert.equal(exponent(26, .18).toFixed(2), '1.06', 'Miller: d = 1 − log 0.82/log 26 = 1.06');
  for (let M = 2; M <= 26; M++) near(exponent(M, 1 / (M + 1)), Math.log(M + 1) / Math.log(M), 1e-14, `Li: a = log(M + 1)/log M for M = ${M}`);
  assert.equal(exponent(26, 1 / 27).toFixed(5), '1.01158', 'Li: α = 1.01158 for M = 26');
  assert.equal(exponent(2, 1 / 3).toFixed(5), '1.58496', 'Li: α = 1.58496 for M = 2');
  // M^(−a) = (1 − q)/M, a > 1, and a − 1 falls as M grows
  for (const [M, q] of CASES) { near(M ** -exponent(M, q), (1 - q) / M, 1e-15); assert.ok(exponent(M, q) > 1); }
  for (let M = 2; M < 26; M++) assert.ok(exponent(M + 1, .2) < exponent(M, .2));
});

test('Li\'s constant C = M^(α−1)/(M − 1)^α and B = M/(M − 1) for q = 1/(M + 1); C ≈ 0.04 for M = 26', () => {
  for (const M of [2, 4, 6, 26]) {
    const e = envelope(M, 1 / (M + 1)), a = e.a;
    near(e.C, M ** (a - 1) / (M - 1) ** a, 1e-14, `C for M = ${M}`); near(e.B, M / (M - 1), 1e-15);
  }
  assert.equal(envelope(26, 1 / 27).C.toFixed(2), '0.04');
});

test('the probabilities add up to 1, word by word and length by length', () => {
  for (const [M, q] of CASES) {
    // up to K letters the shares add up to 1 − (1 − q)^K, the probability of a word with at most K letters
    let byWord = 0, byLength = 0; const K = 150;
    for (let n = 1; n <= K; n++) { byWord += M ** n * wordProbability(M, q, n); byLength += lengthProbability(M, q, n); }
    near(byWord, 1 - (1 - q) ** K, 1e-12, `M = ${M}, q = ${q}`); near(byLength, 1 - (1 - q) ** K, 1e-12);
    for (const n of [1, 2, 5]) near(M ** n * wordProbability(M, q, n), lengthProbability(M, q, n), 1e-15);
  }
});

test('R(n) = M + M² + … + M^n, and the ranks of each length', () => {
  for (const M of [2, 3, 7, 26]) {
    let sum = 0;
    for (let n = 1; n <= 6; n++) {
      sum += M ** n; assert.equal(lastRank(M, n), sum);
      assert.equal((M - 1) * lastRank(M, n) / M + 1, M ** n, '(M − 1) R(n)/M + 1 = M^n');
      assert.equal(lengthAtRank(M, lastRank(M, n)), n); assert.equal(lengthAtRank(M, lastRank(M, n) + 1), n + 1);
    }
    assert.equal(lastRank(M, 0), 0); assert.equal(lengthAtRank(M, 1), 1);
  }
  const steps = modelSteps(3, .3, 100);
  assert.deepEqual(steps.map(s => [s.n, s.from, s.to]), [[1, 1, 3], [2, 4, 12], [3, 13, 39], [4, 40, 120]]);
});

test('the theorem: p(n) ≤ C (r + B)^(−a) < p(n − 1) at every rank, with equality at the last rank of each length', () => {
  for (const [M, q] of CASES) {
    const e = envelope(M, q), rMax = Math.min(lastRank(M, 6), 200000);
    for (let r = 1; r <= rMax; r++) {
      const n = lengthAtRank(M, r), p = wordProbability(M, q, n), above = wordProbability(M, q, n - 1), v = e.at(r);
      assert.ok(p <= v * (1 + 1e-12), `lower bound at M = ${M}, q = ${q}, r = ${r}`);
      assert.ok(v < above, `upper bound at M = ${M}, q = ${q}, r = ${r}`);
      if (r === lastRank(M, n)) near(v / p, 1, 1e-12, `equality at R(${n})`);
    }
    // neighbouring steps differ by the factor M/(1 − q) = M^a
    for (let n = 1; n < 8; n++) near(wordProbability(M, q, n - 1) / wordProbability(M, q, n), M ** e.a, 1e-9 * M ** e.a);
  }
});

test('the least-squares slope of the exact steps approaches −a, within the bound √3·c/W of the text', () => {
  for (const [M, q] of CASES) {
    const a = exponent(M, q), B = M / (M - 1), c = a * Math.log10(M * (1 + B));
    let last = Infinity;
    for (let n = 3; lastRank(M, n) <= 3e6; n++) {
      const rMax = lastRank(M, n), W = Math.log10(rMax), error = Math.abs(modelFit(M, q, rMax).slope + a);
      assert.ok(error <= Math.sqrt(3) * c / W, `M = ${M}, q = ${q}, n = ${n}: error ${error} above the bound ${Math.sqrt(3) * c / W}`);
      if (M <= 3) { assert.ok(error < last, `the error shrinks with the range for M = ${M}`); last = error; }
    }
  }
  near(modelFit(2, .05, lastRank(2, 21)).slope, -exponent(2, .05), .1, 'two letters need many decades');
});

test('the typist is deterministic and gives the model\'s word lengths and the share q/M of each one-letter word', () => {
  const one = createTypist(5, .2, 7), two = createTypist(5, .2, 7), other = createTypist(5, .2, 8);
  one.type(3000); two.type(1000); two.type(2000); other.type(3000);
  assert.deepEqual([...one.counts], [...two.counts], 'typing in pieces changes nothing'); assert.equal(one.sample, two.sample);
  assert.notEqual(one.sample, other.sample, 'another seed gives another text');
  for (const [M, q] of [[3, .3], [5, .2], [26, .18]]) {
    const N = 200000, t = createTypist(M, q, 1); t.type(N);
    assert.equal(t.words, N); assert.equal(t.lengths.reduce((s, x) => s + (x || 0), 0), N);
    for (let n = 1; n <= 4; n++) {
      const p = lengthProbability(M, q, n), se = Math.sqrt(p * (1 - p) / N);
      near((t.lengths[n] || 0) / N, p, 5 * se, `share of words with ${n} letters, M = ${M}, q = ${q}`);
    }
    const p = q / M, top = rankSteps(t.counts)[0].count / N;
    near(top, p, 6 * Math.sqrt(p * (1 - p) / N) + .002 * p * Math.log(M), `top share near q/M for M = ${M}`);
    // characters: N words of n letters and one space each
    assert.equal(t.characters, t.lengths.reduce((s, x, n) => s + (x || 0) * (n + 1), 0));
  }
});

test('keys stand for words: the sample, the lengths and long words agree', () => {
  const M = 3, t = createTypist(M, .3, 3); t.type(5000);
  const fromKeys = [];
  for (const [key, c] of t.counts) { const w = wordOf(M, key); assert.match(w, /^[abc]+$/); fromKeys[w.length] = (fromKeys[w.length] || 0) + c; }
  assert.deepEqual(fromKeys.map(x => x || 0), t.lengths.map(x => x || 0));
  const words = new Set([...t.counts.keys()].map(k => wordOf(M, k)));
  for (const w of t.sample.split(' ')) assert.ok(words.has(w), `the sample word ${w} is counted`);
  // all words of up to 4 letters have different keys
  const seen = new Set();
  for (let n = 1; n <= 4; n++) for (let i = 0; i < M ** n; i++) {
    let key = 0, x = i, s = '';
    for (let k = 0; k < n; k++) { const d = x % M; x = (x - d) / M; key = key * M + d + 1; s += 'abc'[d]; }
    assert.equal(wordOf(M, key), s); seen.add(key);
  }
  assert.equal(seen.size, lastRank(M, 4));
  // with 26 letters and q = 0.05 many words are too long for a numeric key and get a string key
  const long = createTypist(26, .05, 1); long.type(2000);
  const strings = [...long.counts.keys()].filter(k => typeof k === 'string');
  assert.ok(strings.length > 100);
  for (const k of strings) assert.ok(wordOf(26, k).length >= 11);
});

test('the rank staircase agrees with a direct sort of the counts', () => {
  const t = createTypist(4, .25, 5); t.type(20000);
  const sorted = [...t.counts.values()].sort((a, b) => b - a), steps = rankSteps(t.counts);
  assert.equal(steps.at(-1).to, sorted.length); assert.equal(steps[0].from, 1);
  for (let r = 1; r <= sorted.length; r++) assert.equal(stepValue(steps, r).count, sorted[r - 1]);
  assert.equal(stepValue(steps, sorted.length + 1), null);
  const top = topWords(4, t.counts, 5);
  assert.deepEqual(top.map(w => w.count), sorted.slice(0, 5));
  assert.ok(top.slice(0, 4).every(w => w.word.length === 1), 'the 4 most frequent words have one letter');
  assert.deepEqual(top.slice(0, 4).map(w => w.word).sort(), ['a', 'b', 'c', 'd']);
});

test('the fit: log-spaced ranks, least squares, the cut at 5 occurrences, and the approach to the fit on the exact steps', () => {
  assert.deepEqual(logRanks(12, 20), [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]);
  const r = logRanks(1e4, 20); assert.ok(r.length < 100 && r.at(-1) === 1e4);
  near(leastSquares([[0, 1], [1, 3], [2, 5]]).slope, 2, 1e-15); near(leastSquares([[0, 1], [1, 3], [2, 5]]).intercept, 1, 1e-15);
  // a pure power law is fitted exactly
  const steps = Array.from({length: 1000}, (_, k) => ({from: k + 1, to: k + 1, count: 1e9 * (k + 1) ** -1.3}));
  near(fitSlope(steps, 1e9, 1).slope, -1.3, 1e-9);
  for (const [M, q] of [[2, 1 / 3], [3, .3], [5, .2], [10, .1], [26, .18]]) {
    const t = createTypist(M, q, 1); t.type(1e6);
    const fit = fitSlope(rankSteps(t.counts), t.words), model = modelFit(M, q, fit.rMax).slope;
    assert.ok(stepValue(rankSteps(t.counts), fit.rMax).count >= MIN_COUNT && stepValue(rankSteps(t.counts), fit.rMax + 1).count < MIN_COUNT);
    near(fit.slope, model, .04, `fit on one million words against the fit on the exact steps, M = ${M}, q = ${q}`);
    assert.ok(-fit.slope < exponent(M, q), 'the fitted slope is less steep than −a');
  }
  assert.equal(fitSlope([{from: 1, to: 2, count: 3}], 10), null, 'too few repeated words');
});

test('the controls: the ranges and the rounded numbers of words', () => {
  assert.deepEqual([3, 3.25, 3.5, 3.75, 4, 4.25, 5, 5.75, 6].map(wordsFor), [1000, 1800, 3200, 5600, 10000, 18000, 100000, 560000, 1000000]);
  assert.ok(M_MIN === 2 && M_MAX === 26 && Q_MIN === .05 && Q_MAX === .5);
  near(modelFrequency(5, .2, 1), .04, 1e-15); near(modelFrequency(5, .2, 6), .2 * .8 / 25, 1e-15);
});

test('real texts: the words of Alice, the ranked table, the constant C of f ≈ C/r, and Zipf\'s table for Ulysses', async () => {
  const {wordsOf, ranked, zipfConstant, ULYSSES} = await import('../memory-lab/scaling/engine-zipf.mjs');
  const {TEXT} = await import('../memory-lab/scaling/figs/zipf-text.mjs');
  assert.deepEqual(wordsOf('The cat’s hat -- the CAT. Don\'t!'), ['the', 'cat’s', 'hat', 'the', 'cat', "don't"]);
  const words = wordsOf(TEXT), counts = new Map();
  for (const w of words) counts.set(w, (counts.get(w) || 0) + 1);
  assert.equal(words.length, 26689); assert.equal(counts.size, 2628);
  const table = ranked(counts);
  assert.deepEqual(table.slice(0, 3), [{word: 'the', count: 1643}, {word: 'and', count: 872}, {word: 'to', count: 729}]);
  for (let i = 1; i < table.length; i++) assert.ok(table[i - 1].count > table[i].count || table[i - 1].word < table[i].word);
  assert.deepEqual(rankSteps(counts).map(s => s.count), [...new Set(table.map(t => t.count))]);
  // a pure law f = 500/r gives back C = 500
  const pure = Array.from({length: 100}, (_, k) => ({from: k + 1, to: k + 1, count: 500 / (k + 1)}));
  near(zipfConstant(pure, 0), 500, 1e-9);
  const C = zipfConstant(rankSteps(counts));
  assert.ok(C > 2000 && C < 5000, `C for Alice is ${C}`);
  // Zipf's table: r × f lies between 20,000 and 29,899, and rank 10 and rank 100 give 26,530 and 26,500
  for (const [r, f] of ULYSSES.table) assert.ok(r * f >= 20000 && r * f <= 29899);
  assert.equal(ULYSSES.table[0][0] * ULYSSES.table[0][1], 26530); assert.equal(100 * ULYSSES.table[5][1], 26500);
  assert.equal(ULYSSES.table.at(-1)[0], ULYSSES.different);
  const fit = leastSquares(ULYSSES.table.map(([r, f]) => [Math.log10(r), Math.log10(f)]));
  assert.ok(fit.slope < -.95 && fit.slope > -1.05, `Ulysses: fitted slope ${fit.slope}`);
});
