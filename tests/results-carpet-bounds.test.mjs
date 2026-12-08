import test from 'node:test';
import assert from 'node:assert/strict';
import {PAPER_EXAMPLE, carpetData, spectrumPartition, pressure, bounds, countBound, upperClosedForm, pairBound,
  tangentChain, longestDS2, chain, chainEnvelope, chainWord, chainRadius, modelParts}
  from '../memory-lab/open/research/carpet-bounds/engine.mjs';
import {tangentDents} from '../memory-lab/open/research/structural/engine.mjs';

test('the five-map carpet of the paper: three parts, columns 2, 3, 2, six distinct transitions', () => {
  const data = carpetData(PAPER_EXAMPLE), parts = spectrumPartition(PAPER_EXAMPLE);
  assert.ok(Math.abs(data.tMin - 0.14671) < 1e-5 && Math.abs(data.tMax - 0.16729) < 1e-5);
  assert.deepEqual(parts.map(p => p.col), [1, 2, 1]);           // 0-based: the paper's columns 2, 3, 2
  assert.ok(Math.abs(parts[0].to - 0.15212) < 1e-5 && Math.abs(parts[1].to - 0.16250) < 1e-5);
  const thetas = parts.flatMap(p => [p.thetaMin, p.thetaMax]);
  for (let i = 1; i < 6; i++) assert.ok(thetas[i] > thetas[i - 1] + 1e-3, 'six distinct points, in order');
  // the one-map column is never the lowest: its pressure is positive on (0, 1)
  for (const t of [0.01, 0.15, 0.5]) assert.ok(pressure(PAPER_EXAMPLE[0], t) > 0);
});

test('the pair count gives the bound of Corollary 24a, and it equals bounds(n)', () => {
  assert.equal(pairBound(2, 2), 2); assert.equal(pairBound(3, 2), 4); assert.equal(pairBound(3, 3), 9); assert.equal(pairBound(2, 4), 8);
  for (let n = 3; n <= 30; n++) {
    const b = bounds(n);
    assert.equal(countBound(n).value, b.upper, `N = ${n}`);
    assert.equal(upperClosedForm(n), b.upper, `closed form, N = ${n}`);
    if (n >= 4) assert.ok(b.upper <= n * n - 5 * n + 6, `N² − 5N + 6 bounds it, N = ${n}`);
    assert.ok(b.lower <= b.upper);
  }
  assert.equal(bounds(8).upper, 26); assert.equal(bounds(9).upper, 38); assert.equal(bounds(7).upper, 20);
  assert.equal(bounds(5).upper, 6); assert.equal(bounds(6).upper, 10);
  for (const n of [4, 7, 10, 13]) assert.equal(bounds(n).upper, n * n - 5 * n + 6);
});

test('lower bounds: 2, 2, 6, then 3N − 8 for even N and 3N − 9 for odd N', () => {
  assert.deepEqual([3, 4, 5].map(n => bounds(n).lower), [2, 2, 6]);
  for (let n = 6; n <= 40; n++) assert.equal(bounds(n).lower, 3 * n - (n % 2 ? 9 : 8));
  assert.deepEqual([6, 7, 8, 9].map(n => bounds(n).lower), [10, 12, 16, 18]);
  // known exactly: f(3) = f(4) = 2, f(5) = 6, f(6) = 10
  for (const n of [3, 4, 5, 6]) assert.equal(bounds(n).lower, bounds(n).upper);
});

test('two-map columns: the word base, 1, base, …, base has 2k − 1 parts, the most possible', () => {
  for (let k = 1; k <= 10; k++) {
    const t = tangentChain(k), word = [0, ...Array.from({length: k - 1}, (_, i) => [i + 1, 0]).flat()];
    assert.deepEqual(t.word, word);
    assert.equal(t.parts, 2 * k - 1); assert.equal(t.transitions, 4 * k - 2); assert.equal(t.maps, 2 * k + 1);
    const d = tangentDents(k);                                     // same numbers as the structural note
    assert.equal(d.pieces, t.parts);
    d.lines.forEach((l, i) => assert.equal(l.eta, t.lines[i].eta));
  }
  for (let k = 1; k <= 5; k++) assert.equal(longestDS2(k), 2 * k - 1);
});

test('Lemma K: the chain has 3k + 2 parts in the stated order, with the radii of chain-model.json', () => {
  const radii = [50, 50, 100, 100, 200, 500, 500, 500];
  for (let k = 1; k <= 8; k++) {
    assert.equal(chainRadius(k), radii[k - 1]);
    const e = chainEnvelope(k, radii[k - 1]);
    assert.deepEqual(e.word, chainWord(k));
    assert.equal(e.parts, 3 * k + 2);
    assert.equal(e.breaks.length, 3 * k + 1);
    // 2k + 4 maps, 2(3k + 2) = 6k + 4 transitions = 3N − 8
    assert.equal(2 * e.parts, 3 * (2 * k + 4) - 8);
  }
  // the four roots of every P_j add up to 0
  for (const roots of chain(5, 200)) assert.ok(Math.abs(roots.reduce((a, b) => a + b, 0)) < 1e-9);
});

test('Proposition E, tested (not proved) on random models: never more than 3k + 2 parts', () => {
  let seed = 7;
  const rand = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  for (let k = 1; k <= 3; k++) for (let trial = 0; trial < 60; trial++) {
    const a = 4 * rand() - 2, quads = Array.from({length: k}, () => [8 * rand() - 4, 8 * rand() - 4, 4 * rand() - 2]);
    assert.ok(modelParts(a, quads) <= 3 * k + 2);
  }
});
