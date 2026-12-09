// Noise and chance, chapter 9 "Avalanches": the sandpile of Bak, Tang and Wiesenfeld (1987) as a program.
// The state is a grid of L × L cells; cell i holds h[i] grains. A cell with h ≥ 4 is unstable and topples:
// h ← h − 4, and each of its 4 neighbours gets 1 grain. A grain sent over the edge of the grid is lost.
// Cells are numbered i = y·L + x. Everything here is deterministic for a given seed.
import {seededRandom, powerSpectrum, logBins, logSlope, spectrumSlope} from './engine.mjs';

export const SIDE = 64, LIMIT = 4;

// An empty pile, or a pile with the given heights.
export function makePile(L, heights = null) {
  const h = new Int32Array(L * L);
  if (heights) h.set(heights);
  return {L, h, lost: 0, dropped: 0, work: new Int32Array(L * L), mark: new Uint8Array(L * L), seen: new Int32Array(L * L), stamp: 0};
}
export const grains = pile => pile.h.reduce((s, v) => s + v, 0);
export const isStable = pile => pile.h.every(v => v < LIMIT);

// Send one grain from cell i to each neighbour; return the neighbours that just became unstable through `push`.
function spread(pile, i, push) {
  const {L, h} = pile, x = i % L, y = (i - x) / L;
  h[i] -= LIMIT;
  if (x > 0) { if (++h[i - 1] === LIMIT) push(i - 1); } else pile.lost++;
  if (x < L - 1) { if (++h[i + 1] === LIMIT) push(i + 1); } else pile.lost++;
  if (y > 0) { if (++h[i - L] === LIMIT) push(i - L); } else pile.lost++;
  if (y < L - 1) { if (++h[i + L] === LIMIT) push(i + L); } else pile.lost++;
}

// Add one grain at cell i and topple until the pile is stable, with a queue of unstable cells (first in, first
// out). Returns the avalanche: size = number of topplings, area = number of different cells that toppled, lost =
// grains that left the grid, cells = the toppled cells in order (only if keep is true).
export function addGrain(pile, i, keep = false) {
  const {h, work, seen} = pile, lost0 = pile.lost, cells = keep ? [] : null;
  pile.dropped++;
  if (++h[i] < LIMIT) return {size: 0, area: 0, lost: 0, cells};
  // A cell enters the queue when it reaches exactly 4 grains, and topples until it is stable when it leaves.
  // So it is in the queue at most once at a time, and a queue of L² places is enough.
  const stamp = ++pile.stamp;
  let head = 0, tail = 0, size = 0, area = 0;
  const push = j => { work[tail] = j; tail = (tail + 1) % work.length; };
  push(i);
  while (head !== tail) {
    const j = work[head]; head = (head + 1) % work.length;
    while (h[j] >= LIMIT) {
      spread(pile, j, push); size++;
      if (seen[j] !== stamp) { seen[j] = stamp; area++; }
      if (cells) cells.push(j);
    }
  }
  return {size, area, lost: pile.lost - lost0, cells};
}

// A program that topples an unstable pile one toppling per call, keeping its unstable cells in a work list.
// order = 'queue' (first in, first out), 'stack' (last in, first out) or 'random' (any cell of the list, chosen
// by the seeded generator `random`). counts[i] = topplings of cell i.
export function createRelaxer(pile, order = 'queue', random = null) {
  const {L, h} = pile, n = L * L, list = new Int32Array(n), inList = new Uint8Array(n), counts = new Int32Array(n);
  let head = 0, size = 0, topplings = 0;
  const push = j => { if (inList[j]) return; inList[j] = 1; list[(head + size) % n] = j; size++; };
  const pop = () => {
    let j;
    if (order === 'stack') j = list[(head + size - 1) % n];
    else if (order === 'random') { const k = (head + Math.floor(random() * size)) % n, last = (head + size - 1) % n; j = list[k]; list[k] = list[last]; }
    else { j = list[head]; head = (head + 1) % n; }
    size--; inList[j] = 0; return j;
  };
  const check = j => { if (h[j] >= LIMIT) push(j); };
  for (let i = 0; i < n; i++) check(i);
  return {
    counts, order,
    get topplings() { return topplings; },
    get pending() { return size; },
    get done() { return size === 0; },
    // the cells now in the work list, oldest first
    waiting() { const out = []; for (let k = 0; k < size; k++) out.push(list[(head + k) % n]); return out; },
    // topple the next cell of the list; returns it, or −1 when the pile is stable
    step() {
      if (!size) return -1;
      const j = pop();
      spread(pile, j, check);
      counts[j]++; topplings++;
      check(j);
      return j;
    },
    run() { while (size) this.step(); return this; }
  };
}

// Drop `count` grains on cells chosen by the seeded generator. Each avalanche is reported to `each` if given.
export function dropRandom(pile, count, random, each = null) {
  const n = pile.L * pile.L;
  for (let k = 0; k < count; k++) { const a = addGrain(pile, Math.floor(random() * n)); if (each) each(a); }
  return pile;
}

// A pile that has reached the critical state: start empty and drop 3·L² random grains (the mean height of the
// steady state is about 2.1 grains per cell, so the pile is full long before the end).
export function criticalPile(L = SIDE, seed = 1) {
  const random = seededRandom(seed), pile = makePile(L);
  dropRandom(pile, 3 * L * L, random);
  return {pile, random};
}

// A long run in the critical state: the sizes and areas of the next n avalanches, including the empty ones
// (size 0), as a resumable program: run.more(k) drops k more grains.
export function createRun(L = SIDE, seed = 1) {
  const {pile, random} = criticalPile(L, seed), sizes = [], areas = [];
  return {
    pile, sizes, areas,
    more(k) { dropRandom(pile, k, random, a => { sizes.push(a.size); areas.push(a.area); }); return this; }
  };
}
export const RUN_GRAINS = 100000;
export function avalancheRun(L = SIDE, seed = 1, n = RUN_GRAINS) { return createRun(L, seed).more(n); }

// A histogram on log axes. Bin k holds the integers s with ⌈b^k⌉ ≤ s < ⌈b^(k+1)⌉, b = 2^(1/perOctave). The
// density of a bin is its count divided by the number of integers in it and by the number of values ≥ 1. So it
// estimates P(size = s) for an avalanche (size ≥ 1). Empty bins are left out.
export function logHistogram(values, perOctave = 4) {
  let max = 0, total = 0;
  for (const v of values) if (v >= 1) { total++; if (v > max) max = v; }
  const b = 2 ** (1 / perOctave), lo = [1];
  for (let k = 1; lo.at(-1) <= max; k++) { const e = Math.ceil(b ** k - 1e-9); if (e > lo.at(-1)) lo.push(e); }
  const counts = new Float64Array(lo.length - 1);
  for (const v of values) if (v >= 1) { let a = 0, z = lo.length - 1; while (z - a > 1) { const m = (a + z) >> 1; if (lo[m] <= v) a = m; else z = m; } counts[a]++; }
  const xs = [], ys = [], ns = [];
  for (let k = 0; k < counts.length; k++) if (counts[k]) {
    const width = lo[k + 1] - lo[k];
    xs.push(Math.sqrt(lo[k] * (lo[k + 1] - 1))); ys.push(counts[k] / width / total); ns.push(counts[k]);
  }
  return {xs, ys, ns, total};
}

// The fitted exponent: the least-squares slope of log density against log size over the bins with lo ≤ s ≤ hi.
export const FIT = {lo: 10, hi: 1000};
export function fitSizes(hist, lo = FIT.lo, hi = FIT.hi) {
  const xs = [], ys = [];
  hist.xs.forEach((x, k) => { if (x >= lo && x <= hi) { xs.push(x); ys.push(hist.ys[k]); } });
  const s = logSlope(xs, ys);
  // the intercept, for drawing the line: mean of log y − s · mean of log x
  const mx = xs.reduce((a, x) => a + Math.log(x), 0) / xs.length, my = ys.reduce((a, y) => a + Math.log(y), 0) / ys.length;
  return {slope: s, at: x => Math.exp(my + s * (Math.log(x) - mx)), bins: xs.length};
}

// The pile from one point: n grains at the centre of an empty grid, then topple until stable. A cell with
// h ≥ 4 topples ⌊h/4⌋ times at once; by the abelian property this gives the same final pile, and the same number
// of topplings, as one toppling at a time. The grid is large enough that no grain reaches the edge (lost = 0).
export function pointRadius(n) { return Math.ceil(Math.sqrt(n / (Math.PI * 1.9))) + 6; }
// The grid is made for up to `capacity` grains; add(m) puts m more grains on the centre of a pile, which may be
// stable or still toppling. So a pile of 2n grains can start from the stable pile of n grains.
export function createPointPile(n, capacity = n, start = null) {
  const R = pointRadius(capacity), L = 2 * R + 1, h = new Int32Array(L * L), c = R * L + R;
  const work = new Int32Array(L * L), inList = new Uint8Array(L * L);
  let head = 0, size = 0, topplings = 0, lost = 0, total = 0;
  const push = j => { if (!inList[j]) { inList[j] = 1; work[(head + size) % work.length] = j; size++; } };
  const pile = {
    L, R, h,
    get n() { return total; },
    get done() { return size === 0; },
    get topplings() { return topplings; },
    get lost() { return lost; },
    add(m) { total += m; h[c] += m; if (h[c] >= LIMIT) push(c); return pile; },
    // topple for at most `budget` cell visits; returns true when the pile is stable
    relax(budget = Infinity) {
      for (let k = 0; size && k < budget; k++) {
        const j = work[head]; head = (head + 1) % work.length; size--; inList[j] = 0;
        const q = h[j] >> 2; if (!q) continue;
        h[j] -= 4 * q; topplings += q;
        const x = j % L, y = (j - x) / L;
        if (x > 0) { h[j - 1] += q; if (h[j - 1] >= LIMIT) push(j - 1); } else lost += q;
        if (x < L - 1) { h[j + 1] += q; if (h[j + 1] >= LIMIT) push(j + 1); } else lost += q;
        if (y > 0) { h[j - L] += q; if (h[j - L] >= LIMIT) push(j - L); } else lost += q;
        if (y < L - 1) { h[j + L] += q; if (h[j + L] >= LIMIT) push(j + L); } else lost += q;
      }
      return size === 0;
    }
  };
  // start from a stable pile made on a grid of the same size (its grains and topplings carry over)
  if (start) { h.set(start.h); total = start.n; topplings = start.topplings; }
  return pile.add(n);
}
export function pointPile(n, capacity = n) { const p = createPointPile(n, capacity); p.relax(); return p; }

// The radius of a stable pile: the largest distance (in cells, along an axis or a diagonal) from the centre to a
// cell with at least one grain.
export function pileRadius(pile) {
  const {L, R, h} = pile; let r = 0;
  for (let i = 0; i < L * L; i++) if (h[i]) { const x = i % L - R, y = (i - i % L) / L - R; r = Math.max(r, Math.abs(x), Math.abs(y)); }
  return r;
}

// Drop random grains until an avalanche of at least `min` topplings happens; returns it (with its cells) and
// the number of grains dropped. The figure uses this when the reader asks for no motion.
export function dropUntil(pile, random, min = 300) {
  const n = pile.L * pile.L;
  for (let k = 1; ; k++) { const a = addGrain(pile, Math.floor(random() * n), true); if (a.size >= min) return {...a, grains: k}; }
}

// The signal of a running pile, as Laurson, Alava and Zapperi (2005) define it: topple all unstable cells at
// the same time (one parallel update = one time step), record V(t) = the number of topplings in step t, and
// join the avalanches one after the other. Returns the first n values of V; V.avalanches is the number of
// avalanches that it contains (the last one may be cut off).
export function toppleSignal(L = SIDE, seed = 1, n = 1 << 16) {
  const {pile, random} = criticalPile(L, seed), {h} = pile, N = L * L, V = new Float64Array(n);
  let now = new Int32Array(N), next = new Int32Array(N), t = 0, avalanches = 0;
  const totals = [];
  const flag = new Uint8Array(N);
  while (t < n) {
    const i = Math.floor(random() * N);
    pile.dropped++;
    if (++h[i] < LIMIT) continue;
    let count = 1; now[0] = i; avalanches++; totals.push(0);
    while (count && t < n) {
      V[t++] = count; totals[avalanches - 1] += count;
      let m = 0;
      const push = j => { if (!flag[j]) { flag[j] = 1; next[m++] = j; } };
      for (let k = 0; k < count; k++) spread(pile, now[k], () => {});
      for (let k = 0; k < count; k++) {
        const j = now[k], x = j % L, y = (j - x) / L;
        if (h[j] >= LIMIT) push(j);
        if (x > 0 && h[j - 1] >= LIMIT) push(j - 1);
        if (x < L - 1 && h[j + 1] >= LIMIT) push(j + 1);
        if (y > 0 && h[j - L] >= LIMIT) push(j - L);
        if (y < L - 1 && h[j + L] >= LIMIT) push(j + L);
      }
      for (let k = 0; k < m; k++) flag[next[k]] = 0;
      [now, next] = [next, now]; count = m;
    }
  }
  V.avalanches = avalanches; V.totals = totals;
  return V;
}

// The power spectrum of the signal. The slope is fitted to the raw periodogram between two frequencies (in
// cycles per time step) with spectrumSlope, which has no bias; the log bins are only for drawing. at(f) is the
// fitted line, placed through the binned points of the band so that it can be drawn over them.
export const BAND = {lo: 0.01, hi: 0.2};
export function signalSpectrum(V, perOctave = 4) {
  const p = powerSpectrum(V), n = V.length, {fs, ps} = logBins(p, perOctave);
  const f = fs.map(k => k / n);
  const s = spectrumSlope(p, {kmin: Math.ceil(BAND.lo * n), kmax: Math.floor(BAND.hi * n)});
  let c = 0, m = 0;
  f.forEach((v, k) => { if (v >= BAND.lo && v <= BAND.hi) { c += Math.log(ps[k]) - s * Math.log(v); m++; } });
  c /= m;
  return {f, p: ps, slope: s, at: x => Math.exp(c + s * Math.log(x))};
}
