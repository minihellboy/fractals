// How unfair a fair game looks: the arcsine law of a fair coin game. Pure functions, no DOM.
//
// The game is a program with one number of state, the lead s of the blue player. Each toss adds +1 or −1 with
// probability 1/2. A step t counts as a step "ahead" for blue when s_t > 0, or when s_t = 0 and s_{t−1} > 0
// (the segment from t − 1 to t lies above the axis). Every step is then on exactly one side, so ochre is ahead on
// the other 2n − K steps. With this rule K is always even, and the exact law of a game of 2n tosses is
//   P(K = 2k) = u_{2k} · u_{2n−2k},   u_{2m} = C(2m, m) / 4^m.
// The time of the last tie (the last t with s_t = 0) has the same law.
import {seededRandom} from './engine.mjs';

// u_{2m} = C(2m, m)/4^m for m = 0 … n, by u_{2m} = u_{2m−2} · (2m − 1)/(2m). This keeps every number near 1.
export function returnProbabilities(n) {
  const u = new Float64Array(n + 1);
  u[0] = 1;
  for (let m = 1; m <= n; m++) u[m] = u[m - 1] * (2 * m - 1) / (2 * m);
  return u;
}

// The exact law of K for a game of 2n tosses: p[k] = P(K = 2k), k = 0 … n.
export function leadLaw(n) {
  const u = returnProbabilities(n), p = new Float64Array(n + 1);
  for (let k = 0; k <= n; k++) p[k] = u[k] * u[n - k];
  return p;
}

// The exact discrete third arcsine law: time T_max ∈ {0, …, 2n} of the first maximum of a fair walk of 2n tosses.
// P(T_max = 0) = u_{2n}, and P(T_max = t) = (1/2) u_{2⌊t/2⌋} · u_{2n − 2⌊t/2⌋} for 1 ≤ t ≤ 2n.
export function peakLaw(n) {
  const u = returnProbabilities(n), p = new Float64Array(2 * n + 1);
  p[0] = u[n];
  for (let t = 1; t <= 2 * n; t++) { const k = t >> 1; p[t] = .5 * u[k] * u[n - k]; }
  return p;
}

// The arcsine density and its distribution function on (0, 1).
export const density = a => 1 / (Math.PI * Math.sqrt(a * (1 - a)));
export const cdf = a => 2 / Math.PI * Math.asin(Math.sqrt(Math.min(1, Math.max(0, a))));

// One side is ahead for at least the fraction a ≥ 1/2 of the time: max(K, 2n − K) ≥ a · 2n.
// Exact for 2n tosses, and the limit 2 · (1 − F(a)) of the arcsine law.
export function leaderAtLeast(n, a) {
  const p = leadLaw(n), eps = 1e-9;
  let s = 0;
  for (let k = 0; k <= n; k++) if (Math.max(k, n - k) >= a * n - eps) s += p[k];
  return s;
}
export const leaderAtLeastLimit = a => 2 * (1 - cdf(a));

// The fraction of the time ahead falls in [lo, hi]: exact for 2n tosses, and the limit F(hi) − F(lo).
export function shareBetween(n, lo, hi) {
  const p = leadLaw(n), eps = 1e-9;
  let s = 0;
  for (let k = 0; k <= n; k++) if (k >= lo * n - eps && k <= hi * n + eps) s += p[k];
  return s;
}
export const shareBetweenLimit = (lo, hi) => cdf(hi) - cdf(lo);

// Is step t a step ahead for blue? s is the lead after the step, prev the lead before it.
export const isAhead = (s, prev) => s > 0 || (s === 0 && prev > 0);

// One game of N tosses from a random number generator. The path holds s_0 = 0 … s_N.
export function playGame(N, random) {
  const path = new Int32Array(N + 1);
  let s = 0, ahead = 0, lastTie = 0, best = 0, peak = 0, changes = 0, side = 0;
  for (let t = 1; t <= N; t++) {
    const prev = s;
    s += random() < .5 ? 1 : -1;
    path[t] = s;
    const up = isAhead(s, prev);
    if (up) ahead++;
    if (s === 0) lastTie = t;
    if (s > best) { best = s; peak = t; }
    const now = up ? 1 : -1;
    if (side && now !== side) changes++;
    side = now;
  }
  return {path, ahead, lastTie, peak, changes};
}

// The game with a given seed.
export const game = (N, seed = 1) => playGame(N, seededRandom(seed));

// The steps ahead counted on a finished path s_0 … s_N.
export function stepsAhead(path) {
  let k = 0;
  for (let t = 1; t < path.length; t++) if (isAhead(path[t], path[t - 1])) k++;
  return k;
}

// The comparison without memory: each step, an independent fair coin decides who is ahead.
export function coinGame(N, random) {
  let ahead = 0;
  for (let t = 1; t <= N; t++) if (random() < .5) ahead++;
  return ahead;
}

// Bins for a fraction count/total in [0, 1]: bins + 1 bins centred at 0, 1/bins, …, 1. The two end bins have half
// the width. The bin of a count is the nearest centre, with a tie sent to the even index; integer arithmetic keeps
// it exact, and the binning is symmetric under count → total − count.
export function binOf(count, total, bins = 20) {
  const num = bins * count, q = Math.floor(num / total), r = num - q * total;
  if (2 * r > total) return q + 1;
  if (2 * r === total) return q % 2 ? q + 1 : q;
  return q;
}
export function binEdges(j, bins = 20) {
  return [Math.max(0, (2 * j - 1) / (2 * bins)), Math.min(1, (2 * j + 1) / (2 * bins))];
}

// Add weight w for count/total into the symmetric histogram bins, splitting exact boundary ties 50/50 between
// adjacent bins so discrete integer counts (as in the independent-coin comparison) do not create a sawtooth bias.
function addBin(arr, count, total, bins, w = 1) {
  const num = bins * count, q = Math.floor(num / total), r = num - q * total;
  if (2 * r > total) arr[q + 1] += w;
  else if (2 * r === total) { arr[q] += w / 2; arr[q + 1] += w / 2; }
  else arr[q] += w;
}

// The exact mass of each bin for games of 2n tosses (count K = 2k out of 2n, so the fraction is k/n).
export function lawBins(n, bins = 20) {
  const p = leadLaw(n), m = new Float64Array(bins + 1);
  for (let k = 0; k <= n; k++) addBin(m, k, n, bins, p[k]);
  return m;
}

// The exact mass of each bin for the time of the first maximum in a game of 2n tosses.
export function peakBins(n, bins = 20) {
  const p = peakLaw(n), m = new Float64Array(bins + 1);
  for (let t = 0; t <= 2 * n; t++) addBin(m, t, 2 * n, bins, p[t]);
  return m;
}

// The same for the independent coin: the binomial law of the number of steps ahead out of N.
export function coinBins(N, bins = 20) {
  const m = new Float64Array(bins + 1);
  let lc = 0; const lf = [0]; for (let i = 1; i <= N; i++) lf[i] = lf[i - 1] + Math.log(i);
  for (let h = 0; h <= N; h++) { lc = lf[N] - lf[h] - lf[N - h] - N * Math.LN2; addBin(m, h, N, bins, Math.exp(lc)); }
  return m;
}

// Many games, played a few at a time. mode: 'ahead' (the fraction of the time blue is ahead), 'tie' (the time of
// the last tie as a fraction of the game), 'peak' (time of the first maximum), or 'coin' (independent coin each step).
// The games come one after another from one seeded generator, so the result does not depend on how the work is sliced.
export function createExperiment({mode = 'ahead', N = 200, seed = 1, bins = 20} = {}) {
  const random = seededRandom(seed), counts = new Float64Array(bins + 1);
  const ex = {mode, N, seed, bins, counts, games: 0, ends: 0, middle: 0,
    play(m = 1) {
      for (let i = 0; i < m; i++) {
        let c;
        if (mode === 'coin') c = coinGame(N, random);
        else { const g = playGame(N, random); c = mode === 'tie' ? g.lastTie : mode === 'peak' ? g.peak : g.ahead; }
        addBin(counts, c, N, bins, 1);
        const f = c / N;
        if (f <= .1 + 1e-9 || f >= .9 - 1e-9) ex.ends++;
        if (f >= .4 - 1e-9 && f <= .6 + 1e-9) ex.middle++;
        ex.games++;
      }
      return ex;
    }
  };
  return ex;
}

// Every path of N ≤ 22 tosses, for the tests: how many paths have K steps ahead, last tie at t, and first maximum at t.
export function enumerate(N) {
  const ahead = new Float64Array(N + 1), tie = new Float64Array(N + 1), peak = new Float64Array(N + 1);
  for (let bits = 0; bits < 2 ** N; bits++) {
    let s = 0, k = 0, last = 0, best = 0, peakAt = 0;
    for (let t = 1; t <= N; t++) {
      const prev = s; s += (bits >> (t - 1)) & 1 ? 1 : -1;
      if (isAhead(s, prev)) k++;
      if (s === 0) last = t;
      if (s > best) { best = s; peakAt = t; }
    }
    ahead[k]++; tie[last]++; peak[peakAt]++;
  }
  return {ahead, tie, peak};
}

// The binomial coefficient C(2m, m) as an exact integer (BigInt), for the tests.
export function centralBinomial(m) {
  let c = 1n;
  for (let i = 1n; i <= BigInt(m); i++) c = c * (BigInt(m) + i) / i;
  return c;
}
