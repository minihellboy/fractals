// Chaos on a computer: maps on the 2^b numbers k / 2^b, their tails and cycles. Pure functions, no DOM.
import {seededRandom} from '../engine.mjs';

export const B_MIN = 8, B_MAX = 30;           // the numbers of bits that the figure offers
export const MAPS = ['rotation', 'doubling', 'logistic', 'random'];

// The greatest common divisor of two whole numbers.
export function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }
// The number of binary zeros at the end of k > 0: the largest z with 2^z dividing k. For k = 0 it is Infinity.
export function trailingZeros(k) { if (k === 0) return Infinity; let z = 0; while (k % 2 === 0) { k /= 2; z++; } return z; }

// The rotation θ ↦ θ + α mod 1 in b bits: θ = k / 2^b, and the step adds A = round(α · 2^b), modulo 2^b.
export function rotationIncrement(alpha, bits) { const N = 2 ** bits; return ((Math.round(alpha * N) % N) + N) % N; }
export const rotationStep = (A, bits) => { const N = 2 ** bits; return k => (k + A) % N; };
// Every orbit of the rotation is a cycle of length 2^b / gcd(A, 2^b), with no tail (the step is one-to-one).
export function rotationPeriod(A, bits) { const N = 2 ** bits; return N / gcd(A % N, N); }

// The doubling θ ↦ 2θ mod 1 in b bits: k ↦ 2k mod 2^b. Each step pushes out the first binary digit.
export const doublingStep = bits => { const N = 2 ** bits; return k => (2 * k) % N; };
// The number of steps before the orbit of k reaches 0, where it stays: b minus the binary zeros at the end of k.
export function doublingTail(k, bits) { return k % 2 ** bits === 0 ? 0 : bits - trailingZeros(k % 2 ** bits); }

// The logistic map x ↦ 4x(1 − x) in b bits: x = k / 2^b with k = 0 … 2^b, and the result is rounded to the
// nearest multiple of 2^−b (a half goes up). In whole numbers: k ↦ floor((k(2^b − k) + 2^(b−3)) / 2^(b−2)).
// The product k(2^b − k) can exceed 2^53, where doubles stop being exact, so for large b it is cut in two parts.
export function logisticRound(k, bits) {
  const N = 2 ** bits, m = N - k, D = 2 ** (bits - 2), H = 2 ** (bits - 3), q = k * m;
  if (q + H <= Number.MAX_SAFE_INTEGER) return Math.floor((q + H) / D);
  // k = kh · 2^16 + kl. Then q + H = (kh·m) · 2^16 + kl·m + H, and kh·m = u · 2^(b−18) + v.
  const kh = Math.floor(k / 65536), kl = k - kh * 65536, t = kh * m, S = 2 ** (bits - 18), u = Math.floor(t / S), v = t - u * S;
  return u + Math.floor((v * 65536 + kl * m + H) / D);
}
export const logisticStep = bits => k => logisticRound(k, bits);

// A random map of the 2^b numbers: a fixed scrambling of the bits (a hash function) chooses the image of each k.
// The scrambling is one-to-one on 32-bit words; keeping only its first b bits makes it many-to-one, like a random map.
// The seed picks another map.
export function scramble(k, seed = 0) {
  let h = (k ^ Math.imul(seed + 1, 0x9e3779b9)) | 0;
  h ^= h >>> 16; h = Math.imul(h, 0x85ebca6b); h ^= h >>> 13; h = Math.imul(h, 0xc2b2ae35); h ^= h >>> 16;
  return h >>> 0;
}
export const randomStep = (bits, seed = 0) => k => scramble(k + bits * 0x8000000, seed) >>> (32 - bits);

// The number of states of each map in b bits: 2^b for the circle maps, 2^b + 1 for the interval (it holds 0 and 1).
export const states = (map, bits) => 2 ** bits + (map === 'logistic' ? 1 : 0);
export function step(map, bits, alpha = 0) {
  if (map === 'rotation') return rotationStep(rotationIncrement(alpha, bits), bits);
  return map === 'doubling' ? doublingStep(bits) : map === 'random' ? randomStep(bits) : logisticStep(bits);
}
// The state that stands for the starting value x0 in [0, 1]: the nearest k / 2^b (for the circle, 1 is 0).
export function startState(map, x0, bits) { const N = 2 ** bits, k = Math.round(x0 * N); return map === 'logistic' ? k : k % N; }

// Brent's method: the tail μ (steps before the cycle) and the period λ of the orbit of x0 under f.
// It keeps one point and moves a second one; the kept point jumps forward at the powers of two. It needs no memory
// of the orbit. Returns null if the orbit has not closed within `limit` steps.
export function findCycle(f, x0, limit = Infinity) {
  let power = 1, lambda = 1, tortoise = x0, hare = f(x0), steps = 1;
  while (tortoise !== hare) {
    if (power === lambda) { tortoise = hare; power *= 2; lambda = 0; }
    hare = f(hare); lambda++; if (++steps > limit) return null;
  }
  // the second pass: two points λ steps apart move together until they meet, at the start of the cycle
  tortoise = hare = x0;
  for (let i = 0; i < lambda; i++) hare = f(hare);
  let mu = 0;
  while (tortoise !== hare) { tortoise = f(tortoise); hare = f(hare); mu++; }
  return {tail: mu, period: lambda};
}

// The same answer by brute force, for the tests: remember when each state was first seen.
export function findCycleByMemory(f, x0) {
  const seen = new Map(); let x = x0, n = 0;
  while (!seen.has(x)) { seen.set(x, n); x = f(x); n++; }
  return {tail: seen.get(x), period: n - seen.get(x)};
}

// The first `count` states of the orbit of x0.
export function orbit(f, x0, count) { const out = new Float64Array(count); let x = x0; for (let i = 0; i < count; i++) { out[i] = x; x = f(x); } return out; }

// The tail and period of one orbit in b bits. For the rotation and the doubling the formulas give them; for the
// logistic map Brent's method finds them.
export function tailAndPeriod(map, bits, x0, alpha = 0) {
  const k = startState(map, x0, bits);
  if (map === 'rotation') return {tail: 0, period: rotationPeriod(rotationIncrement(alpha, bits), bits)};
  if (map === 'doubling') return {tail: doublingTail(k, bits), period: 1};
  return findCycle(step(map, bits), k);
}

// The tail and the period of the orbit of x0 for every number of bits b = B_MIN … B_MAX: [{bits, tail, period}].
export function lengthsByBits(map, x0, alpha = 0) {
  const out = [];
  for (let bits = B_MIN; bits <= B_MAX; bits++) out.push({bits, ...tailAndPeriod(map, bits, x0, alpha)});
  return out;
}

// The last value before the cycle and the cycle itself: the state where the cycle begins.
export function cycleEntry(f, x0, tail) { let x = x0; for (let i = 0; i < tail; i++) x = f(x); return x; }

// The logistic map in b bits sends to 1 exactly the k with (2^b − 2k)² ≤ 2^b / 2, because 4k(2^b − k) = 4^b − (2^b − 2k)².
// So about √(2^b / 2) numbers near ½ go to 1, and 1 goes to the fixed point 0.
export function countToOne(bits) { const N = 2 ** bits; let n = 0; for (let k = 0; k <= N; k++) if ((N - 2 * k) ** 2 <= N / 2) n++; return n; }

// The expected tail, and the expected cycle length, from a random start of a random map of n states:
// both are about √(πn/8) for large n (Flajolet and Odlyzko 1990, Theorem 3). The rho length is about √(πn/2).
export const randomMapEstimate = n => Math.sqrt(Math.PI * n / 8);

// The mean tail and the mean period of the orbits of `count` random starts, each in its own random map of 2^b numbers.
// This is the average over maps and starts that Flajolet and Odlyzko estimate.
export function meanOverRandomMaps(bits, count = 400, seed = 1) {
  const random = seededRandom(seed), N = 2 ** bits;
  let tail = 0, period = 0;
  for (let i = 0; i < count; i++) { const r = findCycle(randomStep(bits, i + 1000 * seed), Math.floor(random() * N)); tail += r.tail; period += r.period; }
  return {tail: tail / count, period: period / count};
}

// ── Additions for the article form of the chapter ──────────────────────────────────────────────────────────

// The doubling map in plain floating point: x ← (2x) % 1 on JavaScript doubles. Both operations are exact for
// a double in [0, 1), so the run is the exact doubling of the stored number, and it reaches 0.
export const floatDouble = x => (2 * x) % 1;
// The run of a double x0 in [0, 1) until it reaches 0, including the 0: [x0, x1, …, 0].
export function floatDoublingRun(x0) { const xs = [x0]; let x = x0; while (x !== 0) { x = floatDouble(x); xs.push(x); } return xs; }
// The binary digits of a double x in [0, 1) after the point, positions 1 … count. Reading them is itself the
// doubling map: the digit that passes the point is the next bit. Exact for doubles.
export function binaryDigits(x, count) { const out = new Uint8Array(count); for (let i = 0; i < count; i++) { x *= 2; if (x >= 1) { out[i] = 1; x -= 1; } } return out; }
// The position of the first and the last 1 bit of a double in (0, 1). The number of passes to 0 is the last one,
// and a double holds at most 53 significant bits, so last − first ≤ 52.
export function bitSpan(x) {
  let first = 0, last = 0;
  for (let i = 1; x !== 0 && i <= 1100; i++) { x *= 2; if (x >= 1) { x -= 1; if (!first) first = i; last = i; } }
  return {first, last};
}
// The exact run of the fraction p / q under doubling: the numerators 2^n p mod q (whole numbers, so exact).
export function exactDoubling(p, q, count) { const out = []; let a = p % q; for (let i = 0; i < count; i++) { out.push(a / q); a = (2 * a) % q; } return out; }

// The tail and the loop of `count` random starts in b bits. For the logistic map all starts share the map; for the
// random map each start gets its own map, which is the average over maps and starts that Flajolet and Odlyzko
// estimate. toZero: the run ends at the fixed state 0.
export function sampleRuns(map, bits, count = 24, seed = 7) {
  const random = seededRandom(seed + 1000 * bits), N = states(map, bits), out = [];
  for (let i = 0; i < count; i++) {
    const f = map === 'random' ? randomStep(bits, i + 1) : step(map, bits), k = Math.floor(random() * N), {tail, period} = findCycle(f, k);
    out.push({k, tail, period, toZero: period === 1 && cycleEntry(f, k, tail) === 0});
  }
  return out;
}

// The rounded logistic map at r = 4 versus the true one: a true run of x ← 4x(1 − x) is spread over [0, 1] with
// the density 1 / (π √(x(1 − x))), whose distribution function is (2/π) arcsin √x. The share of a bin [a, b]:
export const arcsineShare = (a, b) => 2 / Math.PI * (Math.asin(Math.sqrt(b)) - Math.asin(Math.sqrt(a)));
// How often a run of `passes` passes of the rounded map in b bits visits each of `bins` equal bins of [0, 1].
export function runHistogram(bits, x0, passes, bins) {
  const f = logisticStep(bits), N = 2 ** bits, counts = new Float64Array(bins);
  let k = startState('logistic', x0, bits);
  for (let i = 0; i < passes; i++) { counts[Math.min(bins - 1, Math.floor(k / N * bins))]++; k = f(k); }
  return counts;
}
