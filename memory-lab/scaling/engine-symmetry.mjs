// Symmetry under zoom: a logarithmic spiral, the middle-third Cantor set and a log-periodic profile, each compared
// with a copy of itself zoomed by a factor b about the point 0. Pure functions.

export const LAMBDA = 3;                          // the smallest zoom factor larger than 1 that maps each object onto itself
export const U_MAX = 3.2;                         // the slider gives u = log₃ b from 0 to U_MAX, so b runs from 1 to about 33.6
export const log3 = b => Math.log(b) / Math.log(LAMBDA);
export const zoomOf = u => LAMBDA ** u;

// The distance from t to the nearest whole number.
export const offInteger = t => Math.abs(t - Math.round(t));
// Is b a power of 3, to within a relative error of tol?
export const isPowerOf3 = (b, tol = 1e-9) => offInteger(log3(b)) < tol;

// ---------- the logarithmic spiral r = e^(cθ) ----------
// The growth rate c is chosen so that one full turn multiplies the radius by 3: c = ln 3 / (2π).
export const SPIRAL_C = Math.log(LAMBDA) / (2 * Math.PI);
// The point of the spiral at the angle θ, zoomed by b and then turned by the angle phi: [x, y].
export function spiralPoint(theta, {c = SPIRAL_C, b = 1, phi = 0} = {}) {
  const r = b * Math.exp(c * theta);
  return [r * Math.cos(theta + phi), r * Math.sin(theta + phi)];
}
// The turn that maps the copy zoomed by b back onto the spiral: (br, θ) lies on the spiral after a turn by ln b / c.
export const spiralTurn = (b, c = SPIRAL_C) => Math.log(b) / c;
// The same turn reduced to [0, 360) degrees.
export function spiralTurnDegrees(b, c = SPIRAL_C) {
  const d = spiralTurn(b, c) * 180 / Math.PI % 360;
  return d < 0 ? d + 360 : d;
}
// The radii between rMin and rMax at which a curve meets the ray at the angle 0. For the spiral zoomed by b and
// turned by phi these are b·e^(c(2πk − phi)) for whole numbers k: a geometric sequence with ratio e^(2πc).
export function rayCrossings({c = SPIRAL_C, b = 1, phi = 0, rMin = 1e-3, rMax = 1} = {}) {
  const step = 2 * Math.PI * c, start = Math.log(b) - c * phi, out = [];
  for (let k = Math.ceil((Math.log(rMin) - start) / step - 1e-12); start + k * step <= Math.log(rMax) + 1e-12; k++) out.push(Math.exp(start + k * step));
  return out;
}
// The mismatch of the spiral and its copy. On every ray the crossings of the spiral are spaced by 2πc in ln r.
// Those of the copy are shifted by ln b − c·phi. The mismatch is the distance of this shift from the nearest
// multiple of 2πc, divided by its largest possible value πc. It is 0 for an exact copy and at most 1.
export function spiralMismatch(b, {c = SPIRAL_C, turned = false} = {}) {
  const phi = turned ? spiralTurn(b, c) : 0, shift = (Math.log(b) - c * phi) / (2 * Math.PI * c);
  const m = Math.min(1, 2 * offInteger(shift));
  return m < 1e-12 ? 0 : m;                       // rounding errors of the logarithms are not a mismatch
}

// ---------- the middle-third Cantor set ----------
// The 2^n intervals of the n-th step of the construction, from left to right: left ends in a Float64Array.
// The left ends are the sums of d_i 3^(−i), i = 1 … n, with every digit d_i equal to 0 or 2. Each interval has length 3^(−n).
export function cantorLeftEnds(n) {
  const out = new Float64Array(2 ** n);
  for (let k = 0; k < out.length; k++) { let x = 0, w = 1; for (let i = n - 1; i >= 0; i--) { w /= 3; if ((k >> i) & 1) x += 2 * w; } out[k] = x; }
  return out;
}
const cache = new Map();
const leftEnds = n => { if (!cache.has(n)) cache.set(n, cantorLeftEnds(n)); return cache.get(n); };
// The zoom 3^k b with 1 ≤ b < 3. A power of 3 within tol gives b = 1.
export function reduceZoom(b, tol = 1e-9) {
  const t = log3(b), k = Math.round(t);
  if (Math.abs(t - k) < tol) return {k, rest: 1};
  const f = Math.floor(t); return {k: f, rest: b / LAMBDA ** f};
}
// The intervals of b·C that meet [0, 1], at step n of the construction, cut at 1: [[from, to], …].
// Because 3C ∩ [0, 1] = C, the zoom b and the zoom b/3 give the same picture in [0, 1].
export function zoomedCantor(b, n) {
  const ends = leftEnds(n), w = 3 ** -n, out = [];
  for (const a of ends) { if (b * a > 1) break; out.push([b * a, Math.min(1, b * (a + w))]); }
  return out;
}
// Points that approximate C: the ends of the intervals of step n. Every point of C is within 3^(−n) of one of them.
function cantorEnds(n) {
  const ends = leftEnds(n), w = 3 ** -n, out = new Float64Array(2 * ends.length);
  ends.forEach((a, k) => { out[2 * k] = a; out[2 * k + 1] = a + w; });
  return out;
}
// Points that approximate b·C ∩ [0, 1]: b times the ends of step n that are at most 1/b.
function zoomedEnds(b, n) {
  const all = cantorEnds(n), out = [];
  for (const a of all) { if (a * b > 1 + 1e-15) break; out.push(a * b); }
  return Float64Array.from(out);
}
// The largest distance from a point of A to the nearest point of B, with the point and its neighbour. A and B are sorted.
function oneWay(A, B) {
  let best = {d: 0, from: A[0], to: B[0]}, j = 0;
  for (const a of A) {
    while (j + 1 < B.length && B[j + 1] <= a) j++;
    const left = B[j], right = j + 1 < B.length ? B[j + 1] : Infinity, to = Math.abs(a - left) <= Math.abs(right - a) ? left : right, d = Math.abs(a - to);
    if (d > best.d) best = {d, from: a, to};
  }
  return best;
}
// The mismatch of C and its copy: the Hausdorff distance between C and b·C ∩ [0, 1] for b ≥ 1. This is the
// largest distance from a point of one set to the nearest point of the other. It is computed from the ends of
// step n. The error is at most (1 + b)·3^(−n) with b reduced to [1, 3), so below 4·3^(−n).
// Returns {d, from, to, inCopy}: the largest distance, the point where it occurs, its nearest neighbour in the
// other set, and whether that point belongs to the copy.
export function cantorMismatch(b, n = 12) {
  const {rest} = reduceZoom(b);
  if (rest === 1) return {d: 0, from: 0, to: 0, inCopy: false};
  const A = cantorEnds(n), B = zoomedEnds(rest, n), ab = oneWay(A, B), ba = oneWay(B, A);
  return ab.d >= ba.d ? {...ab, inCopy: false} : {...ba, inCopy: true};
}

// ---------- a log-periodic profile ----------
// f(x) = x^α P(log₃ x) with P(t) = 1 + A cos(2πt). It satisfies f(3x) = 3^α f(x) for every x > 0.
export const PROFILE = {alpha: .5, amp: .3};
export const periodicPart = (t, {amp} = PROFILE) => 1 + amp * Math.cos(2 * Math.PI * t);
export const profile = (x, {alpha, amp} = PROFILE) => x ** alpha * periodicPart(log3(x), {amp});
// The copy zoomed by b: the graph stretched by b sideways and shrunk by b^α upward, g(x) = b^(−α) f(bx).
export const profileCopy = (x, b, p = PROFILE) => b ** -p.alpha * profile(b * x, p);
// The mismatch of the profile and its copy: the largest difference of the periodic parts, max |P(t + s) − P(t)| with
// s = log₃ b, divided by the largest possible difference max P − min P = 2A. For this P it is |sin(π s)|.
export const profileMismatch = b => Math.abs(Math.sin(Math.PI * log3(b)));
// The x in [lo, 1] where the profile and its copy differ most, and the difference there, found on a grid of n points.
export function profileWorst(b, {lo = 1 / 81, n = 2000, p = PROFILE} = {}) {
  let best = {x: 1, d: 0};
  for (let i = 0; i <= n; i++) { const x = lo * (1 / lo) ** (i / n), d = Math.abs(profileCopy(x, b, p) - profile(x, p)); if (d > best.d) best = {x, d}; }
  return best;
}
// The periodic part recovered from any f with f(λx) = λ^α f(x): P(t) = λ^(−αt) f(λ^t). It has period 1.
export const recoverPeriodic = (f, t, {lambda = LAMBDA, alpha = PROFILE.alpha} = {}) => lambda ** (-alpha * t) * f(lambda ** t);
// The complex exponents of x^α P(log_λ x) when P has the Fourier terms e^(2πimt), |m| ≤ mMax: α + 2πim / ln λ.
export const complexExponents = (alpha, lambda, mMax = 1) => Array.from({length: 2 * mMax + 1}, (_, k) => ({re: alpha, im: 2 * Math.PI * (k - mMax) / Math.log(lambda)}));
// The real part of c · x^(re + i·im) for a real x > 0: x^re (Re c cos(im ln x) − Im c sin(im ln x)).
export const complexPower = (x, {re, im}, [cr, ci] = [1, 0]) => x ** re * (cr * Math.cos(im * Math.log(x)) - ci * Math.sin(im * Math.log(x)));

// ---------- all three ----------
export const OBJECTS = ['spiral', 'cantor', 'profile'];
// The mismatch of the object with its copy zoomed by b, a number from 0 (exact copy) to at most 1.
export function mismatch(kind, b, {turned = false, n = 12} = {}) {
  if (kind === 'spiral') return spiralMismatch(b, {turned});
  if (kind === 'cantor') return cantorMismatch(b, n).d;
  return profileMismatch(b);
}
// The curve of the mismatch against u = log₃ b, for u = 0 … uMax in `steps` steps. For the Cantor set and the
// profile the mismatch repeats with period 1 in u, so only one period is computed.
export function mismatchCurve(kind, {turned = false, uMax = U_MAX, steps = 320, n = 12} = {}) {
  const period = new Map(), out = [];
  for (let i = 0; i <= steps; i++) {
    const u = uMax * i / steps, key = Math.round((u - Math.floor(u)) * 1e6);
    if (kind === 'spiral') { out.push([u, spiralMismatch(zoomOf(u), {turned})]); continue; }
    if (!period.has(key)) period.set(key, mismatch(kind, zoomOf(u - Math.floor(u)), {n}));
    out.push([u, period.get(key)]);
  }
  return out;
}

// ---------- one zoom factor λ, any λ ----------
// f(x) = x^α (1 + A cos(2π ln x / ln λ)): the profile with the zoom factor λ in place of 3. It satisfies
// f(λx) = λ^α f(x), and it is the sum of the three powers x^α and (A/2) x^(α ± iω) with ω = 2π / ln λ.
export const logPeriodic = (x, {alpha = PROFILE.alpha, amp = PROFILE.amp, lambda = LAMBDA} = {}) =>
  x ** alpha * (1 + amp * Math.cos(2 * Math.PI * Math.log(x) / Math.log(lambda)));
