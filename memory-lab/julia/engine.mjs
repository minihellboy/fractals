// Iteration of z ↦ z^d + c on the complex plane. A complex number is [re, im].
import {seededRandom} from '../engine.mjs';

export const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
export const sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
export const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
export const div = (a, b) => { const q = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / q, (a[1] * b[0] - a[0] * b[1]) / q]; };
export const scale = (a, k) => [a[0] * k, a[1] * k];
export const abs = a => Math.hypot(a[0], a[1]);
export const arg = a => Math.atan2(a[1], a[0]);
export const polar = (r, t) => [r * Math.cos(t), r * Math.sin(t)];
export function pow(z, d) { let r = [1, 0]; for (let k = 0; k < d; k++) r = mul(r, z); return r; }
// Principal square root: the one with non-negative real part.
export function sqrt(a) {
  const r = abs(a), re = Math.sqrt((r + a[0]) / 2), im = Math.sqrt(Math.max(0, (r - a[0]) / 2));
  return [re, a[1] < 0 ? -im : im];
}
// All d-th roots of a.
export function roots(a, d) {
  const r = abs(a) ** (1 / d), t = arg(a);
  return Array.from({length: d}, (_, k) => polar(r, (t + 2 * Math.PI * k) / d));
}

export const step = (z, c, d = 2) => add(pow(z, d), c);
// Outside this radius |z^d + c| > |z|, so the orbit can only grow. For d = 2 it is max(2, |c|).
export const escapeRadius = (c, d = 2) => Math.max(abs(c), 2 ** (1 / (d - 1)));
// z₀, z₁, …, at most n steps, stopping once the orbit has left the escape radius far behind.
export function orbit(z0, c, n, d = 2) {
  const out = [z0]; let z = z0;
  for (let k = 0; k < n; k++) { z = step(z, c, d); out.push(z); if (abs(z) > 1e6) break; }
  return out;
}
// The first n with |zₙ| beyond the escape radius, or null if there is none within maxIter steps.
export function escapeStep(z0, c, maxIter = 1000, d = 2) {
  const R = escapeRadius(c, d); let z = z0;
  if (abs(z) > R) return 0;
  for (let n = 1; n <= maxIter; n++) { z = step(z, c, d); if (abs(z) > R) return n; }
  return null;
}

// One pixel of an escape-time picture, mirrored exactly by the fragment shader in app.mjs.
// mode 'julia': the pixel is z₀ and c is fixed.  mode 'mandel': the pixel is c and z₀ = 0.
// Returns the smooth escape count nu, the Hubbard–Douady distance estimate de = |z| ln|z| / |dz| = G / |∇G|,
// the Douady–Hubbard Green's potential G and gradient norm |∇G|, and the strict Koebe–Schwarz bounds
// (1 − e^(−2G)) / (4|∇G|) ≤ dist(z, K) ≤ 2 sinh(G) / |∇G| that hold globally outside any connected set.
export const BAILOUT = 1e6; // on |z|²
export function koebeBoundsFromPotential(de, G) {
  if (!(de > 0) || !Number.isFinite(de)) return {koebeLo: 0, deHalf: 0, koebeHi: 0};
  const loRatio = G > 1e-8 ? -Math.expm1(-2 * G) / (4 * G) : .5 * (1 - G);
  const hiRatio = G > 1e-6 ? 2 * Math.sinh(G) / G : 2 + G * G / 3;
  return {koebeLo: de * loRatio, deHalf: .5 * de, koebeHi: de * hiRatio};
}
export function sample(p, {mode = 'julia', c = [0, 0], d = 2, maxIter = 300} = {}) {
  const mandel = mode === 'mandel';
  let zx = mandel ? 0 : p[0], zy = mandel ? 0 : p[1], dx = mandel ? 0 : 1, dy = 0;
  const cx = mandel ? p[0] : c[0], cy = mandel ? p[1] : c[1];
  for (let n = 0; n < maxIter; n++) {
    let px = zx, py = zy; // z^(d−1)
    for (let k = 2; k < d; k++) { const t = px * zx - py * zy; py = px * zy + py * zx; px = t; }
    const ndx = d * (px * dx - py * dy) + (mandel ? 1 : 0); dy = d * (px * dy + py * dx); dx = ndx;
    const nzx = px * zx - py * zy + cx; zy = px * zy + py * zx + cy; zx = nzx;
    const r2 = zx * zx + zy * zy;
    if (r2 > BAILOUT) {
      const steps = n + 1, logR = .5 * Math.log(r2), dd = dx * dx + dy * dy;
      const nu = steps - Math.log(logR / Math.log(1000)) / Math.log(d);
      const de = dd > 1e30 || !(dd > 0) ? 0 : Math.sqrt(r2 / dd) * logR;
      const G = Math.exp(Math.log(logR) - steps * Math.log(d));
      const gradG = de > 0 ? G / de : 0;
      const {koebeLo, deHalf, koebeHi} = koebeBoundsFromPotential(de, G);
      return {escaped: true, n: steps, nu, de, G, gradG, koebeLo, deHalf, koebeHi};
    }
  }
  return {escaped: false, n: maxIter, nu: maxIter, de: 0, G: 0, gradG: 0, koebeLo: 0, deHalf: 0, koebeHi: 0};
}
// Ink on paper: the bounded set is solid, the set's edge is a line of roughly 1.5 pixels
// (the Minkowski ε-neighborhood captured by the distance estimate), and the outside carries a wash.
// With filter: false, the distance-based filament filter is switched off (naive point sampling).
export const INK = [45, 87, 166], SHEET = [255, 254, 250];
export function shade(s, pixel, {filter = true} = {}) {
  if (!s.escaped) return INK;
  const wash = .24 * (1 - Math.exp(-.05 * s.nu));
  if (!filter) return SHEET.map((v, i) => v + (INK[i] - v) * wash);
  const t = Math.min(1, Math.max(0, s.de / (1.5 * pixel)));
  const edge = 1 - t * t * (3 - 2 * t), k = wash + (1 - wash) * edge * .92;
  return SHEET.map((v, i) => v + (INK[i] - v) * k);
}
// Exact Euclidean distances for the two analytic benchmark Julia sets: c = 0 (unit disc) and c = −2 (interval [−2, 2]).
export const exactUnitDiskDistance = ([x, y]) => Math.max(0, Math.hypot(x, y) - 1);
export const exactChebyshevDistance = ([x, y]) => Math.hypot(x - Math.max(-2, Math.min(2, x)), y);
// Analytic comparison along the real axis x > 2 of the Chebyshev slit c = −2, where x = 2 cosh G.
// Proves that ½ G/|∇G| exceeds the true distance by the exact factor (G/2)/tanh(G/2) > 1 for every x > 2,
// while the Koebe bound (1 − e^(−2G))/(4|∇G|) stays strictly below it by (1 + e^(−G))²/4 ∈ (¼, 1).
export function exactChebyshevMetrics(x) {
  const G = Math.acosh(Math.max(1, x / 2));
  const truth = Math.max(0, x - 2);
  const gradG = G > 0 ? 1 / (2 * Math.sinh(G)) : Infinity;
  const de = G > 0 ? 2 * G * Math.sinh(G) : 0;
  const {koebeLo, deHalf, koebeHi} = koebeBoundsFromPotential(de, G);
  return {x, G, gradG, truth, de, koebeLo, deHalf, koebeHi,
    koebeRatio: truth > 0 ? koebeLo / truth : 1,
    halfRatio: truth > 0 ? deHalf / truth : 1,
    schwarzRatio: truth > 0 ? koebeHi / truth : 4};
}
// Deterministic 2D sphere tracing along a ray p(t) = origin + t · dir using one of three step rules:
// 'koebe' (strict lower bound), 'half' (textbook ½ G/|∇G|), or 'raw' (G/|∇G|).
// Flags any step whose disk illegally penetrates the filled set (e.g. far-field overshoot or Cantor-dust saddles).
export function sphereTrace2D(origin, dir, {mode = 'julia', c = [0, 0], d = 2, maxIter = 400, rule = 'koebe', maxSteps = 48, eps = 1e-3, maxDist = 8} = {}) {
  const len = Math.hypot(dir[0], dir[1]) || 1;
  const ux = Math.abs(dir[0] / len) < 1e-12 ? 0 : dir[0] / len;
  const uy = Math.abs(dir[1] / len) < 1e-12 ? 0 : dir[1] / len;
  const u = [ux, uy];
  const exactKnown = mode === 'julia' && d === 2 && ((c[0] === -2 && c[1] === 0) || (c[0] === 0 && c[1] === 0));
  const exactDist = p => (c[0] === -2 ? exactChebyshevDistance(p) : exactUnitDiskDistance(p));
  const steps = [];
  let t = 0, hit = false, overshot = false;
  for (let i = 0; i < maxSteps && t < maxDist; i++) {
    const p = [origin[0] + u[0] * t, origin[1] + u[1] * t];
    const s = sample(p, {mode, c, d, maxIter});
    if (!s.escaped) { overshot = i > 0; hit = true; steps.push({p, t, r: 0, G: 0, gradG: 0, penetrated: overshot}); break; }
    const r = rule === 'koebe' ? s.koebeLo : rule === 'half' ? s.deHalf : s.de;
    // Verify whether the claimed empty disk B(p, r) illegally penetrates K:
    // check exact Euclidean distance where known, and sample 24 points along the ray chord for zero-area filaments.
    let penetrated = exactKnown && r > exactDist(p) + 1e-5;
    if (!penetrated && r > eps) {
      for (let k = 1; k <= 24; k++) {
        const q = [p[0] + u[0] * r * (k / 24), p[1] + u[1] * r * (k / 24)];
        const sq = sample(q, {mode, c, d, maxIter});
        if (!sq.escaped || (k < 24 && sq.koebeLo < Math.min(eps, r / 48))) { penetrated = true; break; }
      }
    }
    if (penetrated) overshot = true;
    steps.push({p, t, r, G: s.G, gradG: s.gradG, penetrated});
    if (r < eps) { hit = true; break; }
    t += r;
  }
  return {steps, hit, overshot, distance: t};
}

// ---------- Quadratic maps: z² + c ----------
// The fixed points solve z² − z + c = 0. β is the one with the larger multiplier 2z; it is never attracting.
export function fixedPoints(c) {
  const root = sqrt([1 - 4 * c[0], -4 * c[1]]);
  const beta = [(1 + root[0]) / 2, root[1] / 2], alpha = [(1 - root[0]) / 2, -root[1] / 2];
  return {alpha, beta, lambdaAlpha: scale(alpha, 2), lambdaBeta: scale(beta, 2)};
}
// c for which the fixed point α has multiplier μ. |μ| < 1 traces the main cardioid.
export const cardioid = mu => sub(scale(mu, .5), scale(mul(mu, mu), .25));
export function inCardioid(c) {
  const x = c[0] - .25, q = x * x + c[1] * c[1];
  return q * (q + x) < c[1] * c[1] / 4;
}
export const inPeriod2Disc = c => Math.hypot(c[0] + 1, c[1]) < .25;
// What becomes of the critical point 0. One of
//   {type: 'escapes', n}                         the orbit leaves the escape radius at step n
//   {type: 'cycle', period, multiplier, abs}     it converges to an attracting cycle
//   {type: 'bounded'}                            it stays bounded and no attracting cycle was found
export function criticalFate(c, {d = 2, maxIter = 4000, maxPeriod = 256, tolerance = 1e-9} = {}) {
  const R = escapeRadius(c, d); let z = [0, 0];
  for (let n = 1; n <= maxIter; n++) { z = step(z, c, d); if (abs(z) > R) return {type: 'escapes', n}; }
  const anchor = z; let multiplier = [1, 0];
  for (let p = 1; p <= maxPeriod; p++) {
    multiplier = mul(multiplier, scale(pow(z, d - 1), d)); z = step(z, c, d);
    if (abs(z) > R) return {type: 'escapes', n: maxIter + p};
    if (abs(sub(z, anchor)) < tolerance) return abs(multiplier) < 1 - 1e-7 ? {type: 'cycle', period: p, multiplier, abs: abs(multiplier)} : {type: 'bounded'};
  }
  return {type: 'bounded'};
}
// Newton's method on c ↦ f_c^p(0): the centre of a hyperbolic component of period p near c0,
// where the critical point itself is periodic.
export function centre(c0, period, d = 2) {
  let c = c0;
  for (let k = 0; k < 60; k++) {
    let z = [0, 0], w = [0, 0];
    for (let n = 0; n < period; n++) { w = add(mul(scale(pow(z, d - 1), d), w), [1, 0]); z = step(z, c, d); }
    const move = div(z, w); c = sub(c, move);
    if (abs(move) < 1e-15) break;
  }
  return c;
}
// The Julia set as an iterated function system: apply a randomly chosen inverse branch, again and again.
// For d = 2 the branches are w ↦ +√(w − c) and w ↦ −√(w − c). points holds x₁ … xₙ.
export function backwardOrbit(c, n, {start = [1, 1], seed = 2026, d = 2, burn = 0} = {}) {
  const random = seededRandom(seed), points = new Float64Array(2 * n);
  let z = start;
  for (let k = -burn; k < n; k++) {
    z = roots(sub(z, c), d)[Math.floor(random() * d)];
    if (k >= 0) { points[2 * k] = z[0]; points[2 * k + 1] = z[1]; }
  }
  return points;
}
// Ruelle, Repellers for real analytic maps (1982): for the map z^d + c with small |c| the Hausdorff dimension
// of the Julia set is 1 + |c|² / (4 log d), up to terms of higher order in c.
export const ruelle = (c, d = 2) => 1 + (c[0] * c[0] + c[1] * c[1]) / (4 * Math.log(d));
// A Misiurewicz point: the orbit of 0 under z² + c lands on a cycle after one or more steps, and never
// returns to 0. Returns the number of steps before the cycle, the period, and the multiplier of the cycle
// (the product of 2z over its points), or null if the orbit does not land on a cycle within the limits.
// The cycle repels, so rounding errors grow: the answer is reliable only for parameters that a computer
// holds exactly, such as c = i and c = −2.
export function landing(c, {maxSteps = 60, tolerance = 1e-9} = {}) {
  const seen = [[0, 0]];
  for (let n = 1; n <= maxSteps; n++) {
    const z = step(seen[n - 1], c, 2);
    if (abs(z) > 4) return null;
    for (let k = 0; k < n; k++) if (abs(sub(z, seen[k])) < tolerance) {
      if (k === 0) return null;   // 0 itself is periodic: a centre, not a Misiurewicz point
      let multiplier = [1, 0];
      for (let j = k; j < n; j++) multiplier = mul(multiplier, scale(seen[j], 2));
      return {preperiod: k, period: n - k, multiplier};
    }
    seen.push(z);
  }
  return null;
}
