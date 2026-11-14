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
// Returns the smooth escape count nu and a distance estimate de = |z| ln|z| / |dz|, where dz is the
// derivative of zₙ with respect to the pixel. This is G / |G′| for the Green's function G of the set. Near a
// connected set, Koebe's quarter theorem puts the true distance between about half and twice this value.
export const BAILOUT = 1e6; // on |z|²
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
      const nu = n + 1 - Math.log(.5 * Math.log(r2) / Math.log(1000)) / Math.log(d), dd = dx * dx + dy * dy;
      return {escaped: true, n: n + 1, nu, de: dd > 1e30 || !(dd > 0) ? 0 : Math.sqrt(r2 / dd) * .5 * Math.log(r2)};
    }
  }
  return {escaped: false, n: maxIter, nu: maxIter, de: 0};
}
// Ink on paper: the bounded set is solid, the set's edge is a line of roughly 1.5 pixels,
// and the outside carries a faint wash that deepens towards the set.
export const INK = [45, 87, 166], SHEET = [255, 254, 250];
export function shade(s, pixel) {
  if (!s.escaped) return INK;
  const wash = .24 * (1 - Math.exp(-.05 * s.nu)), t = Math.min(1, Math.max(0, s.de / (1.5 * pixel)));
  const edge = 1 - t * t * (3 - 2 * t), k = wash + (1 - wash) * edge * .92;
  return SHEET.map((v, i) => v + (INK[i] - v) * k);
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
