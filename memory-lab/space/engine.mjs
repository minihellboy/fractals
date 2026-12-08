// Iterated function systems of affine maps of space, and the distance estimates used to draw solids.
// A map is twelve numbers [a11, a12, a13, a21, a22, a23, a31, a32, a33, t1, t2, t3]:  x ↦ A·x + t.
import {seededRandom} from '../engine.mjs';

export const identity3 = [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0];
export const apply3 = (m, [x, y, z]) => [
  m[0] * x + m[1] * y + m[2] * z + m[9],
  m[3] * x + m[4] * y + m[5] * z + m[10],
  m[6] * x + m[7] * y + m[8] * z + m[11]
];
// compose3(m, n) is m ∘ n: n acts first.
export function compose3(m, n) {
  const out = new Array(12);
  for (let i = 0; i < 3; i++) {
    for (let j = 0; j < 3; j++) out[3 * i + j] = m[3 * i] * n[j] + m[3 * i + 1] * n[3 + j] + m[3 * i + 2] * n[6 + j];
    out[9 + i] = m[3 * i] * n[9] + m[3 * i + 1] * n[10] + m[3 * i + 2] * n[11] + m[9 + i];
  }
  return out;
}
export const det3 = m => m[0] * (m[4] * m[8] - m[5] * m[7]) - m[1] * (m[3] * m[8] - m[5] * m[6]) + m[2] * (m[3] * m[7] - m[4] * m[6]);
// Singular values of the linear part, largest first: square roots of the eigenvalues of AᵀA,
// found with the trigonometric formula for a symmetric 3 × 3 matrix.
export function singularValues3(m) {
  const s = (i, j) => m[i] * m[j] + m[3 + i] * m[3 + j] + m[6 + i] * m[6 + j];
  const a = s(0, 0), b = s(1, 1), c = s(2, 2), d = s(0, 1), e = s(0, 2), f = s(1, 2);
  const off = d * d + e * e + f * f, q = (a + b + c) / 3;
  let eigen;
  if (off < 1e-24) eigen = [a, b, c];
  else {
    const p = Math.sqrt(((a - q) ** 2 + (b - q) ** 2 + (c - q) ** 2 + 2 * off) / 6);
    const A = (a - q) / p, B = (b - q) / p, C = (c - q) / p, D = d / p, E = e / p, F = f / p;
    const half = (A * (B * C - F * F) - D * (D * C - F * E) + E * (D * F - B * E)) / 2;
    const phi = Math.acos(Math.max(-1, Math.min(1, half))) / 3;
    const big = q + 2 * p * Math.cos(phi), small = q + 2 * p * Math.cos(phi + 2 * Math.PI / 3);
    eigen = [big, 3 * q - big - small, small];
  }
  return eigen.map(v => Math.sqrt(Math.max(0, v))).sort((x, y) => y - x);
}
export const ratio3 = m => singularValues3(m)[0];
// A similarity scales every distance by the same factor: all three singular values agree.
export function isSimilarity3(m, tolerance = 1e-6) {
  const [big, , small] = singularValues3(m);
  return big > 0 && big - small <= tolerance * Math.max(1, big);
}
export const contractionRatio3 = maps => Math.max(...maps.map(ratio3));
export const isContractive3 = maps => maps.length > 0 && maps.every(m => ratio3(m) < 1 - 1e-9);
// Moran's equation Σ rᵢ^s = 1, exactly as in the plane. Defined only when every map is a similarity;
// it equals the Hausdorff dimension under the open set condition.
export function similarityDimension3(maps) {
  if (!maps.length || !maps.every(m => isSimilarity3(m))) return null;
  const r = maps.map(ratio3);
  if (r.some(x => x <= 0 || x >= 1)) return null;
  if (maps.length === 1) return 0;
  let lo = 0, hi = 64;
  for (let k = 0; k < 200; k++) { const mid = (lo + hi) / 2; if (r.reduce((sum, x) => sum + x ** mid, 0) > 1) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}
// The fraction of volume the copies keep at each step: Σ |det Aᵢ|, which is Σ rᵢ³ for similarities.
// It is below 1 exactly when the similarity dimension is below 3.
export const volumeFactor = maps => maps.reduce((sum, m) => sum + Math.abs(det3(m)), 0);
// Chaos-game probabilities proportional to the volume factor |det A|, with a floor so that
// flattened maps (a tree's trunk) are still chosen.
export function weights3(maps) {
  const volumes = maps.map(m => Math.abs(det3(m))), total = volumes.reduce((a, b) => a + b, 0);
  if (total < 1e-12) return maps.map(() => 1 / maps.length);
  const floored = volumes.map(v => Math.max(v, .03 * total)), sum = floored.reduce((a, b) => a + b, 0);
  return floored.map(v => v / sum);
}
// x₀, then xₖ = T_{iₖ}(xₖ₋₁) with iₖ random. points holds x₁ … xₙ. code[k] = last + 32·previous map index:
// the first two digits of the address of the piece that point k lies in. The orbit is computed in double
// precision and stored in single precision for the graphics card; pass Store: Float64Array to keep all of it.
export function chaosGame3(maps, n, {start = [.5, .5, .5], seed = 2026, burn = 40, probabilities = weights3(maps), Store = Float32Array} = {}) {
  const random = seededRandom(seed), points = new Store(3 * n), code = new Uint16Array(n);
  let [x, y, z] = start, last = 0, previous = 0;
  for (let step = -burn; step < n; step++) {
    let p = random(), i = maps.length - 1;
    for (let k = 0; k < maps.length; k++) { p -= probabilities[k]; if (p < 0) { i = k; break; } }
    const m = maps[i];
    const nx = m[0] * x + m[1] * y + m[2] * z + m[9], ny = m[3] * x + m[4] * y + m[5] * z + m[10];
    z = m[6] * x + m[7] * y + m[8] * z + m[11]; x = nx; y = ny; previous = last; last = i;
    if (step >= 0) { points[3 * step] = x; points[3 * step + 1] = y; points[3 * step + 2] = z; code[step] = last + 32 * previous; }
  }
  return {points, code};
}
// Centre and radius of a ball that holds the attractor. Systems that live in the unit cube are shown in
// the cube; with `fit`, or when the attractor leaves the cube, the ball is fitted to a random orbit.
export function bounds3(maps, fit = false) {
  const unit = {centre: [.5, .5, .5], radius: Math.sqrt(3) / 2};
  if (!isContractive3(maps)) return unit;
  const {points} = chaosGame3(maps, 8000, {burn: 80, seed: 7});
  const lo = [Infinity, Infinity, Infinity], hi = [-Infinity, -Infinity, -Infinity];
  for (let i = 0; i < points.length; i += 3) for (let k = 0; k < 3; k++) { lo[k] = Math.min(lo[k], points[i + k]); hi[k] = Math.max(hi[k], points[i + k]); }
  const inUnit = lo.every(v => v > -.02) && hi.every(v => v < 1.02);
  if ((inUnit && !fit) || !hi.every(Number.isFinite)) return unit;
  const centre = lo.map((v, k) => (v + hi[k]) / 2);
  return {centre, radius: Math.hypot(hi[0] - lo[0], hi[1] - lo[1], hi[2] - lo[2]) / 2};
}

// ---------- Shadows of the Sierpiński tetrahedron along whole-number directions ----------
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; };
// Two whole-number vectors p and q, both at a right angle to w, with p × q = w (w divided by the common factor of its
// entries). The map x ↦ (p·x, q·x) then sends the grid ℤ³ onto the grid ℤ², and two points have the same image
// exactly when they differ by a multiple of w: it is the shadow along w, written in grid coordinates.
export function planeAcross(w) {
  const g = gcd(gcd(w[0], w[1]), w[2]); if (!g) return null;
  const [a, b, c] = w.map(v => v / g), m = Math.ceil(Math.hypot(a, b, c)), list = [];
  for (let x = -m; x <= m; x++) for (let y = -m; y <= m; y++) for (let z = -m; z <= m; z++) if ((x || y || z) && x * a + y * b + z * c === 0) list.push([x, y, z]);
  for (const p of list) for (const q of list) if (p[1] * q[2] - p[2] * q[1] === a && p[2] * q[0] - p[0] * q[2] === b && p[0] * q[1] - p[1] * q[0] === c) return [p, q];
  return null;
}
// The shadow of the tetrahedron along w is the attractor of four maps x ↦ ½(x + d) of the plane, one for the shadow d
// of each corner. This reads off what kind of set it is, where whole numbers decide:
//   'gasket'  two corners share a shadow, three maps are left, and the shadow is a Sierpiński gasket;
//   'solid'   in the coordinates of the grid that the four shadows span, they leave the four different pairs of
//             remainders on division by 2. Every grid point is then one of them plus twice a grid point, so copies
//             of the shadow shifted along the grid cover the plane, and its area is positive;
//   null      neither: this test does not decide. (Almost every direction casts a shadow of area zero.)
export function tetraShadow(w, corners = [[0, 0, 0], [1, 1, 0], [1, 0, 1], [0, 1, 1]]) {
  const plane = planeAcross(w); if (!plane) return null;
  const dot = (u, v) => u[0] * v[0] + u[1] * v[1] + u[2] * v[2];
  const digits = corners.map(v => { const d = v.map((x, k) => x - corners[0][k]); return [dot(plane[0], d), dot(plane[1], d)]; });
  if (new Set(digits.map(String)).size < 4) return new Set(digits.map(String)).size === 3 ? 'gasket' : null;
  // A basis (g, h), (0, k) of the grid spanned by the digits: Euclid's algorithm on the first coordinates.
  const rows = digits.slice(1).map(d => [...d]);
  for (;;) {
    const live = rows.filter(r => r[0] !== 0).sort((r, s) => Math.abs(r[0]) - Math.abs(s[0]));
    if (live.length <= 1) break;
    for (const r of live.slice(1)) { const f = Math.trunc(r[0] / live[0][0]); r[0] -= f * live[0][0]; r[1] -= f * live[0][1]; }
  }
  const pivot = rows.find(r => r[0] !== 0), k = rows.filter(r => r[0] === 0).reduce((n, r) => gcd(n, r[1]), 0);
  if (!pivot || !k) return null;
  const parity = digits.map(d => { const first = d[0] / pivot[0], second = (d[1] - first * pivot[1]) / k; return `${((first % 2) + 2) % 2},${((second % 2) + 2) % 2}`; });
  return new Set(parity).size === 4 ? 'solid' : null;
}

// ---------- The Menger sponge in the unit cube ----------
// A point is in the sponge exactly when it has base-3 expansions in which no position carries two 1s.
// To `levels` digits; points on the faces of the grid are given the benefit of either expansion.
export function inMenger([x, y, z], levels = 12, slack = 1e-9) {
  if (Math.min(x, y, z) < -slack || Math.max(x, y, z) > 1 + slack) return false;
  let p = [x, y, z].map(v => Math.min(1, Math.max(0, v)));
  for (let k = 0; k < levels; k++) {
    let ones = 0;
    p = p.map(v => {
      const t = v * 3, digit = Math.min(2, Math.floor(t + slack)), rest = t - digit;
      // A coordinate on a grid face reads as 1.000… or 0.222…; only a strict interior counts as the digit 1.
      if (digit === 1 && rest > slack && rest < 1 - slack) ones++;
      return Math.min(1, Math.max(0, rest));
    });
    if (ones >= 2) return false;
  }
  return true;
}
// Stage n of the unit cube: 20ⁿ cubes of side 3⁻ⁿ.
export const mengerVolume = n => (20 / 27) ** n;
export const mengerArea = n => 2 * (20 / 9) ** n + 4 * (8 / 9) ** n;

// ---------- Distance estimates (mirrors of the fragment shader, in unit-cube coordinates) ----------
// Signed distance to the cube [−1, 1]³.
export function boxDistance([x, y, z]) {
  const dx = Math.abs(x) - 1, dy = Math.abs(y) - 1, dz = Math.abs(z) - 1;
  return Math.hypot(Math.max(dx, 0), Math.max(dy, 0), Math.max(dz, 0)) + Math.min(Math.max(dx, dy, dz), 0);
}
// Fold into the chamber x ≥ y ≥ z ≥ 0, undo the corner map or the edge map, repeat; then the cube.
// Folds are 1-Lipschitz and each round expands by 3, so the result never exceeds the true distance.
export function mengerDE(p, n = 5) {
  let [x, y, z] = p.map(v => 2 * v - 1), s = 1;
  for (let i = 0; i < n; i++) {
    x = Math.abs(x); y = Math.abs(y); z = Math.abs(z);
    if (x < y) [x, y] = [y, x];
    if (x < z) [x, z] = [z, x];
    if (y < z) [y, z] = [z, y];
    x = 3 * x - 2; y = 3 * y - 2; z = 3 * z - 2;
    if (z < -1) z += 2;
    s *= 3;
  }
  return boxDistance([x, y, z]) / (2 * s);
}
// The Sierpiński tetrahedron on the cube corners (0,0,0), (1,1,0), (1,0,1), (0,1,1).
// Three reflections carry its four pieces onto one; the final shape is the solid tetrahedron,
// measured by its four face planes (a lower bound for the distance to it).
export function tetraDE(p, n = 9) {
  let [x, y, z] = p.map(v => 1 - 2 * v), s = 1;
  for (let i = 0; i < n; i++) {
    if (x + y < 0) [x, y] = [-y, -x];
    if (x + z < 0) [x, z] = [-z, -x];
    if (y + z < 0) [y, z] = [-z, -y];
    x = 2 * x - 1; y = 2 * y - 1; z = 2 * z - 1;
    s *= 2;
  }
  return (Math.max(-x - y - z, -x + y + z, x - y + z, x + y - z) - 1) / Math.sqrt(3) / (2 * s);
}
// White and Nylander's power rule in spherical coordinates: radius to the n-th power, both angles times n.
export function bulbPower([x, y, z], n) {
  const r = Math.hypot(x, y, z); if (r === 0) return [0, 0, 0];
  const theta = Math.acos(Math.max(-1, Math.min(1, z / r))) * n, phi = Math.atan2(y, x) * n, rn = r ** n;
  return [rn * Math.sin(theta) * Math.cos(phi), rn * Math.sin(theta) * Math.sin(phi), rn * Math.cos(theta)];
}
export const BULB_SCALE = 2.4; // the unit cube shows the ball of radius 1.2 about the origin
// True when the orbit of 0 under x ↦ xⁿ + c has not left the ball of radius 2 after `iterations` steps.
export function inBulb(c, n = 8, iterations = 24) {
  let v = [0, 0, 0];
  for (let i = 0; i < iterations; i++) { const w = bulbPower(v, n); v = [w[0] + c[0], w[1] + c[1], w[2] + c[2]]; if (Math.hypot(...v) > 2) return false; }
  return true;
}
// The estimate ½ r ln r / r′ with r′ ← n rⁿ⁻¹ r′ + 1. A heuristic carried over from the complex plane, not a bound.
export function bulbDE(p, n = 8, iterations = 10) {
  const c = p.map(v => (v - .5) * BULB_SCALE);
  let v = c, dr = 1, r = Math.hypot(...v);
  for (let i = 0; i < iterations && r <= 2; i++) {
    dr = n * r ** (n - 1) * dr + 1;
    const w = bulbPower(v, n); v = [w[0] + c[0], w[1] + c[1], w[2] + c[2]]; r = Math.hypot(...v);
  }
  return r <= 2 ? 0 : .5 * Math.log(r) * r / dr / BULB_SCALE;
}

// ---------- Dimension four: Hamilton's quaternions ℍ and Segre's bicomplex numbers 𝔹 ----------
// A quaternion q = (w, x, y, z) = w + x i + y j + z k has multiplicative norm |a b| = |a| |b|
// but does not commute. Because v × v = 0, squaring stays compact: q² = (w² − |v|², 2 w v).
export const qNorm2 = ([w, x, y, z]) => w * w + x * x + y * y + z * z;
export const qConj = ([w, x, y, z]) => [w, -x, -y, -z];
export const qMul = ([aw, ax, ay, az], [bw, bx, by, bz]) => [
  aw * bw - ax * bx - ay * by - az * bz,
  aw * bx + ax * bw + ay * bz - az * by,
  aw * by - ax * bz + ay * bw + az * bx,
  aw * bz + ax * by - ay * bx + az * bw
];
export const qSqr = ([w, x, y, z]) => [w * w - (x * x + y * y + z * z), 2 * w * x, 2 * w * y, 2 * w * z];

// The exact 4 × 4 real Jacobian of q ↦ q² + c is the linear operator h ↦ q h + h q.
// Columns are images of the basis (1, i, j, k). Because orthogonal pure quaternions anticommute,
// its singular values are {2|q|, 2|q|, 2|Re q|, 2|Re q|}: operator norm 2|q|, det = 16|q|²(Re q)².
export function quatJacobian4x4(q) {
  const basis = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]];
  const cols = basis.map(e => { const a = qMul(q, e), b = qMul(e, q); return [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3]]; });
  return [0, 1, 2, 3].map(r => [0, 1, 2, 3].map(c => cols[c][r]));
}
export function quatJacobianSingularValues(q) {
  const r = Math.sqrt(qNorm2(q)), w = Math.abs(q[0]);
  return [2 * r, 2 * r, 2 * w, 2 * w];
}
// Inner automorphism q ↦ u q u⁻¹ for a unit quaternion u = cos(θ/2) + sin(θ/2) v̂_c commuting with c.
// Fixes c and rotates the 2-plane orthogonal to span{1, c} by θ, proving SO(2) symmetry of every K_c ⊂ ℍ.
export function quatRotateAut(q, c, theta) {
  const vLen = Math.hypot(c[1], c[2], c[3]);
  const axis = vLen > 1e-12 ? [c[1] / vLen, c[2] / vLen, c[3] / vLen] : [1, 0, 0];
  const half = theta / 2, cs = Math.cos(half), sn = Math.sin(half);
  const u = [cs, sn * axis[0], sn * axis[1], sn * axis[2]];
  return qMul(qMul(u, q), qConj(u));
}

// Map a 3D slice coordinate p into 4D according to the chosen hyperplane orientation:
// 0: z-slice (p.x, p.y, p.z, wSlice)   1: real-slice (wSlice, p.x, p.y, p.z)   2: 45° tilted (w, z) hyperplane
export function slicePoint4D([px, py, pz], wSlice = 0, sliceMode = 0) {
  if (sliceMode === 1) return [wSlice, px, py, pz];
  if (sliceMode === 2) {
    const s = Math.SQRT1_2;
    return [px * s - wSlice * s, py, pz, px * s + wSlice * s];
  }
  return [px, py, pz, wSlice];
}
export const QUAT_SCALE = 3.0;
export const QUAT_DEFAULT_C = [-0.2, 0.6, 0.2, 0.2];
// Raw world-space 4D quaternion Julia distance estimate (operator-norm squared bound md2 *= 4 * mz2).
// Returns {d, trap} where trap = [min|q.x|, min|q.y|, min|q.z|, min|q|²].
export function quatJuliaSDF(p, c = QUAT_DEFAULT_C, wSlice = 0, iterations = 16, sliceMode = 0) {
  let q = slicePoint4D(p, wSlice, sliceMode);
  let mz2 = qNorm2(q), md2 = 1;
  let tx = Math.abs(q[0]), ty = Math.abs(q[1]), tz = Math.abs(q[2]), tw = mz2;
  for (let i = 0; i < iterations; i++) {
    md2 *= 4 * mz2;
    const n = qSqr(q);
    q = [n[0] + c[0], n[1] + c[1], n[2] + c[2], n[3] + c[3]];
    mz2 = qNorm2(q);
    if (Math.abs(q[0]) < tx) tx = Math.abs(q[0]);
    if (Math.abs(q[1]) < ty) ty = Math.abs(q[1]);
    if (Math.abs(q[2]) < tz) tz = Math.abs(q[2]);
    if (mz2 < tw) tw = mz2;
    if (mz2 > 16) break;
  }
  const d = mz2 <= 16 ? 0 : .25 * Math.sqrt(mz2 / Math.max(md2, 1e-18)) * Math.log(mz2);
  return {d, trap: [tx, ty, tz, tw]};
}
// Unit-cube mirror of the /space/ fragment shader for uShape == 3.
export function quatJuliaDE(p, c = QUAT_DEFAULT_C, wSlice = 0, iterations = 14) {
  const world = p.map(v => (v - .5) * QUAT_SCALE);
  return quatJuliaSDF(world, c, wSlice, iterations, 0).d / QUAT_SCALE;
}

// Segre's bicomplex numbers 𝔹 ≅ ℂ ⊕ ℂ: commutative with zero divisors, escaping Frobenius's theorem.
// Idempotent coordinates (ζ₁, ζ₂) satisfy |ζ₁|² + |ζ₂|² = 2|q|² (a √2-similarity of ℝ⁴),
// splitting q ↦ q² + c into two independent complex quadratic maps with a proved 4D Koebe lower bound.
export const bicomplexToIdempotent = ([a, b, c, d]) => [[a + d, b - c], [a - d, b + c]];
function complexKoebeDE([zx0, zy0], [cx, cy], iterations = 20) {
  let zx = zx0, zy = zy0, dx = 1, dy = 0, r2 = zx * zx + zy * zy;
  let minAbs = Math.sqrt(r2), minX = Math.abs(zx), minY = Math.abs(zy);
  let escaped = false, steps = 0;
  for (let i = 0; i < iterations; i++) {
    const ndx = 2 * (zx * dx - zy * dy); dy = 2 * (zx * dy + zy * dx); dx = ndx;
    const nzx = zx * zx - zy * zy + cx; zy = 2 * zx * zy + cy; zx = nzx;
    r2 = zx * zx + zy * zy; steps = i + 1;
    if (Math.abs(zx) < minX) minX = Math.abs(zx);
    if (Math.abs(zy) < minY) minY = Math.abs(zy);
    if (r2 < minAbs * minAbs) minAbs = Math.sqrt(r2);
    if (r2 > 256) { escaped = true; break; }
  }
  if (!escaped) return {d: 0, trap: [minX, minY, minAbs * minAbs]};
  const dd = dx * dx + dy * dy, logR = .5 * Math.log(r2);
  const de = dd > 0 ? Math.sqrt(r2 / dd) * logR : 0;
  const G = Math.exp(Math.log(logR) - steps * Math.LN2);
  const ratio = G > 1e-8 ? -Math.expm1(-2 * G) / (4 * G) : .5 * (1 - G);
  return {d: de * ratio, trap: [minX, minY, minAbs * minAbs]};
}
export function bicomplexJuliaSDF(p, c = QUAT_DEFAULT_C, wSlice = 0, iterations = 20, sliceMode = 0) {
  const q = slicePoint4D(p, wSlice, sliceMode);
  const [z1, z2] = bicomplexToIdempotent(q), [c1, c2] = bicomplexToIdempotent(c);
  const a = complexKoebeDE(z1, c1, iterations), b = complexKoebeDE(z2, c2, iterations);
  return {
    d: Math.SQRT1_2 * Math.hypot(a.d, b.d),
    trap: [Math.min(a.trap[0], b.trap[0]), Math.min(a.trap[1], b.trap[1]), Math.hypot(a.d, b.d), Math.min(a.trap[2], b.trap[2])]
  };
}

// ---------- Camera ----------
// The camera sits in direction `dir` from the centre, looking back at it. `right` never degenerates,
// so looking straight down an axis is as well defined as any other view.
export function cameraBasis(yawDegrees, pitchDegrees) {
  const y = yawDegrees * Math.PI / 180, p = pitchDegrees * Math.PI / 180, cp = Math.cos(p), sp = Math.sin(p), cy = Math.cos(y), sy = Math.sin(y);
  return {dir: [cp * cy, cp * sy, sp], right: [-sy, cy, 0], up: [-sp * cy, -sp * sy, cp]};
}
// Orthographic shadow of a point for that camera: coordinates along `right` and `up` about the centre.
export function shadow(p, basis, centre = [.5, .5, .5]) {
  const d = [p[0] - centre[0], p[1] - centre[1], p[2] - centre[2]];
  return [d[0] * basis.right[0] + d[1] * basis.right[1] + d[2] * basis.right[2], d[0] * basis.up[0] + d[1] * basis.up[1] + d[2] * basis.up[2]];
}
