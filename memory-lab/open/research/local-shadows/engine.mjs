// Local shadows and sums of finite sets: the numbers behind the figures. Pure functions only.

// The five linear forms of the page, on integer points [x, y].
export const FORMS = [
  {key: 'x', label: 'x', f: ([x]) => x},
  {key: 'y', label: 'y', f: ([, y]) => y},
  {key: 'sum', label: 'x + y', f: ([x, y]) => x + y},
  {key: 'diff', label: 'x − y', f: ([x, y]) => x - y},
  {key: 'x2y', label: 'x + 2y', f: ([x, y]) => x + 2 * y}
];

// The shadow ℓ(G) of a finite set of points, as a sorted list of distinct values.
export const shadow = (G, f) => [...new Set(G.map(f))].sort((a, b) => a - b);

// Sizes |ℓ(G)| for the five forms.
export function shadowSizes(G) {
  const out = {};
  for (const {key, f} of FORMS) out[key] = shadow(G, f).length;
  return out;
}

// log|(x − y)(G)| / log max |ℓ(G)| over the input forms; null when the maximum is 1.
export function countRatio(G, inputs = ['x', 'y', 'sum']) {
  const n = shadowSizes(G), m = Math.max(...inputs.map(k => n[k]));
  return m < 2 ? null : Math.log(n.diff) / Math.log(m);
}

// Shannon entropy (natural log) of the image of a weighted point list under f.
// points: [[x, y], …]; weights: positive numbers with sum 1.
export function entropy(points, weights, f) {
  const mass = new Map();
  points.forEach((p, i) => { const v = f(p); mass.set(v, (mass.get(v) || 0) + weights[i]); });
  let h = 0;
  for (const w of mass.values()) if (w > 0) h -= w * Math.log(w);
  return h;
}

// H(x − y) / max{H(x), H(y), H(x + y)}; null when the maximum is 0.
export function entropyRatio(points, weights) {
  const [fx, fy, fs, fd] = FORMS.map(F => F.f);
  const m = Math.max(entropy(points, weights, fx), entropy(points, weights, fy), entropy(points, weights, fs));
  return m <= 0 ? null : entropy(points, weights, fd) / m;
}

// The six pairs of different elements of {0, 1, 3} (Katz and Tao, a variant of an example of Ruzsa).
export const RUZSA = [[0, 1], [0, 3], [1, 0], [1, 3], [3, 0], [3, 1]];

// The lattice square {0, …, L − 1}².
export const square = L => Array.from({length: L * L}, (_, i) => [i % L, Math.floor(i / L)]);

// The 15-point weighting of Corollary 25a (EXTENDED in entropy_witness.py). For each difference d = −7, …, 7
// the point is ((s + d)/2, (s − d)/2) with s = 1 for odd d and s = 2 for even d; its mass depends on |d|.
const EXTENDED = [
  2242403344091781220234363782220630981826396890481700405890465527409072318069666394213n,
  281529510982081874509221739687245347585709932758549637332709369589304982703176628248n,
  2496591582353461709795353954012097770139425032025417280011150808773393233374831195n,
  219488800497020645224247366556362103558722764105451811278413905476563571475788n,
  973618338921002939510457534564738316694341607456369177132275061782063n,
  14055199099486919864791374428344360571686277339722155n,
  689774864147977348n
];
export function witness15() {
  const centre = 10n ** 85n - 2n * EXTENDED.reduce((a, b) => a + b, 0n);
  const counts = [centre, ...EXTENDED], points = [], weights = [];
  for (let d = -7; d <= 7; d++) {
    const s = d % 2 ? 1 : 2;
    points.push([(s + d) / 2, (s - d) / 2]);
    weights.push(Number(counts[Math.abs(d)]) / 1e85);
  }
  return {points, weights};
}

// Brute force over all non-empty subsets of {0, …, side − 1}²: the largest count ratio
// (the third check of arithmetic_shadows.py).
export function bestInSquare(side = 4) {
  const cells = square(side);
  let best = 0, bestSet = null;
  for (let mask = 1; mask < 1 << cells.length; mask++) {
    const G = cells.filter((_, i) => mask >> i & 1), r = countRatio(G);
    if (r !== null && r > best + 1e-12) { best = r; bestSet = G; }
  }
  return {best, set: bestSet};
}

// Known bounds on the best constant λ in ψ(x − y) ≤ λ max{ψ(x), ψ(y), ψ(x + y)}.
export const BOUNDS = [
  {side: 'lower', value: Math.log(6) / Math.log(3), shown: '1.6309', who: 'six pairs from {0, 1, 3}', where: 'Katz–Tao, introduction', status: 'proved'},
  {side: 'lower', value: 1.77898, shown: '1.77898', who: 'Lemm, by computer', where: 'Proc. AMS 143 (2015), Thm 2.1', status: 'proved'},
  {side: 'lower', value: 1.77898884, shown: '1.77898884', who: 'Mosaic Intelligence, 13-point weighting', where: 'Zenodo certificate (2026)', status: 'certificate'},
  {side: 'lower', value: 1.7789888414206935, shown: '1.778988841420693…', who: 'this project, 15-point weighting', where: 'Corollary 25a, exact arithmetic', status: 'ours'},
  {side: 'upper', value: 209357544569848128 / 114631769327023765, shown: '1.8263483657…', who: 'Farnamfar, by computer', where: 'arXiv:2611.19594', status: 'preprint'},
  {side: 'upper', value: 11 / 6, shown: '11/6 = 1.8333…', who: 'Katz–Tao', where: 'Math. Res. Lett. 6 (1999), Thm 1.1', status: 'proved'}
];

// The sharp constant at Assouad dimension a (Theorem 22): λ(a) = min{λ, 2/a}, 0 < a ≤ 2.
export const constantAt = (a, lambda) => Math.min(lambda, 2 / a);

// Smallest number of intervals of length r that cover a list of numbers (greedy, exact on the line).
export function cover(values, r) {
  const v = [...values].sort((a, b) => a - b);
  let n = 0, end = -Infinity;
  for (const t of v) if (t > end + 1e-12) { n++; end = t + r; }
  return n;
}

// The illustration of the first figure: rows of points far apart in height, each row shifted a little.
// Seen along a row, one row casts `per` points; the strip through all rows catches `rows · per`.
export function rowSet(rows = 6, per = 5) {
  const pts = [];
  for (let k = 0; k < rows; k++) for (let i = 0; i < per; i++)
    pts.push([0.4 + 0.03 * i + 0.03 * k / rows, 0.13 + 0.148 * k]);
  return pts;
}

// For the form ℓ(z) = z·(cos θ, sin θ): the shadow of the part of the set in the ball B(c, R) and the part
// of the shadow in the interval of length 2R around ℓ(c). Returns both value lists and their covering numbers.
export function ballAndStrip(points, c, R, theta, r) {
  const u = [Math.cos(theta), Math.sin(theta)], l = p => p[0] * u[0] + p[1] * u[1], lc = l(c);
  const ball = points.filter(p => Math.hypot(p[0] - c[0], p[1] - c[1]) <= R + 1e-12).map(l);
  const strip = points.map(l).filter(v => Math.abs(v - lc) <= R + 1e-12);
  return {ball, strip, nBall: cover(ball, r), nStrip: cover(strip, r), centre: lc};
}
