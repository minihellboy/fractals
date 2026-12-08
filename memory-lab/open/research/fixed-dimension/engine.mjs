// Shadows of a set of given dimension: the exact rules and the example sets of the page.
// Pure functions; the figures are in app.mjs. Sources: Parts IV and VI of the full proof.

const TOL = 1e-9;
const eq = (x, y) => Math.abs(x - y) <= TOL;
const ge = (x, y) => x >= y - TOL;
const gt = (x, y) => x > y + TOL;

// What the three known rules say about the values of a profile of a set of dimension a, 0 ≤ a ≤ 2.
//   floor  no direction has a value below it (pair bound with a second shadow of dimension ≤ 1)
//   half   at most one direction has a value below it (pair bound for two such directions)
//   wu     only countably many directions have a value below it (Wu, Theorem 1.15)
export function knownBands(a) {
  return {floor: Math.max(0, a - 1), half: a / 2, wu: Math.min(1, a)};
}

// One direction has the value b. The pair bound then asks a − b of every other direction.
// The value b itself is allowed only if b ≥ a − 1.
export function pairFloor(a, b) {
  return {allowed: ge(b, Math.max(0, a - 1)), others: Math.max(0, a - b)};
}

// The exact answer for a profile with the value 1 outside finitely many special directions.
// values: the values in the special directions, each in [0, 1]; a in [0, 2]. The directions
// themselves do not matter (Theorem 17), as long as they are different.
// Rule: pad the sorted values with 1 to length 3, v1 ≤ v2 ≤ v3. Realizable iff
//   (pair)  v1 + v2 ≥ a, and
//   (three) if v1 + v2 = a, v1 > 0 and v2 < 1, then v3 > v2.
// The zero case (v1 = 0) is Theorem 6; there the rule reads a ≤ v2.
export function realizable(a, values) {
  const v = [...values].sort((x, y) => x - y);
  while (v.length < 3) v.push(1);
  const [v1, v2, v3] = v, k = values.length;
  const source = a <= TOL ? 'classification' : a >= 2 - TOL ? 'Theorem 7' : v1 <= TOL ? 'Theorem 6'
    : k <= 1 ? 'Theorem 7' : k <= 3 ? 'Theorem 10' : 'Theorem 17';
  if (!ge(v1 + v2, a)) return {ok: false, rule: 'pair', v, source: 'pair bound'};
  const tight = eq(v1 + v2, a) && v1 > TOL && v2 < 1 - TOL;
  if (tight && !gt(v3, v2)) return {ok: false, rule: 'three', v, source: 'Theorem 9'};
  let build;
  if (a <= TOL) build = 'zero';
  else if (v1 <= TOL) build = 'line';            // a Cantor set on one line, Theorem 6
  else if (v2 >= 1 - TOL) build = 'product';     // C_u × C_(a−u), u = max(a − 1, 0)
  else if (tight) build = 'tight';               // digit sets with a small sum
  else build = 'slack';                          // a tight pair below the values
  return {ok: true, rule: tight ? 'three' : 'pair', v, source, build};
}

// The two-branch Cantor set C_s with ratio λ = 2^(−1/s), 0 < s ≤ 1: its 2^n points of level n,
// listed by address (binary digits, the first digit is the most significant). C_1 is [0, 1].
export function cantorByAddress(s, n) {
  const lambda = 2 ** (-1 / s), out = new Array(2 ** n).fill(0);
  for (let i = 0; i < 2 ** n; i++) {
    let x = 0, scale = 1 - lambda;
    for (let k = n - 1; k >= 0; k--) { if ((i >> k) & 1) x += scale; scale *= lambda; }
    out[i] = x;
  }
  return out;
}

// The graph of Theorem 7: E = {(g(x), x) : x ∈ C_a}, g the address-preserving map C_a → C_b.
// Its horizontal shadow is C_b, its vertical shadow is C_a. Level-n points.
export function cantorGraph(a, b, n) {
  const xs = cantorByAddress(a, n), gs = cantorByAddress(b, n);
  return xs.map((x, i) => [gs[i], x]);
}

// The shadow of points in the direction θ: (u, v) ↦ cos θ · u + sin θ · v.
export const shadow = (points, theta) => points.map(([u, v]) => Math.cos(theta) * u + Math.sin(theta) * v);

// The set A_L: numbers with the digits 0, …, L − 1 in base L². Level-n points.
export function digitSet(digits, base, n) {
  let pts = [0];
  for (let k = 1; k <= n; k++) pts = pts.flatMap(x => digits.map(d => x + d * base ** -k));
  return pts;
}
export const range = m => Array.from({length: m}, (_, i) => i);

// Dimensions in the example A_L × A_L (base L², self-similar, separated):
// each axis shadow 1/2, the set 1, the diagonal shadow A_L + A_L (digits 0, …, 2L − 2).
export function squareExample(L) {
  return {axis: Math.log(L) / Math.log(L * L), set: Math.log(L * L) / Math.log(L * L),
    sumDigits: 2 * L - 1, sum: Math.log(2 * L - 1) / (2 * Math.log(L))};
}

// The profile of Theorem 18's example: a = 2d, values d + (1 − d)/(j + 1), j = 1, 2, …
export const approachingHalf = (a, count) => range(count).map(j => a / 2 + (1 - a / 2) / (j + 2));
