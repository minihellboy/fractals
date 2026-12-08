// Numbers behind the page "Four crossings and the six-map maximum".
// 1. Column pressures, and which column is the lowest.
// 2. Exponential sums: sign changes of the coefficients, and real zeros (Descartes' rule).
// 3. The certified pair of columns of the ten-transition carpet.
// 4. The parameter triangle of Theorem 24 and the pieces that the exact verifier settles.

/** The pressure of a column with width e^-A and heights e^-b, b in B: -log(sum e^(-b t)) / A. */
export function columnPressure(A, B, t) {
  return -Math.log(B.reduce((s, b) => s + Math.exp(-b * t), 0)) / A;
}

/** The two columns of the first figure. Column 1: A = 0.3, B = (0.32, 4.3). Column 2: A = 0.6,
 *  B = (b, b + 0.3), where b is set by the slider. In both columns the heights are below the width. */
export function twoColumns(b = 0.9) {
  if (!(b > 0.6)) throw new RangeError('The heights of column 2 must be below its width: b > 0.6');
  return [{A: 0.3, B: [0.32, 4.3]}, {A: 0.6, B: [b, b + 0.3]}];
}

/** The lowest column on [t0, t1]: the points where it changes (by bisection on a grid) and the parts. */
export function lowestParts(columns, t0, t1, steps = 2000) {
  const lowest = t => {
    let best = 0, value = Infinity;
    columns.forEach((c, j) => { const v = columnPressure(c.A, c.B, t); if (v < value) { value = v; best = j; } });
    return best;
  };
  const changes = [], parts = [];
  let a = t0, ja = lowest(a), from = t0;
  for (let i = 1; i <= steps; i++) {
    const b = t0 + (t1 - t0) * i / steps, jb = lowest(b);
    if (jb !== ja) {
      let lo = a, hi = b;
      for (let k = 0; k < 60; k++) { const mid = (lo + hi) / 2; if (lowest(mid) === ja) lo = mid; else hi = mid; }
      const at = (lo + hi) / 2;
      changes.push(at); parts.push({column: ja, from, to: at}); from = at;
    }
    a = b; ja = jb;
  }
  parts.push({column: ja, from, to: t1});
  return {changes, parts};
}

/** Exponential sums are lists of terms [rate, coefficient]. */
export const expSum = (terms, t) => terms.reduce((s, [r, c]) => s + c * Math.exp(-r * t), 0);

/** The sum divided by the sum of the absolute values of its terms: the same zeros, values in [-1, 1]. */
export function scaledSum(terms, t) {
  const top = terms.reduce((s, [r, c]) => s + Math.abs(c) * Math.exp(-r * t), 0);
  return top ? expSum(terms, t) / top : 0;
}

/** Sign changes of the coefficients, in the order of the rates. Zero coefficients are left out. */
export function signChanges(terms) {
  const signs = [...terms].sort((x, y) => x[0] - y[0]).map(([, c]) => Math.sign(c)).filter(s => s !== 0);
  let v = 0;
  for (let i = 1; i < signs.length; i++) if (signs[i] !== signs[i - 1]) v++;
  return v;
}

/** The places where the sum changes sign on [lo, hi], from a grid and bisection. A zero where the sum
 *  touches 0 without a change of sign is not found. */
export function signChangeZeros(terms, lo = -8, hi = 8, steps = 8000) {
  const f = t => scaledSum(terms, t), out = [];
  let a = lo, fa = f(a);
  for (let i = 1; i <= steps; i++) {
    const b = lo + (hi - lo) * (i + 0.618034) / (steps + 1), fb = f(b);
    if (fa !== 0 && fb !== 0 && (fa > 0) !== (fb > 0)) {
      let x = a, y = b, fx = fa;
      for (let k = 0; k < 60; k++) { const m = (x + y) / 2, fm = f(m); if ((fm > 0) === (fx > 0)) { x = m; fx = fm; } else y = m; }
      out.push((x + y) / 2);
    }
    if (fb !== 0) { a = b; fa = fb; }
  }
  return out;
}

/** Coefficients c_0..c_n of prod (x - e^-t_k), x = e^-t: the sum sum c_i e^(-i t) is zero at each t_k. */
export function fromZeros(ts) {
  let c = [1];
  for (const t of ts) {
    const root = Math.exp(-t), next = new Array(c.length + 1).fill(0);
    c.forEach((v, i) => { next[i + 1] += v; next[i] -= root * v; });
    c = next;
  }
  return c;
}

/** Examples for the sign counter: coefficients of e^0, e^-t, ..., e^-4t. */
export const SIGN_EXAMPLES = Object.freeze({
  four: fromZeros([-1.2, -0.4, 0.4, 1.2]).map(v => Math.round(v * 100) / 100),   // four changes, four zeros
  none: [1, -2, 3, -2, 1],                                                          // (x² − x + 1)²: four changes, no zero
  one: [-4, -1, 2, 1, 0.5]                                                          // one change, one zero
});

/** The numerator E of (psi_1 - psi_2)': E = sum (A_2 b - A_1 d) e^(-(b + d) t), b in B_1, d in B_2,
 *  equal rates combined, sorted by rate. */
export function derivativeNumerator(c1, c2) {
  const terms = new Map();
  for (const b of c1.B) for (const d of c2.B) terms.set(b + d, (terms.get(b + d) ?? 0) + c2.A * b - c1.A * d);
  return [...terms].sort((x, y) => x[0] - y[0]);
}

/** The two active columns of the six-map carpet of Theorem 2 (before the common factor 10). */
export const CERTIFIED_COLUMNS = Object.freeze([{A: 9 / 10, B: [1, 1001]}, {A: 36 / 25, B: [2, 902, 1402]}]);

/** Theorem 24 works with the gaps (b, p, h), b the gap of the two-map column, p and q = p + h the gaps of
 *  the three-map column, normalised to b + p + h = 1. */
export function gapsPoint(b, p, q) {
  const s = b + q;
  return [b / s, p / s, (q - p) / s];
}

/** The final pieces of the verifier six_map_upper.py, as integer rays (b, p, h) of their corners. 'V': at most
 *  two sign changes of the derivative of the variance ratio. 'P': the direct count in the small sector.
 *  Produced by running the verifier's own routines (rate_chambers, variance_bound, small_sector, split). */
export const SIX_MAP_PIECES = [["V",[[1,0,0],[2,1,0],[4,1,1]]],
  ["V",[[2,1,0],[3,1,1],[4,1,1]]],
  ["V",[[2,1,0],[4,2,1],[3,1,1]]],
  ["V",[[4,2,1],[2,1,1],[3,1,1]]],
  ["V",[[2,1,0],[1,1,0],[4,2,1]]],
  ["V",[[1,1,0],[2,1,1],[4,2,1]]],
  ["V",[[1,1,0],[2,2,1],[2,1,1]]],
  ["V",[[52,37,31],[18,13,9],[98,83,59]]],
  ["V",[[66,51,43],[98,83,59],[52,37,31]]],
  ["V",[[10,7,7],[66,51,43],[52,37,31]]],
  ["V",[[2,2,1],[98,83,59],[18,13,9]]],
  ["V",[[2,1,1],[18,13,9],[10,7,7]]],
  ["V",[[94,79,67],[11,11,8],[98,83,59]]],
  ["V",[[66,51,43],[98,83,59],[94,79,67]]],
  ["V",[[196,151,133],[194,149,137],[386,311,263]]],
  ["V",[[66,51,43],[196,151,133],[386,311,263]]],
  ["V",[[94,79,67],[386,311,263],[194,149,137]]],
  ["V",[[196,151,133],[194,149,137],[398,293,269]]],
  ["V",[[66,51,43],[196,151,133],[398,293,269]]],
  ["V",[[394,289,277],[194,149,137],[398,293,269]]],
  ["V",[[10,7,7],[394,289,277],[398,293,269]]],
  ["V",[[23,23,14],[11,11,8],[98,83,59]]],
  ["V",[[2,2,1],[23,23,14],[98,83,59]]],
  ["V",[[94,79,67],[11,11,8],[6,5,5]]],
  ["V",[[38,29,29],[6,5,5],[94,79,67]]],
  ["V",[[194,149,137],[94,79,67],[38,29,29]]],
  ["V",[[26,19,19],[38,29,29],[194,149,137]]],
  ["V",[[394,289,277],[194,149,137],[26,19,19]]],
  ["V",[[158,113,113],[26,19,19],[394,289,277]]],
  ["V",[[794,569,557],[394,289,277],[158,113,113]]],
  ["V",[[10,7,7],[794,569,557],[158,113,113]]],
  ["V",[[1,1,1],[6,5,5],[11,11,8]]],
  ["V",[[47,57,16],[2,3,1],[2,2,1]]],
  ["V",[[17,17,6],[2,2,1],[47,57,16]]],
  ["V",[[101,111,28],[47,57,16],[17,17,6]]],
  ["V",[[9,9,2],[101,111,28],[17,17,6]]],
  ["V",[[52,57,11],[5,6,1],[101,111,28]]],
  ["V",[[9,9,2],[52,57,11],[101,111,28]]],
  ["V",[[47,57,16],[101,111,28],[5,6,1]]],
  ["V",[[2,3,1],[47,57,16],[5,6,1]]],
  ["V",[[52,57,11],[9,9,2],[107,117,16]]],
  ["V",[[5,6,1],[52,57,11],[107,117,16]]],
  ["V",[[19,19,2],[107,117,16],[9,9,2]]],
  ["V",[[107,117,16],[19,19,2],[11,12,1]]],
  ["V",[[5,6,1],[107,117,16],[11,12,1]]],
  ["V",[[1,1,0],[11,12,1],[19,19,2]]],
  ["V",[[11,11,8],[2,2,1],[4,5,3]]],
  ["V",[[1,1,1],[11,11,8],[4,5,3]]],
  ["V",[[2,3,1],[4,5,3],[2,2,1]]],
  ["V",[[2,3,1],[1,2,1],[1,1,1]]],
  ["V",[[1,2,1],[0,1,1],[1,1,1]]],
  ["V",[[1,1,0],[0,1,0],[2,3,1]]],
  ["V",[[0,1,0],[1,2,1],[2,3,1]]],
  ["V",[[0,1,0],[0,1,1],[1,2,1]]],
  ["V",[[1,0,0],[4,1,1],[2,0,1]]],
  ["V",[[4,1,1],[3,1,1],[2,0,1]]],
  ["V",[[3,1,1],[4,1,2],[2,0,1]]],
  ["V",[[4,1,2],[1,0,1],[2,0,1]]],
  ["V",[[3,1,1],[2,1,1],[4,1,2]]],
  ["V",[[2,1,1],[1,0,1],[4,1,2]]],
  ["V",[[72,21,67],[36,13,31],[38,9,33]]],
  ["V",[[74,17,69],[38,9,33],[72,21,67]]],
  ["V",[[9,2,9],[74,17,69],[72,21,67]]],
  ["V",[[4,1,3],[38,9,33],[36,13,31]]],
  ["V",[[2,1,2],[36,13,31],[9,2,9]]],
  ["V",[[76,13,71],[8,1,7],[38,9,33]]],
  ["V",[[74,17,69],[38,9,33],[76,13,71]]],
  ["V",[[9,2,9],[74,17,69],[76,13,71]]],
  ["V",[[4,1,3],[38,9,33],[8,1,7]]],
  ["V",[[152,21,147],[76,13,71],[78,9,73]]],
  ["V",[[154,17,149],[78,9,73],[152,21,147]]],
  ["V",[[19,2,19],[154,17,149],[152,21,147]]],
  ["V",[[8,1,7],[78,9,73],[76,13,71]]],
  ["V",[[9,2,9],[76,13,71],[19,2,19]]],
  ["V",[[156,13,151],[16,1,15],[78,9,73]]],
  ["V",[[154,17,149],[78,9,73],[156,13,151]]],
  ["V",[[19,2,19],[154,17,149],[156,13,151]]],
  ["V",[[8,1,7],[78,9,73],[16,1,15]]],
  ["V",[[312,21,307],[156,13,151],[158,9,153]]],
  ["V",[[314,17,309],[158,9,153],[312,21,307]]],
  ["V",[[39,2,39],[314,17,309],[312,21,307]]],
  ["V",[[16,1,15],[158,9,153],[156,13,151]]],
  ["V",[[19,2,19],[156,13,151],[39,2,39]]],
  ["V",[[316,13,311],[32,1,31],[158,9,153]]],
  ["V",[[314,17,309],[158,9,153],[316,13,311]]],
  ["V",[[39,2,39],[314,17,309],[316,13,311]]],
  ["V",[[16,1,15],[158,9,153],[32,1,31]]],
  ["P",[[316,13,311],[32,1,31],[79,2,79]]],
  ["V",[[39,2,39],[316,13,311],[79,2,79]]],
  ["P",[[1,0,1],[79,2,79],[32,1,31]]],
  ["V",[[36,13,31],[4,1,3],[18,9,13]]],
  ["V",[[72,31,57],[36,13,31],[34,17,29]]],
  ["V",[[14,7,11],[34,17,29],[72,31,57]]],
  ["V",[[18,9,13],[14,7,11],[72,31,57]]],
  ["V",[[2,1,2],[34,17,29],[36,13,31]]],
  ["V",[[2,1,1],[18,9,13],[4,1,3]]],
  ["V",[[2,1,2],[2,1,3],[1,0,1]]],
  ["V",[[2,1,3],[0,0,1],[1,0,1]]],
  ["V",[[10,7,7],[1,1,1],[2,1,2]]],
  ["V",[[202,121,157],[52,31,37],[206,113,161]]],
  ["V",[[98,59,83],[202,121,157],[206,113,161]]],
  ["V",[[18,9,13],[206,113,161],[52,31,37]]],
  ["V",[[406,253,301],[66,43,51],[202,121,157]]],
  ["V",[[52,31,37],[406,253,301],[202,121,157]]],
  ["V",[[98,59,83],[202,121,157],[66,43,51]]],
  ["V",[[134,87,99],[17,11,12],[406,253,301]]],
  ["V",[[66,43,51],[134,87,99],[406,253,301]]],
  ["V",[[52,31,37],[406,253,301],[17,11,12]]],
  ["V",[[134,87,99],[17,11,12],[398,269,293]]],
  ["V",[[66,43,51],[134,87,99],[398,269,293]]],
  ["V",[[101,68,71],[17,11,12],[398,269,293]]],
  ["V",[[10,7,7],[101,68,71],[398,269,293]]],
  ["V",[[206,113,161],[98,59,83],[34,17,29]]],
  ["V",[[14,7,11],[34,17,29],[206,113,161]]],
  ["V",[[18,9,13],[14,7,11],[206,113,161]]],
  ["V",[[2,1,2],[34,17,29],[98,59,83]]],
  ["V",[[2,1,1],[18,9,13],[10,7,7]]],
  ["V",[[1,1,1],[2,1,3],[2,1,2]]],
  ["V",[[1,1,1],[1,1,2],[2,1,3]]],
  ["V",[[1,1,2],[0,0,1],[2,1,3]]],
  ["V",[[1,1,1],[0,1,1],[1,1,2]]],
  ["V",[[0,1,1],[0,0,1],[1,1,2]]]];

/** Exact normalised area of a piece, as a pair of BigInts [numerator, denominator] (twice the area in the
 *  plane b + p + h = 1, projected to (b, p), as in the verifier). */
export function pieceArea(rays) {
  const [a, b, c] = rays.map(r => r.map(BigInt));
  const det = a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0]);
  const sum = r => r[0] + r[1] + r[2];
  return [det < 0n ? -det : det, sum(a) * sum(b) * sum(c)];
}

/** The sum of the areas of all pieces, exactly. */
export function totalArea(pieces = SIX_MAP_PIECES) {
  const gcd = (x, y) => (y ? gcd(y, x % y) : x);
  let num = 0n, den = 1n;
  for (const [, rays] of pieces) {
    const [n, d] = pieceArea(rays);
    num = num * d + n * den; den *= d;
    const g = gcd(num, den); num /= g; den /= g;
  }
  return [num, den];
}

/** The index of the piece that contains a point (b, p, h) with b + p + h = 1, or -1. */
export function pieceAt(point, pieces = SIX_MAP_PIECES) {
  const norm = r => { const s = r[0] + r[1] + r[2]; return r.map(x => x / s); };
  const cross = (o, a, x) => (a[0] - o[0]) * (x[1] - o[1]) - (a[1] - o[1]) * (x[0] - o[0]);
  return pieces.findIndex(([, rays]) => {
    const [a, b, c] = rays.map(norm), d1 = cross(a, b, point), d2 = cross(b, c, point), d3 = cross(c, a, point);
    return (d1 >= 0 && d2 >= 0 && d3 >= 0) || (d1 <= 0 && d2 <= 0 && d3 <= 0);
  });
}
