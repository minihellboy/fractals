// Numbers behind the page "Every profile. Ten transitions."
// Part 1: the difference of a two-map and a three-map column pressure, in normal form.
// Part 2: which points of a block compete when the block is seen at a tilt.

/** The certified six-map example in normal form (see certify_ten.py): S1 = 1 + e^-t,
 *  S2 = e^(-d t) (1 + e^(-p t) + e^(-q t)), alpha = A2 / A1. */
export const CERTIFIED = Object.freeze({alpha: 8 / 5, d: 0.0004, p: 0.9, q: 1.4});

/** The parameters at which the two pressures touch to order four at t = 0. */
export function touching() {
  const alpha = Math.log(3) / Math.log(2), p = Math.sqrt(3 * alpha / 8);
  return {alpha, d: alpha / 2 - p, p, q: 2 * p};
}

/** F(t): its sign is the sign of (two-map pressure) - (three-map pressure). */
export function difference({alpha, d, p, q}, t) {
  return -d * t + Math.log1p(Math.exp(-p * t) + Math.exp(-q * t)) - alpha * Math.log1p(Math.exp(-t));
}

function gradient({p, q}, t) {
  const ep = Math.exp(-p * t), eq = Math.exp(-q * t), z = 1 + ep + eq;
  return [-Math.log1p(Math.exp(-t)), -t, -t * ep / z, -t * eq / z];   // d/d(alpha, d, p, q)
}

function solve(a, b) {                       // Gauss elimination with pivoting, a is n x n
  const n = b.length, m = a.map((row, i) => [...row, b[i]]);
  for (let c = 0; c < n; c++) {
    let best = c;
    for (let r = c + 1; r < n; r++) if (Math.abs(m[r][c]) > Math.abs(m[best][c])) best = r;
    [m[c], m[best]] = [m[best], m[c]];
    for (let r = c + 1; r < n; r++) {
      const f = m[r][c] / m[c][c];
      for (let k = c; k <= n; k++) m[r][k] -= f * m[c][k];
    }
  }
  const x = new Array(n).fill(0);
  for (let r = n - 1; r >= 0; r--) {
    let s = m[r][n];
    for (let k = r + 1; k < n; k++) s -= m[r][k] * x[k];
    x[r] = s / m[r][r];
  }
  return x;
}

/** Parameters near the touching point for which F vanishes at eps, 2 eps, 3 eps, 4 eps. */
export function unfold(eps) {
  if (!(eps >= 0.2 && eps <= 1)) throw new RangeError('Choose a spacing from 0.2 to 1');
  let par = touching();
  const ts = [1, 2, 3, 4].map(k => k * eps);
  for (let step = 0; step < 40; step++) {
    const f = ts.map(t => difference(par, t)), jac = ts.map(t => gradient(par, t));
    const dx = solve(jac, f.map(v => -v));
    par = {alpha: par.alpha + dx[0], d: par.d + dx[1], p: par.p + dx[2], q: par.q + dx[3]};
    if (Math.max(...dx.map(Math.abs)) < 1e-15) break;
  }
  return par;
}

/** The zeros of F on (0, tmax), found from sign changes on a grid and refined by bisection.
 *  The grid is shifted by a golden-ratio fraction of a step, so that zeros at round numbers do
 *  not fall on grid points. */
export function crossings(par, tmax = 12, steps = 6000) {
  const out = [], at = i => tmax * (i + 0.6180339887498949) / (steps + 1);
  let a = at(0), fa = difference(par, a);
  for (let i = 1; i <= steps; i++) {
    const b = at(i), fb = difference(par, b);
    if (fb === 0) continue;
    if (fa !== 0 && (fa > 0) !== (fb > 0)) {
      let lo = a, hi = b, flo = fa;
      for (let k = 0; k < 60; k++) {
        const mid = (lo + hi) / 2, fm = difference(par, mid);
        if ((fm > 0) === (flo > 0)) { lo = mid; flo = fm; } else hi = mid;
      }
      out.push((lo + hi) / 2);
    }
    a = b; fa = fb;
  }
  return out;
}

/** Constructive lower bound and proved upper bound for the number of transitions with N maps. */
export function bounds(n) {
  if (!Number.isInteger(n) || n < 3) throw new RangeError('N must be an integer at least 3');
  const m = n - 1;
  const lower = n >= 6 ? 3 * n - (n % 2 ? 9 : 8) : n === 5 ? 6 : 2;
  // Corollary 24a minimizes the pair-count correction over the active columns.
  const smallCorrections = {2: -2, 4: 0, 5: 2, 8: 4};
  const correction = smallCorrections[m] ?? 4 * (m % 3);
  return {lower, upper: m * m - 3 * m + 2 - correction};
}

/** A block of 2^n points: a finite Cantor set of dimension s in one coordinate and heights
 *  rho^(j+1), rho = lambda^n / 1000, in the other. Seen at a tilt, point j has the coordinate
 *  a y_j + b z_j with a = cos(tilt), b = sin(tilt) / aspect.  (aspect = the ratio of the two
 *  sides of the block; in the proof it is tiny.)  Returns for every j one of
 *    'cantor'   : the height term is below a tenth of the smallest gap of the Cantor set,
 *    'lacunary' : the height term is above ten times the width of the Cantor set,
 *    'between'  : neither. The lemma says: at most one point is 'between'.
 *  Logarithms are used throughout because rho^(j+1) leaves the range of floats at once. */
export function tiltClasses(s, n, tilt, logAspect = 0) {
  if (!(s > 0 && s <= 1)) throw new RangeError('The dimension must be in (0, 1]');
  if (!Number.isInteger(n) || n < 1 || n > 8) throw new RangeError('Choose 1 to 8 levels');
  if (!(tilt >= 0 && tilt <= Math.PI / 2)) throw new RangeError('The tilt is between 0 and 90 degrees');
  const logLambda = -Math.log(2) / s, logRho = n * logLambda - Math.log(1000), count = 2 ** n;
  const logA = Math.log(tilt >= Math.PI / 2 ? 0 : Math.cos(tilt)), logB = Math.log(Math.sin(tilt)) - logAspect;   // cos(pi/2) is not exactly 0 in floats
  const low = logA + n * logLambda - Math.log(10), high = logA + Math.log(10);
  const classes = [];
  for (let j = 0; j < count; j++) {
    const h = logB + (j + 1) * logRho;
    classes.push(h <= low ? 'cantor' : h > high ? 'lacunary' : 'between');
  }
  return {classes, count, between: classes.filter(c => c === 'between').length,
    lacunary: classes.filter(c => c === 'lacunary').length};
}

/** The finite Cantor set Y_{s,n} of the proof, in increasing order. */
export function cantorPoints(s, n) {
  const lambda = 2 ** (-1 / s);
  let pts = [0];
  for (let l = n; l >= 1; l--) pts = [...pts, ...pts.map(y => y + (1 - lambda) * lambda ** (l - 1))];
  return pts.sort((x, y) => x - y);
}
