// How many transitions a carpet can have: the computations behind the figures. Pure functions.
import {bounds} from '../deeper/engine.mjs';
export {bounds};

// ------------------------------------------------------------ a carpet and its column pressures
/** The five-map carpet of Banaji, Fraser, Kolossváry and Rutar, arXiv:2401.07168, §2.4.2.
 *  Each column: width a, heights b (the maps are (x, y) -> (a x + c, b y + d)). */
export const PAPER_EXAMPLE = [
  {a: 0.1, b: [0.05]},
  {a: 0.4, b: [0.00001, 0.39]},
  {a: 0.31, b: [0.000177, 0.2]}
];

/** The column pressure ψ_j(t) = log(Σ_i b_i^t) / log a_j of the paper. */
export const pressure = (col, t) => Math.log(col.b.reduce((s, b) => s + b ** t, 0)) / Math.log(col.a);
export const slope = (col, t) => {
  const S = col.b.reduce((s, b) => s + b ** t, 0), dS = col.b.reduce((s, b) => s + Math.log(b) * b ** t, 0);
  return dS / S / Math.log(col.a);
};

function bisect(f, lo, hi) {
  let flo = f(lo);
  if (flo * f(hi) > 0) throw new RangeError('No sign change');
  for (let i = 0; i < 200; i++) {
    const m = (lo + hi) / 2, fm = f(m);
    if (fm === 0) return m;
    if (flo * fm < 0) hi = m; else { lo = m; flo = fm; }
  }
  return (lo + hi) / 2;
}

/** The quantities of §1.2 of the paper: the box dimension d of the projection, t_min, the column
 *  zeros s_j and t_max = max s_j. */
export function carpetData(cols) {
  const d = bisect(x => cols.reduce((s, c) => s + c.a ** x, 0) - 1, 0, 10);
  const tMin = bisect(t => cols.reduce((s, c) => s + c.a ** d * c.b.reduce((u, b) => u + b ** t, 0), 0) - 1, 0, 1);
  const zeros = cols.map(c => c.b.length === 1 ? 0 : bisect(t => c.b.reduce((u, b) => u + b ** t, 0) - 1, 0, 1));
  const kappa = Math.max(...cols.flatMap(c => c.b.map(b => Math.log(b) / Math.log(c.a))));
  return {d, tMin, tMax: Math.max(...zeros), zeros, kappa};
}

/** The spectrum partition: the parts of [t_min, t_max] and the column that is lowest on each.
 *  The changes are found by bisection between samples. */
export function spectrumPartition(cols, samples = 4000) {
  const {tMin, tMax, kappa} = carpetData(cols);
  const lowest = t => { const v = cols.map(c => pressure(c, t)); return v.indexOf(Math.min(...v)); };
  const parts = [{col: lowest(tMin + 1e-12), from: tMin}];
  let prevT = tMin;
  for (let i = 1; i <= samples; i++) {
    const t = tMin + (tMax - tMin) * i / samples, j = lowest(t), last = parts.at(-1).col;
    if (j !== last) {
      const x = bisect(s => pressure(cols[last], s) - pressure(cols[j], s), prevT, t);
      parts.at(-1).to = x; parts.push({col: j, from: x});
    }
    prevT = t;
  }
  parts.at(-1).to = tMax;
  // The endpoint parameters θ_{n,min}, θ_{n,max} of (2.2): θ = 1/(g'(t)(1 − 1/κ_max) + 1).
  const theta = (col, t) => 1 / (slope(cols[col], t) * (1 - 1 / kappa) + 1);
  for (const p of parts) { p.thetaMin = theta(p.col, p.from); p.thetaMax = theta(p.col, p.to); }
  return parts;
}

// ------------------------------------------------------------ the upper bound: counting crossings
/** Largest number of crossings allowed for a pair of distinct active columns with n1 and n2 maps:
 *  2 for two two-map columns (entropy ratio lemma), 4 for a two-map and a three-map column
 *  (Theorem 24), n1 n2 otherwise (Descartes' rule for exponential sums). */
export const pairBound = (n1, n2) => {
  const [a, b] = n1 <= n2 ? [n1, n2] : [n2, n1];
  return a === 2 && b === 2 ? 2 : a === 2 && b === 3 ? 4 : a * b;
};

/** The count bound by brute force: over all ways to put at most m = N − 1 maps into active columns
 *  of at least two maps each, the largest value of 2 + 2 Σ_{pairs} pairBound. Returns the value and
 *  one column split that gives it. */
export function countBound(n) {
  if (!Number.isInteger(n) || n < 3 || n > 40) throw new RangeError('N must be an integer from 3 to 40');
  let best = {value: 2, split: [n - 1]};
  const visit = (rest, min, split) => {
    if (split.length) {
      let sum = 0;
      for (let i = 0; i < split.length; i++) for (let j = i + 1; j < split.length; j++) sum += pairBound(split[i], split[j]);
      const value = 2 + 2 * sum;
      if (value > best.value || (value === best.value && split.reduce((a, b) => a + b, 0) > best.split.reduce((a, b) => a + b, 0)))
        best = {value, split: [...split]};
    }
    for (let s = min; s <= rest; s++) { split.push(s); visit(rest - s, s, split); split.pop(); }
  };
  visit(n - 1, 2, []);
  return best;
}

/** The upper bound in closed form: N² − 5N + 6 − c, with c = 0, 4, 8 for N ≡ 1, 2, 0 (mod 3),
 *  except N = 3, 5, 6, 9, where the bound is 2, 6, 10, 38. */
export function upperClosedForm(n) {
  const special = {3: 2, 5: 6, 6: 10, 9: 38};
  if (special[n] !== undefined) return special[n];
  return n * n - 5 * n + 6 - [8, 0, 4][n % 3];
}

// ------------------------------------------------------------ two-map columns: the word base, 1, base, …
/** The construction of the structural note: the base pressure ψ(t) = −log(e^{−2t} + e^{−4t}) and
 *  k − 1 lines just below its tangents at p_i = s i / k (s = the zero of ψ). Same numbers as
 *  tangentDents in ../structural/engine.mjs. Returns the functions and the word of lowest columns. */
export function tangentChain(k) {
  if (!Number.isInteger(k) || k < 1 || k > 20) throw new RangeError('Choose 1 to 20 columns');
  const s = Math.log((1 + Math.sqrt(5)) / 2) / 2;
  const base = t => 2 * t - Math.log1p(Math.exp(-2 * t));
  const deriv = t => 2 + 2 / (1 + Math.exp(2 * t));
  const lines = Array.from({length: k - 1}, (_, i) => {
    const p = s * (i + 1) / k, radius = s / (4 * k), a = deriv(p), h = p * a - base(p);
    const gap = t => a * t - h - base(t);
    const eta = Math.min(Math.log(2) - h, gap(p - radius), gap(p + radius)) / 3;
    return {p, a, h, eta, value: t => a * t - h - eta};
  });
  const word = [];
  for (let i = 0; i <= 20000; i++) {
    const t = s * i / 20000, v = [base(t), ...lines.map(l => l.value(t))], j = v.indexOf(Math.min(...v));
    if (word.at(-1) !== j) word.push(j);
  }
  return {s, base, lines, word, parts: word.length, transitions: 2 * word.length, maps: 2 * k + 1};
}

/** Length of the longest word on k letters with no equal neighbours and no pattern a … b … a … b
 *  (a Davenport–Schinzel sequence of order 2), by exhaustive search. Small k only. */
export function longestDS2(k) {
  let best = 0;
  const ok = w => {
    for (let a = 0; a < k; a++) for (let b = 0; b < k; b++) {
      if (a === b) continue;
      let state = 0; const pat = [a, b, a, b];
      for (const x of w) if (x === pat[state] && ++state === 4) return false;
    }
    return true;
  };
  const grow = w => {
    best = Math.max(best, w.length);
    for (let x = 0; x < k; x++) if (x !== w.at(-1)) { w.push(x); if (ok(w)) grow(w); w.pop(); }
  };
  grow([]);
  return best;
}

// ------------------------------------------------------------ the chain of quartics (Lemma K)
/** The polynomials P_j(s) = −(s + R_j)(s − T_j)(s − 3j)(s − 3j − 1) of Lemma K, j = 1..k. */
export function chain(k, r) {
  if (!Number.isInteger(k) || k < 1 || k > 12) throw new RangeError('Choose k from 1 to 12');
  const out = []; let th = 0;
  for (let j = 1; j <= k; j++) {
    const m = 6 * j + 1;
    out.push([-(r + (m - th) / 2), 3 * j, 3 * j + 1, r - (m + th) / 2]);
    th += 6 / (j + 1);
  }
  return out;
}
export const quartic = (roots, s) => -roots.reduce((v, x) => v * (s - x), 1);

/** Coefficients [a, b, c] of P(s) + s⁴ = a s² + b s + c (the four roots add up to 0). */
function quadraticPart([r1, r2, r3, r4]) {
  const e2 = r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4;
  const e3 = r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4;
  return [-e2, e3, -r1 * r2 * r3 * r4];
}

/** The lower envelope of 0, P_1, …, P_k on the whole line: the word of lowest functions
 *  (0 stands for the constant 0, j for P_j) and the points where it changes. All candidate points
 *  are roots of a P_j or of a difference P_j − P_i (a quadratic), so the envelope is exact up to
 *  rounding. */
export function chainEnvelope(k, r) {
  const cols = chain(k, r), quads = cols.map(quadraticPart), cands = [];
  for (const roots of cols) cands.push(...roots);
  for (let i = 0; i < k; i++) for (let j = i + 1; j < k; j++) {
    const [a, b, c] = quads[j].map((x, n) => x - quads[i][n]);
    if (Math.abs(a) < 1e-12) { cands.push(-c / b); continue; }
    const disc = b * b - 4 * a * c;
    if (disc > 0) for (const sg of [1, -1]) cands.push((-b + sg * Math.sqrt(disc)) / (2 * a));
  }
  cands.sort((x, y) => x - y);
  const probes = [cands[0] - 1, ...cands.slice(1).map((x, i) => (x + cands[i]) / 2), cands.at(-1) + 1];
  const word = [], breaks = [];
  probes.forEach((s, i) => {
    const v = [0, ...cols.map(c => quartic(c, s))], j = v.indexOf(Math.min(...v));
    if (word.length && word.at(-1) !== j) breaks.push(cands[i - 1]);
    if (word.at(-1) !== j) word.push(j);
  });
  return {cols, word, breaks, parts: word.length};
}

/** The order of parts that Lemma K states: P_k, …, P_1, 0, P_1, 0, P_2, …, 0, P_k, 0, P_k. */
export const chainWord = k => [...Array.from({length: k}, (_, i) => k - i), ...Array.from({length: k}, (_, i) => [0, i + 1]).flat(), 0, k];

/** Smallest r among 50, 100, 200, 500, … for which the envelope has the order of Lemma K. */
export function chainRadius(k) {
  for (const r of [50, 100, 200, 500, 1000, 2000, 5000, 10000])
    if (chainEnvelope(k, r).word.join() === chainWord(k).join()) return r;
  return null;
}

/** Number of parts of the lower envelope of Z(s) = s⁴ − a s³ and k quadratics (the form of the
 *  model after adding s⁴ − a s³ to every function; Proposition E says at most 3k + 2). */
export function modelParts(a, quads) {
  const f = [s => s ** 4 - a * s ** 3, ...quads.map(([u, v, w]) => s => u * s * s + v * s + w)];
  const cands = [];
  const push = x => { if (Number.isFinite(x)) cands.push(x); };
  // Z − Q_i is a quartic; its roots are found by sampling and bisection on a wide range.
  const roots = g => { const out = []; let prev = g(-60); for (let i = 1; i <= 24000; i++) { const s = -60 + i * 0.005, v = g(s); if (prev * v < 0) out.push(bisect(g, s - 0.005, s)); prev = v; } return out; };
  quads.forEach((q, i) => roots(s => f[0](s) - f[i + 1](s)).forEach(push));
  for (let i = 0; i < quads.length; i++) for (let j = i + 1; j < quads.length; j++) {
    const [a2, b, c] = quads[j].map((x, n) => x - quads[i][n]);
    if (Math.abs(a2) < 1e-14) { if (b) push(-c / b); continue; }
    const disc = b * b - 4 * a2 * c;
    if (disc > 0) for (const sg of [1, -1]) push((-b + sg * Math.sqrt(disc)) / (2 * a2));
  }
  cands.sort((x, y) => x - y);
  const probes = cands.length ? [cands[0] - 1, ...cands.slice(1).map((x, i) => (x + cands[i]) / 2), cands.at(-1) + 1] : [0];
  const word = [];
  for (const s of probes) { const v = f.map(g => g(s)), j = v.indexOf(Math.min(...v)); if (word.at(-1) !== j) word.push(j); }
  return word.length;
}
