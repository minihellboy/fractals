// Open problems: the numerical methods behind the experiment, free of any drawing code.

// ---------- Graphs of Weierstrass type ----------
// f(x) = Σ aʲ φ(bʲ x) over j = 0, 1, 2, …, for a whole number b ≥ 2 and a wave φ of period 1.
// The cosine gives the Weierstrass function. The tent, the distance to the nearest whole number,
// gives the Takagi function. The graph is rough when a·b > 1.
export const WAVES = {
  cos: u => Math.cos(2 * Math.PI * u),
  tent: u => { const v = u - Math.floor(u); return v < .5 ? v : 1 - v; },
};
// Box dimension of the graph, 2 + log a / log b, for a·b > 1. Dimension minus one is the
// reference growth rate for an average crossing count; Marstrand's theorem alone does not
// establish equality for slices in the fixed horizontal direction.
export const graphBoxDimension = (a, b) => a * b > 1 ? 2 + Math.log(a) / Math.log(b) : 1;
export const typicalSlice = (a, b) => graphBoxDimension(a, b) - 1;

// The values f(k / b^depth) for k = 0 … b^depth − 1, exact up to rounding.
// At such a point the terms with j ≥ depth are all equal to φ(0), so the infinite sum is a finite
// sum plus a constant. Term j reads the wave from one table: φ(bʲ k / n) = table[(k·bʲ) mod n].
export function sampleGraph({wave = 'cos', a, b, depth}) {
  const n = b ** depth, phi = WAVES[wave], table = new Float64Array(n), out = new Float64Array(n);
  for (let k = 0; k < n; k++) table[k] = phi(k / n);
  let amplitude = 1, step = 1;
  for (let j = 0; j < depth; j++, amplitude *= a, step *= b) {
    if (!amplitude) break;
    for (let k = 0, i = 0; k < n; k++) { out[k] += amplitude * table[i]; i += step; if (i >= n) i -= n; }
  }
  const tail = a < 1 ? phi(0) * amplitude / (1 - a) : 0;
  if (tail) for (let k = 0; k < n; k++) out[k] += tail;
  return out;
}

// The values g(k / n) for k = 0 … n, the right end included, of g(x) = f(x) + tilt·x + bend(x).
// `samples` holds the n values of f on [0, 1), and f has period 1. `bend`, if given, holds n + 1 values.
export function closeUp(samples, {tilt = 0, bend = null} = {}) {
  const n = samples.length, out = new Float64Array(n + 1);
  for (let k = 0; k <= n; k++) out[k] = samples[k === n ? 0 : k] + tilt * k / n + (bend ? bend[k] : 0);
  return out;
}

// Cut the interval into b^level columns of equal width. For each column, the lowest and the highest
// of the values in it, both ends of the column included. `values` holds b^depth + 1 values, the
// right end included. With `first` and `count`, only that run of columns is examined.
export function columnRanges(values, b, level, first = 0, count = b ** level) {
  const n = values.length - 1, per = n / b ** level;
  if (!Number.isInteger(per) || per < 1) throw new RangeError('the level is finer than the samples');
  const lo = new Float64Array(count), hi = new Float64Array(count);
  for (let c = 0, k = first * per; c < count; c++) {
    let min = Infinity, max = -Infinity;
    for (let i = 0; i <= per; i++, k++) { const v = values[k]; if (v < min) min = v; if (v > max) max = v; }
    k--;                                                    // the right end is the left end of the next column
    lo[c] = min; hi[c] = max;
  }
  return {lo, hi};
}

// The largest number of the intervals [lo_j, hi_j] that share one point, and such a point.
// A sweep over the sorted ends: an interval that begins where another ends still meets it.
export function stabbing(lo, hi) {
  const starts = Float64Array.from(lo).sort(), ends = Float64Array.from(hi).sort();
  let open = 0, best = 0, at = NaN, e = 0;
  for (let s = 0; s < starts.length; s++) {
    while (ends[e] < starts[s]) { e++; open--; }
    if (++open > best) { best = open; at = starts[s]; }
  }
  return {count: best, at};
}

// The mean, over all heights y between the lowest and the highest value, of the number of intervals
// that contain y. This is the total length of the intervals divided by the height of the graph.
export function meanCrossings(lo, hi) {
  let total = 0, min = Infinity, max = -Infinity;
  for (let j = 0; j < lo.length; j++) { total += hi[j] - lo[j]; if (lo[j] < min) min = lo[j]; if (hi[j] > max) max = hi[j]; }
  return max > min ? total / (max - min) : lo.length;
}

// For `bins` heights spread evenly over [min, max]: the number of intervals that contain each height.
export function crossingProfile(lo, hi, bins, [min, max]) {
  const diff = new Int32Array(bins + 1), width = (max - min) / bins;
  for (let j = 0; j < lo.length; j++) {
    const from = Math.max(0, Math.ceil((lo[j] - min) / width - .5)), to = Math.min(bins - 1, Math.floor((hi[j] - min) / width - .5));
    if (to >= from) { diff[from]++; diff[to + 1]--; }
  }
  const out = new Uint32Array(bins);
  for (let i = 0, running = 0; i < bins; i++) { running += diff[i]; out[i] = running; }
  return out;
}

// One row for each level: how many columns of width b^−level the fattest horizontal slice meets, at
// which height, and how many a slice meets on average.
// The samples must be much finer than the columns, or the ranges miss detail: `spare` levels between.
export function sliceGrowth({wave = 'cos', a, b, tilt = 0, depth, spare = 3}) {
  const values = closeUp(sampleGraph({wave, a, b, depth}), {tilt}), rows = [];
  for (let level = 1; level <= depth - spare; level++) {
    const {lo, hi} = columnRanges(values, b, level), {count, at} = stabbing(lo, hi);
    rows.push({level, columns: b ** level, fattest: count, at, mean: meanCrossings(lo, hi)});
  }
  return rows;
}

// The growth exponent between two rows: the power s for which the count grows like (number of columns)^s.
export const growthRate = (rows, key, from, to) => Math.log(rows[to][key] / rows[from][key]) / Math.log(rows[to].columns / rows[from].columns);

// The points x where the graph crosses the height y, one for each column that meets it: the left
// ends of those columns. This is the slice, as far as the columns can resolve it.
export function sliceColumns(lo, hi, y) {
  const out = [];
  for (let j = 0; j < lo.length; j++) if (lo[j] <= y && y <= hi[j]) out.push(j);
  return out;
}

// ---------- Windows: the two-scale count ----------
// The Hölder exponent of the graph: α with a = b^−α. A column of width r has height about r^α.
export const holderExponent = (a, b) => -Math.log(a) / Math.log(b);

// Cut the columns into windows of `width` columns each. For each window, the largest number of its
// columns that one horizontal line meets. Returns the best window, the height of its line, and the
// count. This is M(R, r) of the text, for windows that are columns of a coarser level.
export function fattestWindow(lo, hi, width) {
  let best = {count: 0, window: 0, at: NaN};
  for (let w = 0, windows = lo.length / width; w < windows; w++) {
    const {count, at} = stabbing(lo.subarray(w * width, (w + 1) * width), hi.subarray(w * width, (w + 1) * width));
    if (count > best.count) best = {count, window: w, at};
  }
  return best;
}

// Whether every column of the run [first, first + width) is at least as tall as `height`.
export function allTaller(lo, hi, first, width, height) {
  for (let j = first; j < first + width; j++) if (hi[j] - lo[j] < height) return false;
  return true;
}

// The number of squares of side `cell` in the mesh that meet the graph inside a window.
// The window is the run of columns [first, first + width) and the heights [bottom, bottom + height].
// Columns are as wide as a square: `cell` is the height of a square in the units of lo and hi.
export function squaresInWindow(lo, hi, first, width, bottom, height, cell) {
  let total = 0;
  for (let j = first; j < first + width; j++) {
    const from = Math.max(lo[j], bottom), to = Math.min(hi[j], bottom + height);
    if (to >= from) total += Math.floor(to / cell) - Math.floor(from / cell) + 1;
  }
  return total;
}

// One row for each pair of levels m ≤ n: windows are the columns of level m, the mesh is level n.
// `admissible` marks the pairs for which a mesh column is at least as tall as the window: n ≤ m / α.
export function windowGrowth({wave = 'cos', a, b, depth, spare = 3, tilt = 0}) {
  const values = closeUp(sampleGraph({wave, a, b, depth}), {tilt}), alpha = holderExponent(a, b), rows = [];
  for (let n = 1; n <= depth - spare; n++) {
    const {lo, hi} = columnRanges(values, b, n), mean = meanCrossings(lo, hi);
    for (let m = 0; m < n; m++) rows.push({m, n, ratio: b ** (n - m), admissible: n <= m / alpha, mean: m ? undefined : mean, ...fattestWindow(lo, hi, b ** (n - m))});
  }
  return rows;
}

// ---------- The Assouad spectrum of a rough graph ----------
// The spectrum at θ of a graph with Hölder exponent α, box dimension D = 2 − α and Assouad
// dimension A (chapter "The spectrum"): it rises from D at θ = 0 and reaches A at θ = α.
export function graphSpectrum(theta, alpha, A) {
  const D = 2 - alpha;
  return theta >= alpha ? A : Math.min(A, D + (A - D) * (1 - alpha) / alpha * theta / (1 - theta));
}
// The upper bound for every α-Hölder graph (Chrontsios Garitsis and Tyson): the case A = 2.
export const holderSpectrumBound = (theta, alpha) => theta >= alpha ? 2 : (2 - alpha - theta) / (1 - theta);

// ---------- Where the graph spends its time ----------
// The density of the heights of a sampled function, in `bins` equal bins between its lowest and its
// highest value. A function that spends equal time at every height has the density 1 everywhere.
// `sup` is the largest density and `l2` the root of its mean square.
export function heightDensity(values, bins) {
  const n = values.length - 1; let min = Infinity, max = -Infinity;
  for (let k = 0; k < n; k++) { const v = values[k]; if (v < min) min = v; if (v > max) max = v; }
  const density = new Float64Array(bins), scale = bins / (max - min || 1);
  for (let k = 0; k < n; k++) density[Math.min(bins - 1, Math.floor((values[k] - min) * scale))] += bins / n;
  let sup = 0, square = 0;
  for (let i = 0; i < bins; i++) { if (density[i] > sup) sup = density[i]; square += density[i] ** 2 / bins; }
  return {density, sup, l2: Math.sqrt(square), min, max};
}
// The largest share of the samples whose values lie in one interval of length 2s.
export function largestShare(values, s) {
  const sorted = Float64Array.from(values.subarray(0, values.length - 1)).sort(); let best = 0;
  for (let i = 0, j = 0; i < sorted.length; i++) { while (sorted[i] - sorted[j] > 2 * s) j++; if (i - j + 1 > best) best = i - j + 1; }
  return best / sorted.length;
}

// ---------- A count on a grid ----------
// An upper bound for the growth of the fattest slice of the Takagi graph (tent wave, b even), for
// every level at once (chapter "A count on a grid").
//
// A zoomed column is g(u) = f(u) + t·(u − 1/2) with a tilt t, |t| ≤ T = 1 / (ab − 1). N_n(t, z) is the
// number of columns of level n on which it takes the height z. Part e of the column (e = 0 … b − 1)
// is again a zoomed column, scaled by a: N_n(t, z) = Σ_e N_(n−1)(γ·(t ± 1), (z + shift_e(t)) / a),
// γ = 1 / (ab). The tilts and the heights are cut into cells. U holds, for each cell, a number that
// is at least N_n on the cell. One step replaces U(cell) by the sum over e of the largest U over
// every cell that the image of the cell can meet. If the step multiplies no entry by more than ρ,
// then the fattest slice grows at most like ρⁿ, and the Assouad dimension is at most 1 + log_b ρ.
//
// The object returned has `step()`, which does one step and returns the largest ratio
// U'(cell) / U(cell); this ratio never rises. `table` holds U, scaled to the largest entry 1, for
// the cells j = jlo[i] … jhi[i] of height of each cell i of tilt, from `offset[i]` on.
export function sliceGrid({a, b = 2, tiltCells, heightCells}) {
  if (b % 2 || !(a * b > 1 && a < 1)) throw new RangeError('needs an even b and 1/b < a < 1');
  const kt = tiltCells, kz = heightCells, T = 1 / (a * b - 1), ht = 2 * T / kt, gamma = 1 / (a * b), EPS = 1e-9, EPSJ = 1e-6;
  // What each cell of tilt can reach: for each part e, the cells p of tilt and the shifts of height.
  const reach = [];
  for (let i = 0; i < kt; i++) for (let e = 0; e < b; e++) {
    const sigma = e < b / 2 ? 1 : -1, tent = 2 * e <= b ? e / b : 1 - e / b, de = -tent - sigma / (2 * b), ke = .5 - e / b - 1 / (2 * b);
    const t0 = -T + i * ht, t1 = t0 + ht, list = [];
    const i0 = Math.max(0, Math.floor((gamma * (t0 + sigma) + T) / ht - EPSJ)), i1 = Math.min(kt - 1, Math.floor((gamma * (t1 + sigma) + T) / ht + EPSJ));
    for (let p = i0; p <= i1; p++) {
      // the tilts of this cell whose image lies in cell p
      const s0 = -T + p * ht, ta = Math.max(t0, s0 / gamma - sigma - EPS), tb = Math.min(t1, (s0 + ht) / gamma - sigma + EPS);
      if (ta <= tb) list.push({to: p, lo: de + Math.min(ke * ta, ke * tb) - EPS, hi: de + Math.max(ke * ta, ke * tb) + EPS});
    }
    reach.push(list);
  }
  // The range of heights of each cell of tilt. A height z of a column lies in one of its parts:
  // z = a·z' − shift. Start from a safe bound and repeat; every pass keeps the bounds safe.
  let low = new Float64Array(kt).fill(-(1 / (2 * (1 - a)) + T / 2)), high = low.map(v => -v);
  for (let pass = 0; pass < 5000; pass++) {
    const nextLow = new Float64Array(kt), nextHigh = new Float64Array(kt); let change = 0;
    for (let i = 0; i < kt; i++) {
      let h = -Infinity, l = Infinity;
      for (let e = 0; e < b; e++) for (const s of reach[i * b + e]) { h = Math.max(h, a * high[s.to] - s.lo); l = Math.min(l, a * low[s.to] - s.hi); }
      h = Math.min(high[i], h + 1e-13); l = Math.max(low[i], l - 1e-13);
      change = Math.max(change, high[i] - h, l - low[i]); nextHigh[i] = h; nextLow[i] = l;
    }
    low = nextLow; high = nextHigh;
    if (change < 1e-10) break;
  }
  const zmin = Math.min(...low) - 1e-6, zmax = Math.max(...high) + 1e-6, hz = (zmax - zmin) / kz;
  const jlo = new Int32Array(kt), jhi = new Int32Array(kt), offset = new Int32Array(kt + 1);
  for (let i = 0; i < kt; i++) {
    jlo[i] = Math.max(0, Math.floor((low[i] - zmin) / hz - EPSJ)); jhi[i] = Math.min(kz - 1, Math.floor((high[i] - zmin) / hz + EPSJ));
    offset[i + 1] = offset[i] + jhi[i] - jlo[i] + 1;
  }
  for (const list of reach) for (const s of list) { s.b = ((zmin + s.lo) / a - zmin) / hz - EPSJ; s.c = ((zmin + s.hi) / a - zmin) / hz + EPSJ; }
  let table = new Float64Array(offset[kt]).fill(1), next = new Float64Array(offset[kt]);
  const grid = {a, b, tiltCells: kt, heightCells: kz, tiltMax: T, zmin, zmax, cellHeight: hz, cellTilt: ht, jlo, jhi, offset, low, high,
    cells: offset[kt], steps: 0, ratio: b, logGrowth: 0,
    get table() { return table; },
    // (largest entry of the unscaled table)^(1/n): also a bound for the rate, for every n
    get rate() { return this.steps ? Math.exp(this.logGrowth / this.steps) : b; },
    get bound() { return Math.min(this.ratio, this.rate); },
    get dimension() { return 1 + Math.log(this.bound) / Math.log(b); },
    // the largest number of columns of level `steps` on one slice, according to the grid
    get count() { return Math.floor(Math.exp(this.logGrowth) * (1 + 1e-9)); },
    step() {
      let top = 0, worst = 0;
      for (let i = 0; i < kt; i++) for (let j = jlo[i]; j <= jhi[i]; j++) {
        let sum = 0;
        for (let e = 0; e < b; e++) {
          let best = 0;
          for (const s of reach[i * b + e]) {
            const from = Math.max(jlo[s.to], Math.floor(j / a + s.b)), to = Math.min(jhi[s.to], Math.floor((j + 1) / a + s.c)), base = offset[s.to] - jlo[s.to];
            for (let k = from; k <= to; k++) if (table[base + k] > best) best = table[base + k];
          }
          sum += best;
        }
        const at = offset[i] + j - jlo[i]; next[at] = sum;
        if (sum > top) top = sum;
        if (table[at] > 0 && sum / table[at] > worst) worst = sum / table[at];
      }
      for (let k = 0; k < next.length; k++) next[k] /= top;
      [table, next] = [next, table];
      this.steps++; this.logGrowth += Math.log(top); this.ratio = worst;
      return worst;
    },
    // Repeat the step until the largest ratio has settled.
    settle({most = 400, tolerance = 1e-6} = {}) {
      const seen = [];
      while (this.steps < most) { seen.push(this.step()); const n = seen.length; if (n > 30 && seen[n - 16] - seen[n - 1] < tolerance * seen[n - 1] && seen[n - 1] < b * (1 - 1e-9)) break; }
      return this;
    },
  };
  return grid;
}

// ---------- Exact copies of the Takagi graph inside itself ----------
// A column of level k of the Takagi function (b = 2) is the whole graph, scaled by a^k, plus a tilt.
// `digits` is the address of the column, most significant digit first, as a string of 0 and 1.
// The tilt is the sum of ±(2a)^j, j = 0 … k − 1, divided by (2a)^k: + where digit j + 1 is 0, − where
// it is 1. If the sum is zero the column is an exact copy of the whole graph (chapter "Where the two
// dimensions differ").
const digitSigns = digits => [...digits].map(d => d === '0' ? 1 : -1);
const signedSum = (digits, x) => digitSigns(digits).reduceRight((sum, sign) => sum * x + sign, 0);
export const columnTilt = (a, digits) => signedSum(digits, 2 * a) / (2 * a) ** digits.length;
// The number 2a between 1 and 2 for which the column has no tilt, or NaN if there is none. If the
// signed sum has several roots there, the smallest is returned.
export function zeroTiltRoot(digits) {
  // A root at 1 itself does not count: there a = 1/2, outside the range of this book.
  let lo = 1 + 1e-6, value = signedSum(digits, lo);
  for (let i = 1; i <= 4000; i++) {
    const hi = lo + (2 - 1e-9 - (1 + 1e-6)) / 4000, next = signedSum(digits, hi);
    if (value * next < 0 || next === 0) { let l = lo, h = hi; for (let n = 0; n < 80; n++) { const mid = (l + h) / 2; if (signedSum(digits, l) * signedSum(digits, mid) <= 0) h = mid; else l = mid; } return (l + h) / 2; }
    lo = hi; value = next;
  }
  return NaN;
}
// The Takagi function at the left end of the column: a finite sum.
export function takagiAtColumn(a, digits) {
  const k = digits.length, n = 2 ** k, i = parseInt(digits, 2); let sum = 0, weight = 1, r = i;
  for (let j = 0; j < k; j++) { sum += weight * WAVES.tent(r / n); weight *= a; r = (r * 2) % n; }
  return sum;
}
// The height that the copy maps to itself: every copy of every level lies on it.
export const copyHeight = (a, digits) => takagiAtColumn(a, digits) / (1 - a ** digits.length);
// The column of the sampled graph, stretched to the size of the whole graph: n + 1 values.
export function stretchedColumn(values, a, digits) {
  const k = digits.length, total = values.length - 1, per = total / 2 ** k, first = parseInt(digits, 2) * per, out = new Float64Array(per + 1);
  for (let j = 0; j <= per; j++) out[j] = (values[first + j] - values[first]) / a ** k;
  return out;
}
// Every address of k digits whose column has no tilt for some 2a between 1 and 2^(1/k): the cases
// in which the copies force the Assouad dimension above the box dimension. One of each mirror pair.
export function copyWords(k) {
  const words = [], limit = 2 ** (1 / k);
  for (let w = 2 ** (k - 1); w < 2 ** k; w++) {
    const digits = w.toString(2), root = zeroTiltRoot(digits);
    if (root > 1 && root < limit && Math.abs(signedSum(digits, root)) < 1e-9) words.push({digits, root, a: root / 2});
  }
  return words;
}
