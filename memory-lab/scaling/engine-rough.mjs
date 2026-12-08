// The Weierstrass function W(x) = Σ aⁿ cos(bⁿπx): its partial sums, its self-affinity, its dimension,
// and what a sampling with step h = 1/m sees of it. Pure functions.

export const B_CHOICES = [2, 3, 5];
export const A_MIN = .2, A_MAX = .95, N_MAX = 16, ZOOM_MAX = 3, M_MIN = 4, M_MAX = 256;

// One term aⁿ cos(bⁿπx), and the partial sum W_N(x) of the first N terms (n = 0, …, N − 1).
export const term = (a, b, n, x) => a ** n * Math.cos(Math.PI * b ** n * x);
export function partialSum(a, b, N, x, from = 0) {
  let s = 0;
  for (let n = from; n < N; n++) s += term(a, b, n, x);
  return s;
}

// The exponent α = −ln a / ln b with a = b^(−α). Each term n has amplitude aⁿ and wavelength 2/bⁿ.
export const holderExponent = (a, b) => -Math.log(a) / Math.log(b);

// Where ab > 1 the slopes π(ab)ⁿ of the terms grow without bound and the graph has dimension 2 + ln a / ln b
// (box dimension: Kaplan, Mallet-Paret and Yorke 1984; Hausdorff dimension for whole b: Shen 2018).
// Where ab ≤ 1 the dimension is 1. The tolerance makes a·b = 1 exact for a = 1/b typed as a decimal.
export function regime(a, b, tol = 1e-9) {
  const p = a * b;
  return p > 1 + tol ? 'rough' : p < 1 - tol ? 'smooth' : 'boundary';
}
export const dimension = (a, b) => regime(a, b) === 'rough' ? 2 + Math.log(a) / Math.log(b) : 1;

// A constant C with |W(x) − W(y)| ≤ C |x − y|^α for ab > 1 and |x − y| ≤ 1: the bound proved in the text.
export const holderConstant = (a, b) => Math.PI * b / (a * b - 1) + 2 / (1 - a);

// Frequency of term n in cycles per unit length: cos(bⁿπx) has period 2/bⁿ.
export const frequency = (b, n) => b ** n / 2;

// Sampling with step h = 1/m. A cosine of frequency f gives the same samples as one of frequency |f − km| for every
// whole k, so the samples show the frequency folded into [0, m/2].
export function aliasFrequency(f, m) {
  return Math.abs(f - m * Math.round(f / m));
}
// The samples resolve term n exactly when its frequency bⁿ/2 is below m/2, that is when bⁿ < m.
export const resolvedBySamples = (b, n, m) => b ** n < m;
export function termsResolved(b, N, m) {
  let k = 0;
  for (let n = 0; n < N; n++) if (resolvedBySamples(b, n, m)) k++;
  return k;
}

// cos(bⁿπ j/m) for whole numbers b, j, m, exact even where bⁿ is far beyond the precision of a float:
// bⁿ j/m is reduced modulo 2 with whole numbers.
export function sampledCos(b, n, j, m) {
  const mod = 2 * m;
  let r = 1 % mod;
  for (let k = 0; k < n; k++) r = (r * b) % mod;
  const phase = (r * (Math.abs(j) % mod)) % mod;
  return Math.cos(Math.PI * phase / m);
}

// The weight of term n in the picture at zoom z when the smooth part is removed: 1 for n ≥ z, 0 for n ≤ z − 1,
// and a linear fade between. At a whole zoom k exactly the first k terms are gone.
export function weight(n, z, removed) {
  return removed ? 1 - Math.min(1, Math.max(0, z - n)) : 1;
}
// The curve drawn at zoom z: Σ wₙ aⁿ cos(bⁿπx) over n < N.
export function shown(a, b, N, z, removed, x) {
  let s = 0;
  for (let n = 0; n < N; n++) { const w = weight(n, z, removed); if (w) s += w * term(a, b, n, x); }
  return s;
}
// The same curve at the sample x = j/m, computed with sampledCos.
export function shownSample(a, b, N, z, removed, j, m) {
  let s = 0;
  for (let n = 0; n < N; n++) { const w = weight(n, z, removed); if (w) s += w * a ** n * sampledCos(b, n, j, m); }
  return s;
}

// The window at zoom z: x from −b^(−z) to b^(−z), and heights a^z times those at zoom 0.
export const halfWidth = (b, z) => b ** -z;
export const heightScale = (a, z) => a ** z;

// The terms that a picture with `columns` columns can draw over a window of width `width`: a term is drawn if one of
// its cycles spans at least `per` columns. The others are shown as a band of half-height Σ wₙ aⁿ.
export function drawable(b, N, width, columns, per = 4) {
  let k = 0;
  while (k < N && frequency(b, k) * width * per <= columns) k++;
  return k;
}
export function hiddenAmplitude(a, N, from, z = 0, removed = false) {
  let s = 0;
  for (let n = from; n < N; n++) s += weight(n, z, removed) * a ** n;
  return s;
}

// The samples j/m that lie in the window [−w, w].
export function sampleIndices(m, w) {
  const top = Math.floor(m * w + 1e-9), out = [];
  for (let j = -top; j <= top; j++) out.push(j);
  return out;
}

// Box counting of the graph of scale·W_N over [0, 1] on a grid of side δ = 1/cells. In each column the range of the
// curve is taken from its two edges and sub − 1 points between them, placed at the fractional parts of 0.5 + k·φ with
// φ = (√5 − 1)/2. Points at a regular step would alias: for b = 2 and cells = 2ᵏ every fast wave would show the same
// value at all of them. boxColumns gives, for each column, the lowest and the highest box that the curve meets;
// boxCount adds them up, Σ (⌊max/δ⌋ − ⌊min/δ⌋ + 1). A numerical estimate, not a proof.
const PHI = (Math.sqrt(5) - 1) / 2;
export function boxColumns(a, b, N, cells, sub = 16, scale = 1, shift = 0) {
  const d = 1 / cells, out = [];
  let prev = shift + scale * partialSum(a, b, N, 0);
  for (let i = 0; i < cells; i++) {
    let lo = prev, hi = prev;
    for (let k = 1; k <= sub; k++) {
      const t = k === sub ? 1 : (.5 + k * PHI) % 1, v = shift + scale * partialSum(a, b, N, (i + t) * d);
      if (v < lo) lo = v; if (v > hi) hi = v;
      if (k === sub) prev = v;
    }
    out.push([Math.floor(lo / d), Math.floor(hi / d)]);
  }
  return out;
}
export function boxCount(a, b, N, cells, sub = 16, scale = 1, shift = 0) {
  let count = 0;
  for (const [lo, hi] of boxColumns(a, b, N, cells, sub, scale, shift)) count += hi - lo + 1;
  return count;
}

// The slope of the least-squares line through the points (xs[i], ys[i]).
export function fitSlope(xs, ys) {
  const n = xs.length, mx = xs.reduce((s, v) => s + v, 0) / n, my = ys.reduce((s, v) => s + v, 0) / n;
  let sxy = 0, sxx = 0;
  for (let i = 0; i < n; i++) { sxy += (xs[i] - mx) * (ys[i] - my); sxx += (xs[i] - mx) ** 2; }
  return sxy / sxx;
}

// The box-counting estimate of the dimension with boxes of side δ = b^(−k), k = 1, …, K: the counts, and the slope of
// ln count against ln(1/δ) over k = from, …, K. The curve is scaled by (1 − a)/2.2 and moved up by ½, so that it lies in
// the unit square and the boxes line up with its edges. Neither changes the dimension.
export function boxEstimate(a, b, {N = 16, K = 5, from = 2, sub = 16} = {}) {
  const scale = (1 - a) / 2.2, ks = Array.from({length: K}, (_, i) => i + 1);
  const counts = ks.map(k => boxCount(a, b, N, b ** k, sub, scale, .5));
  const use = ks.filter(k => k >= from);
  return {ks, counts, scale, slope: fitSlope(use.map(k => k * Math.log(b)), use.map(k => Math.log(counts[k - 1])))};
}

// The range of a function over each of `cols` columns of [x0, x1], from its edges and sub − 1 points between them
// (placed as in boxColumns). A curve with more detail than pixels is drawn as one vertical stroke per column.
export function columnRange(f, x0, x1, cols, sub = 12) {
  const lo = new Float64Array(cols), hi = new Float64Array(cols), d = (x1 - x0) / cols;
  let prev = f(x0);
  for (let i = 0; i < cols; i++) {
    let l = prev, h = prev;
    for (let k = 1; k <= sub; k++) {
      const t = k === sub ? 1 : (.5 + k * PHI) % 1, v = f(x0 + (i + t) * d);
      if (v < l) l = v; if (v > h) h = v;
      if (k === sub) prev = v;
    }
    lo[i] = l; hi[i] = h;
  }
  return {lo, hi};
}
