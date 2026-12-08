// The Lyapunov exponent of the logistic map f(x) = r·x(1 − x). Pure functions, no DOM.

export const logistic = (r, x) => r * x * (1 - x);
export const slope = (r, x) => r * (1 - 2 * x);                 // f′(x)

// Special parameters. At SUPERSTABLE_2 the point ½ lies on the cycle of period 2; at DOUBLING_2 that cycle doubles.
export const SUPERSTABLE_2 = 1 + Math.sqrt(5), DOUBLING_2 = 1 + Math.sqrt(6);
export const START = .3;                                          // the starting point of every orbit, before the transient is thrown away

// The point reached from x0 after `skip` steps: for most r, a point on the attractor.
export function settle(r, {x0 = START, skip = 1000} = {}) {
  let x = x0;
  for (let k = 0; k < skip; k++) x = logistic(r, x);
  return x;
}

// The measured exponent: the mean of ln|f′(x_k)| over n steps, after `skip` steps that are thrown away.
// If the orbit lands exactly on ½, a term is −∞ and so is the mean.
export function lyapunov(r, {x0 = START, skip = 1000, n = 10000} = {}) {
  let x = settle(r, {x0, skip}), sum = 0;
  for (let k = 0; k < n; k++) { sum += Math.log(Math.abs(slope(r, x))); x = logistic(r, x); }
  return sum / n;
}

// Two orbits that start at x0 and x0 + gap, for n steps: their values a, b and the distance d = |a − b|.
export function pair(r, x0, gap, n) {
  const a = new Float64Array(n + 1), b = new Float64Array(n + 1), d = new Float64Array(n + 1);
  a[0] = x0; b[0] = x0 + gap;
  for (let k = 1; k <= n; k++) { a[k] = logistic(r, a[k - 1]); b[k] = logistic(r, b[k - 1]); }
  for (let k = 0; k <= n; k++) d[k] = Math.abs(a[k] - b[k]);
  return {a, b, d};
}
// The first step at which the distance is above `level`, or −1.
export const firstAbove = (d, level) => d.findIndex(v => v > level);
// The step at which the line gap·e^{λn} reaches `level`; Infinity if it never does.
export const predictedStep = (lambda, gap, level) => lambda > 0 ? Math.log(level / gap) / lambda : Infinity;
// The number of steps in which an error grows by a factor 10: one decimal digit is lost.
export const stepsPerDigit = lambda => lambda > 0 ? Math.LN10 / lambda : Infinity;

// The attracting cycle that the orbit of x0 reaches, if it has period at most maxPeriod:
// {period, points}, or null when no period is found within the tolerance.
export function findCycle(r, {x0 = START, skip = 5000, maxPeriod = 256, tol = 1e-9} = {}) {
  const x = settle(r, {x0, skip}), seen = [x];
  let y = x;
  for (let p = 1; p <= maxPeriod; p++) {
    y = logistic(r, y);
    if (Math.abs(y - x) < tol) {
      // check one more round, so that a slow approach is not taken for a cycle
      let z = y, ok = true;
      for (let k = 0; k < p; k++) { if (Math.abs(z - seen[k]) >= tol) { ok = false; break; } z = logistic(r, z); }
      if (ok) return {period: p, points: seen.slice(0, p)};
    }
    seen.push(y);
  }
  return null;
}
// The multiplier f′(x_1)···f′(x_p) of a cycle and its exponent (1/p)·ln|multiplier|.
export const multiplier = (r, points) => points.reduce((m, x) => m * slope(r, x), 1);
export const cycleExponent = (r, points) => Math.log(Math.abs(multiplier(r, points))) / points.length;

// The cycle of period 2 for 3 < r: x± = (r + 1 ± √((r + 1)(r − 3)))/(2r), with multiplier −r² + 2r + 4.
export function twoCycle(r) {
  const root = Math.sqrt((r + 1) * (r - 3));
  return [(r + 1 + root) / (2 * r), (r + 1 - root) / (2 * r)];
}
export const twoCycleMultiplier = r => -r * r + 2 * r + 4;

// The exponent where a formula gives it, for orbits that start at a typical point: {value, formula}, or null.
export function exactExponent(r) {
  const eps = 1e-12;
  if (Math.abs(r - 4) < eps) return {value: Math.LN2, formula: 'ln 2'};
  if (r > 0 && r < 1) return {value: Math.log(r), formula: 'ln r'};
  if (Math.abs(r - 1) < eps || Math.abs(r - 3) < eps || Math.abs(r - DOUBLING_2) < eps) return {value: 0, formula: 'ln 1'};
  if (Math.abs(r - 2) < eps || Math.abs(r - SUPERSTABLE_2) < eps) return {value: -Infinity, formula: 'ln 0'};
  if (r > 1 && r < 3) return {value: Math.log(Math.abs(2 - r)), formula: 'ln|2 − r|'};
  if (r > 3 && r < DOUBLING_2) return {value: .5 * Math.log(Math.abs(twoCycleMultiplier(r))), formula: '½ ln|4 + 2r − r²|'};
  return null;
}

// The change of variable at r = 4: x = h(θ) = sin²(πθ/2) turns f into the tent map T.
export const h = theta => Math.sin(Math.PI * theta / 2) ** 2;
export const hInverse = x => 2 / Math.PI * Math.asin(Math.sqrt(x));
export const tent = theta => theta <= .5 ? 2 * theta : 2 - 2 * theta;
export const hSlope = theta => Math.PI / 2 * Math.sin(Math.PI * theta);
// The fraction of [0, 1] in θ that h maps into [0, x]: (2/π)·arcsin √x. Its derivative is 1/(π√(x(1 − x))).
export const arcsineCDF = x => hInverse(x);
export const arcsineDensity = x => 1 / (Math.PI * Math.sqrt(x * (1 - x)));

// The parameters r of the curve: count values, evenly spaced from r0 to r1.
export const grid = (r0, r1, count) => Float64Array.from({length: count}, (_, k) => r0 + (r1 - r0) * k / (count - 1));

// A maker of the curve λ(r) and of the bifurcation strip, in slices. Each column of the strip is a histogram
// of the long-run values of x for one r, in `rows` bins (row 0 is x near 1, at the top).
// advance(ms) works for about that time and returns the fraction of the columns that is done.
export function curveMaker(r0, r1, count, {rows = 120, skip = 500, n = 1500, keep = 300, now = () => performance.now()} = {}) {
  const rs = grid(r0, r1, count), lambda = new Float64Array(count).fill(NaN), strip = new Uint16Array(count * rows);
  let next = 0;
  function column(i) {
    const r = rs[i];
    let x = settle(r, {skip}), sum = 0;
    for (let k = 0; k < n; k++) {
      sum += Math.log(Math.abs(slope(r, x)));
      if (k < keep) { const row = Math.min(rows - 1, Math.max(0, Math.floor((1 - x) * rows))); strip[row * count + i]++; }
      x = logistic(r, x);
    }
    lambda[i] = sum / n;
  }
  return {
    rs, lambda, strip, rows, count, keep,
    get done() { return next; },
    advance(ms = 8) {
      const end = now() + ms;
      do { if (next < count) column(next++); } while (next < count && now() < end);
      return next / count;
    }
  };
}

// The running mean along one run from x0: terms[k] = ln|f′(x_k)|, the stretch of pass k, and
// mean[k] = (terms[0] + … + terms[k]) / (k + 1). Also the states xs[0..n].
export function runningMean(r, x0, n) {
  const xs = new Float64Array(n + 1), terms = new Float64Array(n), mean = new Float64Array(n);
  xs[0] = x0; let sum = 0;
  for (let k = 0; k < n; k++) {
    terms[k] = Math.log(Math.abs(slope(r, xs[k]))); sum += terms[k]; mean[k] = sum / (k + 1);
    xs[k + 1] = logistic(r, xs[k]);
  }
  return {xs, terms, mean};
}

// The run at r = 4 in the coordinate θ = h⁻¹(x), as a list of binary digits. A bit is 0, 1 or null (not known).
// toBits(θ, n): the first n binary digits of θ in [0, 1).
export function toBits(theta, n) {
  const bits = []; let t = theta;
  for (let i = 0; i < n; i++) { t *= 2; if (t >= 1) { bits.push(1); t -= 1; } else bits.push(0); }
  return bits;
}
// One pass of the tent map on the digits: drop the first digit; if it was 1, flip the others (2 − 2θ).
// The new last digit was never stored: it is not known.
export function tentBits(bits) {
  const [first, ...rest] = bits;
  return [...(first ? rest.map(b => b === null ? null : 1 - b) : rest), null];
}
// The number of leading digits that are known, and the number of leading digits two lists have in common.
export const knownBits = bits => { let k = 0; while (k < bits.length && bits[k] !== null) k++; return k; };
export const commonBits = (a, b) => { let k = 0; while (k < a.length && a[k] !== null && a[k] === b[k]) k++; return k; };
// The interval of θ that the known digits leave open: [lo, lo + 2^−k].
export function bitsInterval(bits) {
  const k = knownBits(bits); let lo = 0;
  for (let i = 0; i < k; i++) lo += bits[i] * 2 ** -(i + 1);
  return [lo, lo + 2 ** -k];
}
// The decimals of x that are sure when x lies in [lo, hi]: the most places p (at most `places`) at which lo and hi
// round to the same decimal number. '' when they do not agree even when rounded to a whole number.
export function sureDigits(lo, hi, places = 15) {
  for (let p = places; p >= 0; p--) if (lo.toFixed(p) === hi.toFixed(p)) return lo.toFixed(p);
  return '';
}
// The x of a list of digits at r = 4, as the sure decimals of h over the open interval of θ.
export const bitsToX = bits => { const [lo, hi] = bitsInterval(bits); return sureDigits(h(lo), h(Math.min(1, hi))); };
