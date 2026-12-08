// Rotations of the circle and the circle map θ ↦ θ + Ω − (K/2π) sin 2πθ. Pure functions, no DOM.
// Angles are measured in turns: the circle is the interval [0, 1) with 0 and 1 joined.

export const GOLDEN = (Math.sqrt(5) - 1) / 2;   // the golden mean, 0.618…, as a fraction of a turn
export const SQRT2 = Math.SQRT2 - 1;            // the fractional part of √2
const TAU = 2 * Math.PI;
const frac = x => x - Math.floor(x);

// ---------- Part (a): the rotation θ ↦ θ + α mod 1 ----------

// The first n points of the orbit of θ0 under the rotation by α.
export function rotationOrbit(alpha, n, theta0 = 0) {
  return Float64Array.from({length: n}, (_, k) => frac(theta0 + k * alpha));
}

// The gaps that n points cut the circle into: for each point in circle order, the arc to the next point.
// Returns {order, gaps}: order[i] is the index (in the orbit) of the i-th point counted from 0, gaps[i] the arc after it.
// Points that coincide give gaps of length 0.
export function circleGaps(points) {
  const n = points.length, order = Array.from({length: n}, (_, i) => i).sort((a, b) => points[a] - points[b] || a - b);
  const gaps = new Float64Array(n);
  for (let i = 0; i < n; i++) { const a = points[order[i]], b = points[order[(i + 1) % n]]; gaps[i] = i + 1 < n ? b - a : 1 + b - a; }
  if (n === 1) gaps[0] = 1;
  return {order, gaps};
}

// The distinct lengths among the gaps, shortest first. Lengths closer than tol count as one. Gaps of length 0 are left out.
export function gapLengths(gaps, tol = 1e-9) {
  const sorted = [...gaps].filter(g => g > tol).sort((a, b) => a - b), out = [];
  for (const g of sorted) if (!out.length || g - out[out.length - 1].length > tol) out.push({length: g, count: 1}); else out[out.length - 1].count++;
  return out;
}
// The class of each gap: 0 for the shortest length, 1 for the next, 2 for the next; −1 for a gap of length 0.
export function gapClasses(gaps, lengths, tol = 1e-9) {
  return Array.from(gaps, g => g <= tol ? -1 : lengths.findIndex(l => Math.abs(l.length - g) <= tol));
}

// ---------- Part (b): the circle map ----------

// The lift of the circle map to the line: F(θ) = θ + Ω − (K/2π) sin 2πθ. It is increasing for 0 ≤ K ≤ 1.
export const lift = (theta, omega, K) => theta + omega - K / TAU * Math.sin(TAU * theta);

// The first n points of the orbit of θ0, on the circle.
export function circleOrbit(omega, K, n, theta0 = 0) {
  const out = new Float64Array(n); let t = theta0;
  for (let k = 0; k < n; k++) { out[k] = frac(t); t = lift(t, omega, K); }
  return out;
}

// The rotation number ρ(Ω, K) = lim (F^n(θ) − θ)/n, estimated from `steps` steps after `transient` steps.
// For a circle homeomorphism |F^n(θ) − θ − nρ| < 1, so the error is less than 1/steps.
export function rotationNumber(omega, K, {steps = 2000, transient = 0, theta0 = 0} = {}) {
  let t = theta0;
  for (let k = 0; k < transient; k++) t = lift(t, omega, K);
  const start = t;
  for (let k = 0; k < steps; k++) t = lift(t, omega, K);
  return (t - start) / steps;
}

// Whether the orbit of θ0 has settled on a cycle: after `transient` steps, the smallest q ≤ qMax with
// F^q(θ) = θ + p up to tol. Returns {p, q} or null.
export function lockedCycle(omega, K, {transient = 1500, qMax = 60, tol = 1e-9, theta0 = 0} = {}) {
  let t = theta0;
  for (let k = 0; k < transient; k++) t = lift(t, omega, K);
  const start = t;
  for (let q = 1; q <= qMax; q++) { t = lift(t, omega, K); const d = t - start, p = Math.round(d); if (Math.abs(d - p) < tol) return {p, q}; }
  return null;
}

// Compare ρ(Ω, K) with p/q exactly, for 0 ≤ K ≤ 1: −1 if ρ < p/q, 0 if ρ = p/q, +1 if ρ > p/q.
// G(x) = F^q(x) − p is increasing and G(x + 1) = G(x) + 1, so the sequence x, G(x), G(G(x)), … is monotone.
// If it moves by more than 1, G has no fixed point and ρ ≠ p/q; if it stops, it has reached a fixed point and ρ = p/q.
// Near the end of a step the sequence moves slowly; after `cap` steps it is taken to have stopped.
export function compareRotation(omega, K, p, q, cap = 4000) {
  const x0 = 0; let x = x0;
  for (let k = 0; k < cap; k++) {
    let y = x; for (let j = 0; j < q; j++) y = lift(y, omega, K); y -= p;
    if (y > x0 + 1) return 1;
    if (y < x0 - 1) return -1;
    if (Math.abs(y - x) < 1e-15) return 0;
    x = y;
  }
  return 0;
}

// G(x) − x for G = F^q − p, with its derivatives: [value, d/dx, d²/dx², d/dΩ].
function excess(x, omega, K, p, q) {
  const e = K / TAU; let y = x, dx = 1, dxx = 0, dw = 0;
  for (let j = 0; j < q; j++) {
    const s = Math.sin(TAU * y), f1 = 1 - K * Math.cos(TAU * y), f2 = TAU * K * s;
    dxx = f2 * dx * dx + f1 * dxx; dx = f1 * dx; dw = 1 + f1 * dw; y = y + omega - e * s;
  }
  return [y - x - p, dx - 1, dxx, dw];
}
// The largest (side = +1) or smallest (side = −1) value of G(x) − x over one turn, and dG/dΩ at that point.
// G(x) − x has period 1. It is sampled at 48q points; the best sample is refined by Newton's method on G′(x) = 1.
export function extremeExcess(omega, K, p, q, side = 1) {
  const n = 48 * q; let best = -Infinity, bx = 0;
  for (let i = 0; i < n; i++) { const x = i / n, v = side * excess(x, omega, K, p, q)[0]; if (v > best) { best = v; bx = x; } }
  let x = bx, r = excess(x, omega, K, p, q);
  for (let it = 0; it < 12; it++) {
    if (r[2] === 0) break;
    const nx = x - r[1] / r[2]; if (!(Math.abs(nx - x) < .5 / n)) break;   // stay near the best sample
    const nr = excess(nx, omega, K, p, q); if (side * nr[0] < side * r[0]) break;
    x = nx; r = nr; if (Math.abs(r[1]) < 1e-14) break;
  }
  return {value: r[0], slope: r[3], x};
}

// The step p/q of the staircase: the interval [left, right] of Ω where ρ(Ω, K) = p/q, for 0 < K ≤ 1.
// ρ ≥ p/q exactly when G(x) ≥ x for some x, and ρ ≤ p/q exactly when G(x) ≤ x for some x. So the left end is the
// root of Ω ↦ max (G(x) − x) and the right end the root of Ω ↦ min (G(x) − x). Both functions increase with Ω.
// They are solved by Newton's method, kept inside a bracket that bisection shrinks if a step goes outside.
// Since |ρ(Ω) − Ω| ≤ K/2π, the step lies in [p/q − K/2π, p/q + K/2π].
export function stepEdges(p, q, K, {tol = 1e-13} = {}) {
  if (K <= 0) return {left: p / q, right: p / q, width: 0};
  const root = side => {
    let a = p / q - K / TAU - 1e-9, b = p / q + K / TAU + 1e-9, w = p / q;
    for (let it = 0; it < 80; it++) {
      const {value, slope} = extremeExcess(w, K, p, q, side === 'left' ? 1 : -1);
      if (value < 0) a = w; else b = w;
      if (Math.abs(value) < tol || b - a < tol) break;
      let next = w - value / slope;
      if (!(next > a && next < b)) next = (a + b) / 2;
      w = next;
    }
    return w;
  };
  const left = root('left'), right = root('right');
  return {left, right: Math.max(left, right), width: Math.max(0, right - left)};
}

// The fractions p/q in [0, 1] with q ≤ qMax, in lowest terms, in increasing order (the Farey sequence).
export function farey(qMax) {
  const out = [];
  for (let q = 1; q <= qMax; q++) for (let p = 0; p <= q; p++) if (gcd(p, q) === 1) out.push({p, q});
  return out.sort((x, y) => x.p * y.q - y.p * x.q);
}
export function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }

// The staircase on a grid of Ω: for each Ω, the rotation number and the cycle {p, q} if one is found.
// A worker object: advance(ms) works for about that time and returns the fraction done.
export function staircase(K, from, to, columns, {steps = 1500, transient = 600, qMax = 60} = {}) {
  const omega = Float64Array.from({length: columns}, (_, i) => from + (to - from) * (i + .5) / columns);
  const rho = new Float64Array(columns).fill(NaN), cycle = new Array(columns).fill(null);
  let next = 0;
  const one = i => {
    const w = omega[i]; let t = 0;
    for (let k = 0; k < transient; k++) t = lift(t, w, K);
    const start = t; let found = null;
    for (let k = 1; k <= steps; k++) {
      t = lift(t, w, K);
      if (!found && k <= qMax) { const d = t - start, p = Math.round(d); if (Math.abs(d - p) < 1e-9) found = {p, q: k}; }
      if (found) break;
    }
    cycle[i] = found; rho[i] = found ? found.p / found.q : (t - start) / steps;
  };
  return {
    omega, rho, cycle,
    advance(ms = Infinity) { const end = performance.now() + ms; while (next < columns) { one(next++); if (performance.now() > end) break; } return next / columns; },
    get done() { return next >= columns; }
  };
}

// The widest steps among the columns of a finished staircase: [{p, q, from, to}] runs of equal cycles, widest first.
export function widestRuns(grid, count = 6) {
  const runs = [];
  for (let i = 0; i < grid.cycle.length;) {
    const c = grid.cycle[i]; let j = i + 1;
    if (c) { while (j < grid.cycle.length && grid.cycle[j] && grid.cycle[j].p * c.q === grid.cycle[j].q * c.p) j++; runs.push({p: c.p, q: c.q, from: i, to: j - 1}); }
    i = j;
  }
  return runs.sort((a, b) => (b.to - b.from) - (a.to - a.from)).slice(0, count);
}

// A worker that measures how much of 0 ≤ Ω ≤ 1 the steps with q ≤ qMax cover: the sum of their exact widths.
// advance(ms) returns the fraction of the steps done; result() gives {covered, steps: [{p, q, left, right, width}]}.
export function coverage(K, qMax) {
  const list = farey(qMax), steps = []; let next = 0;
  return {
    total: list.length,
    advance(ms = Infinity) {
      const end = performance.now() + ms;
      while (next < list.length) { const {p, q} = list[next++]; steps.push({p, q, ...stepEdges(p, q, K)}); if (performance.now() > end) break; }
      return next / list.length;
    },
    result() {
      // the steps 0/1 and 1/1 reach outside [0, 1]: only the part inside counts
      const covered = steps.reduce((s, x) => s + Math.max(0, Math.min(1, x.right) - Math.max(0, x.left)), 0);
      return {covered, steps};
    }
  };
}

// The outline of the Arnold tongue p/q for K = 0, Δ, 2Δ, …, 1: [{K, left, right}].
export function tongue(p, q, levels = 20, options = {}) {
  return Array.from({length: levels + 1}, (_, i) => { const K = i / levels; return K === 0 ? {K, left: p / q, right: p / q} : {K, ...stepEdges(p, q, K, {tol: 1e-7, ...options})}; });
}

// The parameters Ω_n where the cycle with rotation number F_n/F_(n+1) (F_n the Fibonacci numbers 1, 1, 2, 3, 5, …)
// passes through θ = 0: F^q(0) = p with p/q = F_n/F_(n+1). F^q(0) increases with Ω, so bisection finds Ω_n.
// Also the ratios (Ω_n − Ω_(n−1)) / (Ω_(n+1) − Ω_n) of successive differences. The fractions approach the golden mean.
export function goldenParameters(K, count = 18) {
  const fib = [1, 1]; while (fib.length < count + 2) fib.push(fib.at(-1) + fib.at(-2));
  const params = [];
  for (let n = 1; n <= count; n++) {
    const p = fib[n - 1], q = fib[n]; let a = p / q - K / TAU - 1e-9, b = p / q + K / TAU + 1e-9;
    for (let it = 0; it < 64 && b - a > 1e-16; it++) { const m = (a + b) / 2; let t = 0; for (let j = 0; j < q; j++) t = lift(t, m, K); if (t < p) a = m; else b = m; }
    params.push({p, q, omega: (a + b) / 2});
  }
  const ratios = params.slice(2).map((x, i) => (params[i + 1].omega - params[i].omega) / (x.omega - params[i + 1].omega));
  // the differences shrink like a geometric series with ratio 1/δ, δ the last ratio: its sum gives the limit of Ω_n
  const [a, b] = params.slice(-2), delta = ratios.at(-1);
  return {params, ratios, limit: b.omega + (b.omega - a.omega) / (delta - 1)};
}
