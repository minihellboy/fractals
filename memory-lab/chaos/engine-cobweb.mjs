// Mathematics of the exhibit "cobweb": orbits of the logistic map f(x) = r·x(1 − x), the cobweb path of an
// orbit, and an honest test of what the orbit does in the long run. Pure functions, no DOM.

export const STEPS = 5000;       // the long-run test looks at this many steps
export const MAX_PERIOD = 64;    // the largest period it looks for
export const WINDOW = 256;       // the last values that must repeat
export const TOL = 1e-9;         // "repeat" means: equal to 9 decimals

export const logistic = (r, x) => r * x * (1 - x);

// x0, x1, …, xn
export function orbit(r, x0, n) {
  const xs = new Float64Array(n + 1); xs[0] = x0;
  for (let k = 1; k <= n; k++) xs[k] = r * xs[k - 1] * (1 - xs[k - 1]);
  return xs;
}

// The fixed points in [0, 1]: where the graph meets the diagonal. rx(1 − x) = x gives x = 0 or x = 1 − 1/r.
export const fixedPoints = r => (r > 1 ? [0, 1 - 1 / r] : [0]);

// The cobweb of the first n steps: from (x0, 0) up to the graph, then across to the diagonal, and so on.
// Step k adds the corners (x_{k-1}, x_k) and (x_k, x_k).
export function cobwebPath(xs, n = xs.length - 1) {
  const pts = [[xs[0], 0]];
  for (let k = 1; k <= n; k++) pts.push([xs[k - 1], xs[k]], [xs[k], xs[k]]);
  return pts;
}

// What the orbit does after `steps` steps. It looks for the smallest p ≤ maxPeriod such that the last `window`
// values repeat after p steps, to within tol. It returns
//   {kind: 'settles', period: 1, cycle: [x], from}
//   {kind: 'cycle', period: p, cycle: [p values, smallest first, in the order of the orbit], from}
//   {kind: 'none', steps, maxPeriod}
// `from` is the first step from which the values repeat after p steps, to within tol, up to the end.
export function longRun(r, x0, {steps = STEPS, maxPeriod = MAX_PERIOD, window = WINDOW, tol = TOL} = {}) {
  const xs = orbit(r, x0, steps), start = steps - window;
  for (let p = 1; p <= maxPeriod; p++) {
    let ok = true;
    for (let n = start; n + p <= steps && ok; n++) if (!(Math.abs(xs[n + p] - xs[n]) <= tol)) ok = false;
    if (!ok) continue;
    let from = start;
    while (from > 0 && Math.abs(xs[from - 1 + p] - xs[from - 1]) <= tol) from--;
    const last = Array.from(xs.subarray(steps - p + 1, steps + 1));
    let low = 0; last.forEach((v, i) => { if (v < last[low]) low = i; });
    const cycle = [...last.slice(low), ...last.slice(0, low)];
    return {kind: p === 1 ? 'settles' : 'cycle', period: p, cycle, from};
  }
  return {kind: 'none', steps, maxPeriod};
}

// The exact orbit at r = 4: x_n = (1 − cos(2ⁿθ))/2 with θ = arccos(1 − 2x0).
export const exactAtFour = (x0, n) => (1 - Math.cos(2 ** n * Math.acos(1 - 2 * x0))) / 2;
