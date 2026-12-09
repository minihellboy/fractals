// Stretch and fold: the Hénon map and the Ikeda map of the plane. Pure functions, no DOM.

// Hénon's parameters (Commun. Math. Phys. 50, 1976).
export const HENON = {a: 1.4, b: .3};
// The Ikeda map in the form z ↦ 1 + u·z·e^{it}, t = 0.4 − 6/(1 + |z|²), with the usual value of u.
export const IKEDA = {u: .9};

// One step of each map.
export const henon = (x, y, {a, b} = HENON) => [1 - a * x * x + y, b * x];
export function ikeda(x, y, {u} = IKEDA) {
  const t = .4 - 6 / (1 + x * x + y * y), c = Math.cos(t), s = Math.sin(t);
  return [1 + u * (x * c - y * s), u * (x * s + y * c)];
}

// Each step is made of three parts, and the figure can stop after any of them.
// Hénon: fold (x, y) ↦ (x, y + 1 − a·x²), squeeze (x, y) ↦ (b·x, y), flip (x, y) ↦ (y, x).
// Ikeda: twist by the angle t, which depends only on the distance to 0; shrink by u; shift by 1 to the right.
// area(p) gives the factor by which each part multiplies signed areas; their product is the Jacobian determinant.
export const MAPS = {
  henon: {
    defaults: HENON, step: henon, names: ['fold', 'squeeze', 'flip'],
    parts: [(x, y, {a}) => [x, y + 1 - a * x * x], (x, y, {b}) => [b * x, y], (x, y) => [y, x]],
    area: ({b}) => [1, b, -1],
    jacobian: (x, y, {a, b}) => [-2 * a * x, 1, b, 0]
  },
  ikeda: {
    defaults: IKEDA, step: ikeda, names: ['twist', 'shrink', 'shift'],
    parts: [
      (x, y) => { const t = .4 - 6 / (1 + x * x + y * y), c = Math.cos(t), s = Math.sin(t); return [x * c - y * s, x * s + y * c]; },
      (x, y, {u}) => [u * x, u * y],
      (x, y) => [x + 1, y]
    ],
    area: ({u}) => [1, u * u, 1],
    jacobian(x, y, {u}) {
      const w = 1 + x * x + y * y, t = .4 - 6 / w, c = Math.cos(t), s = Math.sin(t), tx = 12 * x / (w * w), ty = 12 * y / (w * w);
      const X = x * c - y * s, Y = x * s + y * c;
      return [u * (c - Y * tx), u * (-s - Y * ty), u * (s + X * tx), u * (c + X * ty)];
    }
  }
};

// The Jacobian determinant of one whole step: −b for the Hénon map, u² for the Ikeda map. It does not depend on the point.
export const determinant = (kind, p) => MAPS[kind].area(p).reduce((m, f) => m * f, 1);

// The point after k parts, that is after k/3 steps.
export function applyParts(kind, p, k, x, y) {
  const parts = MAPS[kind].parts;
  for (let j = 0; j < k; j++) [x, y] = parts[j % 3](x, y, p);
  return [x, y];
}
// The factor by which the first k parts multiply areas (without the sign).
export function areaFactor(kind, p, k) {
  const f = MAPS[kind].area(p); let m = 1;
  for (let j = 0; j < k; j++) m *= Math.abs(f[j % 3]);
  return m;
}

// The two fixed points of the Hénon map: 1 − a·x² + b·x = x, y = b·x. They are real when a > −(1 − b)²/4.
export function henonFixedPoints({a, b} = HENON) {
  const d = Math.sqrt((1 - b) ** 2 + 4 * a);
  return [(-(1 - b) + d) / (2 * a), (-(1 - b) - d) / (2 * a)].map(x => [x, b * x]);
}
// The eigenvalues of the Jacobian matrix [[−2ax, 1], [b, 0]] at a point: the roots of λ² + 2ax·λ − b = 0.
export function henonEigenvalues(x, {a, b} = HENON) {
  const r = Math.sqrt(a * a * x * x + b);
  return [-a * x + r, -a * x - r];
}
// Hénon's trapping region: the quadrilateral ABCD of his equation (14). Its image lies inside it.
export const HENON_TRAP = [[-1.33, .42], [1.32, .133], [1.245, -.14], [-1.06, -.5]];
// Hénon's magnified frames, Figures 4, 5 and 6: [x0, x1, y0, y1]. Each holds the fixed point (0.6313…, 0.1894…).
export const HENON_FRAMES = [[.55, .70, .15, .21], [.625, .640, .185, .191], [.6305, .6320, .1889, .1895]];

// A fixed point of the Ikeda map, by Newton's method from a starting point.
export function ikedaFixedPoint(p = IKEDA, [x, y] = [.5, .3]) {
  for (let k = 0; k < 60; k++) {
    const [fx, fy] = ikeda(x, y, p), [a, b, c, d] = MAPS.ikeda.jacobian(x, y, p);
    const gx = fx - x, gy = fy - y, A = a - 1, D = d - 1, det = A * D - b * c;
    const dx = (gx * D - b * gy) / det, dy = (A * gy - c * gx) / det;
    x -= dx; y -= dy;
    if (Math.abs(dx) + Math.abs(dy) < 1e-15) break;
  }
  return [x, y];
}
// |1 + u·z·e^{it}| ≤ 1 + u|z|, so the disc |z| ≤ 1/(1 − u) is mapped into itself when u < 1.
export const ikedaTrapRadius = ({u} = IKEDA) => 1 / (1 - u);

// Is the point inside the convex polygon (corners in order, either orientation)?
export function insideConvex(poly, x, y) {
  let sign = 0;
  for (let i = 0; i < poly.length; i++) {
    const [x0, y0] = poly[i], [x1, y1] = poly[(i + 1) % poly.length], cross = (x1 - x0) * (y - y0) - (y1 - y0) * (x - x0);
    if (cross !== 0) { if (sign && Math.sign(cross) !== sign) return false; sign = Math.sign(cross); }
  }
  return true;
}
// Does the square with centre (cx, cy) and side `side` come into the region that the map keeps, within `within` steps?
// For the Hénon map that region is Hénon's quadrilateral, which is convex: the image is inside it when its outline is.
// For the Ikeda map it is the disc |z| ≤ 1/(1 − u).
export function squareIsSafe(kind, p, cx, cy, side, within = 3) {
  const h = side / 2, corners = [[cx - h, cy - h], [cx + h, cy - h], [cx + h, cy + h], [cx - h, cy + h]];
  if (kind === 'ikeda') { const R = ikedaTrapRadius(p); return corners.every(([x, y]) => x * x + y * y <= R * R); }
  for (let m = 0; m <= within; m++) {
    const o = m ? squareImage(kind, p, 3 * m, {cx, cy, side}, {tol: .005, start: 64}) : {xs: corners.map(c => c[0]), ys: corners.map(c => c[1]), count: 4};
    let inside = true; for (let i = 0; i < o.count && inside; i++) inside = insideConvex(HENON_TRAP, o.xs[i], o.ys[i]);
    if (inside) return true;
  }
  return false;
}

// The boundary of a square as a closed curve: s in [0, 4) runs once round it, one unit of s for each side.
export function squareLoop(cx, cy, side) {
  const h = side / 2, C = [[cx - h, cy - h], [cx + h, cy - h], [cx + h, cy + h], [cx - h, cy + h]];
  return s => { const k = Math.floor(s) % 4, t = s - Math.floor(s), [x0, y0] = C[k], [x1, y1] = C[(k + 1) % 4]; return [x0 + t * (x1 - x0), y0 + t * (y1 - y0)]; };
}

// The image of a closed curve under a map g, as a polygon. The map is one-to-one, so the image of the boundary of a
// square is the boundary of the image of the square. Pieces are cut in half until each chord is shorter than tol and
// the middle of the piece lies within tol/4 of the chord. Near the box [x0, x1, y0, y1] the finer boxTol is used.
// Returns {xs, ys, count}; the last point joins the first.
export function imageOutline(g, loop, {period = 4, tol = .01, box = null, boxTol = tol, start = 256, maxDepth = 26, maxPoints = 400000} = {}) {
  const xs = [], ys = [];
  const near = (ax, ay, bx, by, cx, cy, pad) => box && Math.max(ax, bx, cx) + pad >= box[0] && Math.min(ax, bx, cx) - pad <= box[1] && Math.max(ay, by, cy) + pad >= box[2] && Math.min(ay, by, cy) - pad <= box[3];
  function piece(s0, a, s1, b, depth) {
    const sm = (s0 + s1) / 2, m = g(...loop(sm));
    const chord = Math.hypot(b[0] - a[0], b[1] - a[1]), off = Math.hypot(m[0] - (a[0] + b[0]) / 2, m[1] - (a[1] + b[1]) / 2);
    const limit = near(a[0], a[1], b[0], b[1], m[0], m[1], chord + off) ? Math.min(tol, boxTol) : tol;
    if (depth < maxDepth && xs.length < maxPoints && (chord > limit || off > limit / 4)) { piece(s0, a, sm, m, depth + 1); piece(sm, m, s1, b, depth + 1); }
    else { xs.push(b[0]); ys.push(b[1]); }
  }
  let prev = g(...loop(0));
  for (let k = 0; k < start; k++) {
    const s0 = period * k / start, s1 = period * (k + 1) / start, next = g(...loop(s1 % period));
    piece(s0, prev, s1, next, 0); prev = next;
  }
  return {xs: Float64Array.from(xs), ys: Float64Array.from(ys), count: xs.length};
}
// The signed area (shoelace formula) and the length of a closed polygon.
export function polygonArea({xs, ys, count}) {
  let s = 0; for (let i = 0, j = count - 1; i < count; j = i++) s += xs[j] * ys[i] - xs[i] * ys[j];
  return s / 2;
}
export function polygonLength({xs, ys, count}) {
  let s = 0; for (let i = 0, j = count - 1; i < count; j = i++) s += Math.hypot(xs[i] - xs[j], ys[i] - ys[j]);
  return s;
}
// The outline of the square after k parts.
export const squareImage = (kind, p, k, square, options) => imageOutline((x, y) => applyParts(kind, p, k, x, y), squareLoop(square.cx, square.cy, square.side), options);

// A long orbit, counted into rasters. A raster is {x0, x1, y0, y1, w, h, counts: Uint32Array(w·h), hits}; hits counts
// the points that fall inside it. state = {x, y, n} is moved on by `count` steps. Points that run off to infinity stop the orbit.
export function accumulate(kind, p, state, count, rasters) {
  let {x, y} = state; const henonMap = kind === 'henon', {a, b, u} = p;
  const R = rasters.map(r => ({r, sx: r.w / (r.x1 - r.x0), sy: r.h / (r.y1 - r.y0)}));
  for (let k = 0; k < count; k++) {
    if (henonMap) { const nx = 1 - a * x * x + y; y = b * x; x = nx; }
    else { const t = .4 - 6 / (1 + x * x + y * y), c = Math.cos(t), s = Math.sin(t), nx = 1 + u * (x * c - y * s); y = u * (x * s + y * c); x = nx; }
    for (const {r, sx, sy} of R) {
      if (x < r.x0 || x >= r.x1 || y <= r.y0 || y > r.y1) continue;
      const i = Math.min(r.w - 1, Math.max(0, ((x - r.x0) * sx) | 0));
      const j = Math.min(r.h - 1, Math.max(0, ((r.y1 - y) * sy) | 0));
      r.counts[j * r.w + i]++; r.hits++;
    }
  }
  if (!Number.isFinite(x) || Math.abs(x) > 1e6) { x = NaN; y = NaN; }
  state.x = x; state.y = y; state.n += count;
  return state;
}
// A point on the attractor: the orbit from `start` after `skip` steps.
export function settle(kind, p, start = [.1, .1], skip = 2000) {
  let [x, y] = start; const step = MAPS[kind].step;
  for (let k = 0; k < skip; k++) [x, y] = step(x, y, p);
  return [x, y];
}

// The two Lyapunov exponents along an orbit. A tangent vector is moved by the Jacobian matrix and set back to length 1
// at each step; the mean logarithm of its growth is the largest exponent. The two exponents add up to ln |det|.
export function lyapunov(kind, p, {steps = 100000, skip = 1000, start = [.1, .1]} = {}) {
  const {step, jacobian} = MAPS[kind];
  let [x, y] = settle(kind, p, start, skip), vx = 1, vy = 0, sum = 0;
  for (let k = 0; k < steps; k++) {
    const [a, b, c, d] = jacobian(x, y, p), wx = a * vx + b * vy, wy = c * vx + d * vy, len = Math.hypot(wx, wy);
    sum += Math.log(len); vx = wx / len; vy = wy / len; [x, y] = step(x, y, p);
  }
  const largest = sum / steps, total = Math.log(Math.abs(determinant(kind, p)));
  return {largest, smallest: total - largest, total};
}

// The states of one run of the loop, for plotting: the start and the next `count` states (count + 1 points), after
// `skip` passes that are not kept. A state that runs off to infinity ends the list early.
export function orbitPoints(kind, p, start, count, skip = 0) {
  const step = MAPS[kind].step; let [x, y] = start;
  for (let k = 0; k < skip; k++) [x, y] = step(x, y, p);
  const xs = new Float64Array(count + 1), ys = new Float64Array(count + 1);
  let n = 0;
  for (; n <= count; n++) {
    if (!Number.isFinite(x) || Math.abs(x) > 1e6) break;
    xs[n] = x; ys[n] = y; [x, y] = step(x, y, p);
  }
  return {xs: xs.subarray(0, n), ys: ys.subarray(0, n), count: n};
}
// The two directions at a point that one pass multiplies by the eigenvalues λ of the Hénon map's Jacobian matrix:
// the vector (λ, b) for each λ, set to length 1. At the fixed point on the attractor, the first one (|λ| < 1) is the
// direction that is squeezed, the second (|λ| > 1) the direction that is stretched.
export function henonEigenvectors(x, p = HENON) {
  return henonEigenvalues(x, p).map(l => { const n = Math.hypot(l, p.b); return {value: l, dir: [l / n, p.b / n]}; });
}
