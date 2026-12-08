// Branching exponents: a tree in which every fork obeys d₀^Δ = d₁^Δ + d₂^Δ. Pure functions, no DOM.
//
// Each branch carries a flow. At a fork the left branch takes the share p of the flow and the right branch the share
// 1 − p. The flow in a branch is proportional to d^Δ, so the diameters are d₁ = p^(1/Δ) d₀ and d₂ = (1 − p)^(1/Δ) d₀.
// The lengths follow a second exponent D: l₁ = p^(1/D) l₀ and l₂ = (1 − p)^(1/D) l₀. Then every subtree is a scaled
// copy of the whole tree, and D is the similarity dimension of the set of tips.

export const LEONARDO = 2, MURRAY = 3;
export const DELTA_RANGE = [1.5, 4], SHARE_RANGE = [.1, .9], DIM_RANGE = [1.2, 3], GENERATIONS = [1, 10];
const DEG = 180 / Math.PI;

// The two shares of the flow at a fork.
export const shares = p => [p, 1 - p];

// The diameters of the two branches as fractions of the diameter of the parent: q^(1/Δ).
export const diameterRatios = (delta, p) => shares(p).map(q => q ** (1 / delta));

// The lengths of the two branches as fractions of the length of the parent: q^(1/D).
export const lengthRatios = (dim, p) => shares(p).map(q => q ** (1 / dim));

// One fork multiplies the total cross-section by σ = p^(2/Δ) + (1 − p)^(2/Δ).
export const areaFactor = (delta, p) => shares(p).reduce((s, q) => s + q ** (2 / delta), 0);

// One fork multiplies the total volume of a generation by p^(2/Δ + 1/D) + (1 − p)^(2/Δ + 1/D):
// the volume of a tube is proportional to d² l.
export const volumeFactor = (delta, dim, p) => shares(p).reduce((s, q) => s + q ** (2 / delta + 1 / dim), 0);

// The total cross-section, the mean speed of the flow and the total volume of generation n, each as a multiple
// of its value in the trunk (generation 0). The mean speed is the total flow divided by the total cross-section.
export function generation(delta, dim, p, n) {
  const sigma = areaFactor(delta, p), tau = volumeFactor(delta, dim, p);
  return {area: sigma ** n, speed: sigma ** -n, volume: tau ** n};
}

// The wall shear stress of laminar flow in a tube is 4ηQ/(πr³) ∝ Q/d³. With Q ∝ d^Δ it is ∝ d^(Δ − 3).
// The smallest and the largest value in generation n, as multiples of the value in the trunk.
export function shearRange(delta, p, n) {
  const [a, b] = diameterRatios(delta, p).map(r => r ** n), e = delta - 3;
  const v = [a ** e, b ** e];
  return [Math.min(...v), Math.max(...v)];
}

// The similarity dimension s of a set made of copies scaled by the ratios r: the root of Σ rᵢ^s = 1 (Moran's equation).
// The left side falls as s grows, so bisection finds the only root.
export function similarityDimension(ratios, tol = 1e-13) {
  const g = s => ratios.reduce((a, r) => a + r ** s, 0) - 1;
  let lo = 0, hi = 1;
  while (g(hi) > 0) hi *= 2;
  while (hi - lo > tol) { const mid = (lo + hi) / 2; if (g(mid) > 0) lo = mid; else hi = mid; }
  return (lo + hi) / 2;
}

// Murray (1926): the cost per unit length of a tube of radius r with flow Q is the power lost to friction,
// 8ηQ²/(πr⁴) by Poiseuille's law, plus the cost of the blood, bπr². It is smallest when Q = (π/4) √(b/η) r³.
export const murrayCost = (r, Q, eta, b) => 8 * eta * Q * Q / (Math.PI * r ** 4) + b * Math.PI * r * r;
export const murrayRadius = (Q, eta, b) => (16 * eta * Q * Q / (Math.PI ** 2 * b)) ** (1 / 6);
export const murrayFlow = (r, eta, b) => Math.PI / 4 * Math.sqrt(b / eta) * r ** 3;

// Murray's angles of minimum work (1926, J. Gen. Physiol.). A parent of radius r₀ splits into radii r₁ and r₂ with
// r₀³ = r₁³ + r₂³. The branches turn away from the direction of the parent by the angles x and y with
// cos x = (r₀⁴ + r₁⁴ − r₂⁴)/(2r₀²r₁²) and cos y = (r₀⁴ + r₂⁴ − r₁⁴)/(2r₀²r₂²). In radians.
export function murrayAngles(r0, r1, r2) {
  const c = (a, b, c) => Math.max(-1, Math.min(1, (a ** 4 + b ** 4 - c ** 4) / (2 * a * a * b * b)));
  return [Math.acos(c(r0, r1, r2)), Math.acos(c(r0, r2, r1))];
}
// The angles that the figure uses for the shares p and 1 − p: Murray's angles for the radii of Murray's law.
// They do not depend on Δ.
export const forkAngles = p => murrayAngles(1, ...diameterRatios(MURRAY, p));
export const degrees = a => a * DEG;

// The tree as a list of straight branches, generation 0 (the trunk) to generation n. The trunk starts at (0, 0) and
// points up (+y), with length 1 and diameter `trunk`. Each branch has its ends, its diameter d and length l, its share
// q of the total flow, its generation, the mean speed u of the flow in it (1 in the trunk: u = q/d² × trunk²), and the
// time `enter` at which a particle of the flow that left the base of the trunk at time 0 enters it (in transit times
// of the trunk). The left branch (share p) turns to the left.
export function tree({delta, dim, p, generations, trunk = .16}) {
  const dr = diameterRatios(delta, p), lr = lengthRatios(dim, p), [aL, aR] = forkAngles(p), q2 = shares(p);
  const out = [], turn = [aL, -aR];
  const grow = (x, y, angle, d, l, q, gen, enter) => {
    const x1 = x + l * Math.cos(angle), y1 = y + l * Math.sin(angle), u = q * (trunk / d) ** 2;
    out.push({x0: x, y0: y, x1, y1, d, l, q, gen, u, enter});
    if (gen === generations) return;
    const leave = enter + l / u;
    for (let i = 0; i < 2; i++) grow(x1, y1, angle + turn[i], d * dr[i], l * lr[i], q * q2[i], gen + 1, leave);
  };
  grow(0, 0, Math.PI / 2, trunk, 1, 1, 0, 0);
  return out;
}

// The smallest box around the tree, widened on every side by half the diameter of the trunk, the thickest branch.
// It does not depend on Δ, so the picture keeps its scale while Δ changes.
export function bounds(branches) {
  let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
  for (const b of branches) {
    x0 = Math.min(x0, b.x0, b.x1); x1 = Math.max(x1, b.x0, b.x1);
    y0 = Math.min(y0, b.y0, b.y1); y1 = Math.max(y1, b.y0, b.y1);
  }
  const h = branches[0].d / 2;
  return {x0: x0 - h, y0: y0 - h, x1: x1 + h, y1: y1 + h};
}
