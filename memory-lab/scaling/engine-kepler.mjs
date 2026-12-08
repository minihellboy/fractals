// Mechanical similarity in the potential V(r) = r^k / k: the period law T ∝ r^(1 − k/2), the race of two circular
// orbits, and the time averages of the kinetic and the potential energy along one orbit (the virial theorem).
// Pure functions. The mass is 1, and the force is −r^(k−1) toward the centre, so it attracts for k = −1, 1 and 2.

export const KS = [-1, 1, 2];
// The four guesses of the figure: T₂/T₁ = λ^p for p = 0 (the same period), 1/2, 1 and 3/2.
export const GUESSES = [0, .5, 1, 1.5];
export const TAU = 2 * Math.PI;

export const potential = (k, r) => r ** k / k;
export const force = (k, r) => r ** (k - 1);                 // its size; it points to the centre
export const exponent = k => 1 - k / 2;                      // T ∝ r^(1 − k/2)
// On a circle of radius r the force gives the centripetal acceleration: v²/r = r^(k−1), so v = r^(k/2).
export const circularSpeed = (k, r) => r ** (k / 2);
export const circularPeriod = (k, r) => TAU * r / circularSpeed(k, r);
export const periodRatio = (k, lambda) => lambda ** exponent(k);

// One step of the velocity Verlet method for the force −r^(k−2) (x, y). s = {x, y, vx, vy}.
function step(k, s, dt) {
  let f = -((s.x * s.x + s.y * s.y) ** ((k - 2) / 2));
  s.vx += .5 * dt * f * s.x; s.vy += .5 * dt * f * s.y;
  s.x += dt * s.vx; s.y += dt * s.vy;
  f = -((s.x * s.x + s.y * s.y) ** ((k - 2) / 2));
  s.vx += .5 * dt * f * s.x; s.vy += .5 * dt * f * s.y;
}

// The path from the start {x, y, vx, vy}: the positions after 0, 1, …, steps steps of size dt, as [x, y] pairs.
export function path(k, start, dt, steps) {
  const s = {...start}, out = [[s.x, s.y]];
  for (let n = 0; n < steps; n++) { step(k, s, dt); out.push([s.x, s.y]); }
  return out;
}

// The period of the circular orbit of radius r, measured by integration and not taken from the law. The body starts
// at (r, 0) with the circular speed, straight up. The time step dt is the same for every radius and every k, so that
// the step does not carry the law in itself. The period is the time at which the angle, followed without jumps,
// reaches 2π, found by linear interpolation between two steps.
export const RACE_STEP = TAU / 20000;
export function measuredPeriod(k, r, {dt = RACE_STEP} = {}) {
  const v = circularSpeed(k, r), s = {x: r, y: 0, vx: 0, vy: v};
  let angle = 0, last = 0, t = 0, drift = 0;
  for (let n = 1; n <= 1e7; n++) {
    step(k, s, dt);
    const a = Math.atan2(s.y, s.x), next = angle + ((a - last + 3 * Math.PI) % TAU) - Math.PI;
    drift = Math.max(drift, Math.abs(Math.hypot(s.x, s.y) - r) / r);
    if (next >= TAU) return {period: t + dt * (TAU - angle) / (next - angle), steps: n, dt, radiusDrift: drift};
    angle = next; last = a; t += dt;
  }
  return {period: NaN, steps: 0, dt, radiusDrift: drift};
}

// The race of part (a): the inner orbit has radius 1 and the outer one radius λ. The ratio of the periods is
// measured by integration, and it is compared with the law λ^(1 − k/2) and with a guess λ^p.
export function race(k, lambda, guess = null) {
  const inner = measuredPeriod(k, 1).period, outer = measuredPeriod(k, lambda).period, measured = outer / inner;
  return {inner, outer, measured, law: periodRatio(k, lambda), guess: guess === null ? null : lambda ** guess};
}

// The angle of a body on a circle after `laps` laps of the inner orbit, if its period is `ratio` times the inner one.
// The angle is measured from the start, at the top of the circle, and it grows counterclockwise.
export const angleAfter = (laps, ratio) => TAU * laps / ratio;

// Part (b): the orbit that starts at (1, 0) with the speed `speed` times the circular speed, straight up. For
// k = −1 the orbit is bounded when the speed factor is below √2. The orbit is integrated up to time tMax with
// steps of dt. Every `every` steps it keeps the time, the position, 2K, kV = r^k, the integrals of 2K and of kV
// from 0 (by the trapezoid rule, at the full resolution), and the product r·p = x vx + y vy.
export const ORBIT = {tMax: 10 * TAU, dt: TAU / 20000, every: 25};
export function virialOrbit(k, speed, {tMax = ORBIT.tMax, dt = ORBIT.dt, every = ORBIT.every} = {}) {
  const steps = Math.round(tMax / dt), n = Math.floor(steps / every) + 1;
  const out = {k, speed, dt, energy: .5 * speed * speed + potential(k, 1), t: new Float64Array(n), x: new Float64Array(n), y: new Float64Array(n),
    twoK: new Float64Array(n), kV: new Float64Array(n), int2K: new Float64Array(n), intKV: new Float64Array(n), rp: new Float64Array(n), energyError: 0};
  const s = {x: 1, y: 0, vx: 0, vy: speed};
  const kin = () => s.vx * s.vx + s.vy * s.vy, pot = () => (s.x * s.x + s.y * s.y) ** (k / 2);
  let a = kin(), b = pot(), i2 = 0, iv = 0, j = 0;
  const keep = t => { out.t[j] = t; out.x[j] = s.x; out.y[j] = s.y; out.twoK[j] = a; out.kV[j] = b; out.int2K[j] = i2; out.intKV[j] = iv; out.rp[j] = s.x * s.vx + s.y * s.vy; j++; };
  keep(0);
  for (let m = 1; m <= steps; m++) {
    step(k, s, dt);
    const a1 = kin(), b1 = pot();
    i2 += .5 * dt * (a + a1); iv += .5 * dt * (b + b1); a = a1; b = b1;
    const e = .5 * a + b / k; out.energyError = Math.max(out.energyError, Math.abs(e - out.energy) / Math.abs(out.energy || 1));
    if (m % every === 0) keep(m * dt);
  }
  out.length = j;
  out.rMax = 0; for (let i = 0; i < j; i++) out.rMax = Math.max(out.rMax, Math.hypot(out.x[i], out.y[i]));
  return out;
}

// The index of the last kept sample at or before time t.
export const sampleAt = (orbit, t) => Math.max(0, Math.min(orbit.length - 1, Math.floor(t / (orbit.dt * ORBIT.every) + 1e-9)));

// The running averages of 2K and of kV from 0 to the time of sample i, and the remainder r·p / t.
export function averages(orbit, i) {
  const t = orbit.t[i];
  if (!(t > 0)) return {t: 0, twoK: NaN, kV: NaN, difference: NaN, remainder: NaN};
  return {t, twoK: orbit.int2K[i] / t, kV: orbit.intKV[i] / t, difference: (orbit.int2K[i] - orbit.intKV[i]) / t, remainder: (orbit.rp[i] - orbit.rp[0]) / t};
}

// The limit of both averages: 2⟨K⟩ = k⟨V⟩ and ⟨K⟩ + ⟨V⟩ = E give 2⟨K⟩ = k⟨V⟩ = 2kE/(k + 2).
export const virialLimit = (k, energy) => 2 * k * energy / (k + 2);

// The speed factors for which the orbit of part (b) stays bounded: below √2 for gravity, any speed otherwise.
export const bounded = (k, speed) => k > 0 || .5 * speed * speed + potential(k, 1) < 0;

// ---- Additions for the article form of the chapter ----

// The least-squares slope of log y against log x: the exponent p of the best power law y = C x^p.
export function logSlope(xs, ys) {
  const u = xs.map(Math.log), v = ys.map(Math.log), n = u.length;
  const mu = u.reduce((a, b) => a + b, 0) / n, mv = v.reduce((a, b) => a + b, 0) / n;
  let num = 0, den = 0;
  for (let i = 0; i < n; i++) { num += (u[i] - mu) * (v[i] - mv); den += (u[i] - mu) ** 2; }
  return num / den;
}

// The radii of the log–log figure: nine circles from 1/4 to 4, a factor √2 apart.
export const RADII = Array.from({length: 9}, (_, i) => 2 ** (i / 2 - 2));

// The positions after every step from the start {x, y, vx, vy}, as two arrays, up to `steps` steps of size dt.
export function track(k, start, dt, steps) {
  const s = {...start}, x = new Float64Array(steps + 1), y = new Float64Array(steps + 1);
  x[0] = s.x; y[0] = s.y;
  for (let n = 1; n <= steps; n++) { step(k, s, dt); x[n] = s.x; y[n] = s.y; }
  return {x, y, dt, length: steps + 1};
}

// The position on a track at time t, by linear interpolation between two steps.
export function positionAt(tr, t) {
  const u = Math.max(0, Math.min(tr.length - 1, t / tr.dt)), i = Math.min(tr.length - 2, Math.floor(u)), f = u - i;
  return [tr.x[i] + f * (tr.x[i + 1] - tr.x[i]), tr.y[i] + f * (tr.y[i + 1] - tr.y[i])];
}

// Mechanical similarity, tested by running the program twice. The small run starts at (1, 0) with `speed` times
// the circular speed, straight up. The large run starts at (λ, 0) with λ/τ times that velocity. Both runs use the
// same fixed step dt, so the step does not carry the law. The large run lasts `window` = laps · 2π · max(1, τ);
// the small run lasts long enough to give r(t/τ) over the whole window. gap is the largest distance between the
// large run and λ · r(t/τ), as a fraction of λ, checked at every step of the large run. With the option tau, any
// other clock factor can be tried.
export const SIMILAR = {speed: .8, dt: TAU / 10000, laps: 2};
export function similarity(k, lambda, {speed = SIMILAR.speed, dt = SIMILAR.dt, laps = SIMILAR.laps, tau = lambda ** exponent(k)} = {}) {
  const window = laps * TAU * Math.max(1, tau);
  const small = track(k, {x: 1, y: 0, vx: 0, vy: speed}, dt, Math.ceil(window / Math.min(1, tau) / dt) + 1);
  const big = track(k, {x: lambda, y: 0, vx: 0, vy: speed * lambda / tau}, dt, Math.ceil(window / dt));
  let gap = 0;
  for (let j = 0; j < big.length; j++) {
    const [px, py] = positionAt(small, j * dt / tau);
    gap = Math.max(gap, Math.hypot(big.x[j] - lambda * px, big.y[j] - lambda * py) / lambda);
  }
  return {k, lambda, tau, speed, window, small, big, gap};
}
