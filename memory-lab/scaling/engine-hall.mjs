// Mathematics of the exhibit "hall": a rectangular hall and its scale model, seen in plan.
// Sound paths come from image sources; the absorption of sound by air follows ISO 9613-1:1993.
// Pure functions, no DOM.
import {seededRandom} from '../engine.mjs';
import {fft} from '../work/engine.mjs';

export const T0 = 293.15, T01 = 273.16, P_REF = 101.325;        // kelvin, kelvin, kilopascal
export const C0 = 343.2;                                         // speed of sound at T0, m/s
export const soundSpeed = (T = T0) => C0 * Math.sqrt(T / T0);

// Molar concentration of water vapour, in per cent, from the relative humidity in per cent (ISO 9613-1, annex B).
export function molarWater(rh, T = T0, pa = P_REF) {
  const psat = P_REF * 10 ** (-6.8346 * (T01 / T) ** 1.261 + 4.6151);
  return rh * psat / pa;
}

// The two relaxation frequencies of the standard, in hertz: oxygen and nitrogen.
export function relaxation(h, T = T0, pa = P_REF) {
  const p = pa / P_REF;
  const fO = p * (24 + 4.04e4 * h * (0.02 + h) / (0.391 + h));
  const fN = p * (T / T0) ** -0.5 * (9 + 280 * h * Math.exp(-4.170 * ((T / T0) ** (-1 / 3) - 1)));
  return {fO, fN};
}

// The attenuation coefficient of the standard, in decibels per metre, at frequency f in hertz.
// air = {rh} (relative humidity in per cent) or {h} (molar concentration of water vapour in per cent).
export function absorption(f, {rh = 50, h = null, T = T0, pa = P_REF} = {}) {
  const hw = h ?? molarWater(rh, T, pa), {fO, fN} = relaxation(hw, T, pa), t = T / T0, f2 = f * f;
  return 8.686 * f2 * (1.84e-11 * (P_REF / pa) * Math.sqrt(t)
    + t ** -2.5 * (0.01275 * Math.exp(-2239.1 / T) / (fO + f2 / fO) + 0.1068 * Math.exp(-3352.0 / T) / (fN + f2 / fN)));
}
// The part that remains without molecular relaxation: viscosity and heat conduction.
export const classical = (f, T = T0, pa = P_REF) => 8.686 * f * f * 1.84e-11 * (P_REF / pa) * Math.sqrt(T / T0);

// The hall: a rectangle in plan, lengths in metres. The walls keep the fraction WALL of the energy at each reflection.
export const HALL = {Lx: 36, Ly: 24, source: [7, 9], listener: [25, 16]};
export const WALL = 0.8;
export const HALL_AIR = {rh: 50}, DRY_AIR = {rh: 2};
export const BANDS = [125, 250, 500, 1000, 2000, 4000];
export const T_MAX = 0.4;                                        // seconds of the echogram, in the hall

// The image of the source for the reflection indices (i, j): i reflections across the walls x = 0 and x = Lx, j across y = 0 and y = Ly.
const image1 = (i, L, a) => (i % 2 === 0 ? i * L + a : (i + 1) * L - a);
export function imageSource(i, j, hall = HALL) {
  return [image1(i, hall.Lx, hall.source[0]), image1(j, hall.Ly, hall.source[1])];
}

// Every path from the source to the listener up to the length cMax, as {i, j, x, y, d, bounces}, shortest first.
export function paths(maxLength, hall = HALL) {
  const out = [], n = Math.ceil(maxLength / Math.min(hall.Lx, hall.Ly)) + 1;
  for (let i = -n; i <= n; i++) for (let j = -n; j <= n; j++) {
    const [x, y] = imageSource(i, j, hall), d = Math.hypot(x - hall.listener[0], y - hall.listener[1]);
    if (d <= maxLength) out.push({i, j, x, y, d, bounces: Math.abs(i) + Math.abs(j)});
  }
  return out.sort((a, b) => a.d - b.d || a.bounces - b.bounces);
}

// The path in the room: the straight line from the image to the listener, folded back into the rectangle at each wall.
const fold = (v, L) => { const m = ((v % (2 * L)) + 2 * L) % (2 * L); return m > L ? 2 * L - m : m; };
export function foldedPath(p, hall = HALL) {
  const [x0, y0] = [p.x, p.y], [x1, y1] = hall.listener, ts = [0, 1];
  const cross = (a, b, L) => {
    const lo = Math.min(a, b), hi = Math.max(a, b);
    for (let k = Math.ceil(lo / L); k * L <= hi; k++) if (b !== a) { const t = (k * L - a) / (b - a); if (t > 0 && t < 1) ts.push(t); }
  };
  cross(x0, x1, hall.Lx); cross(y0, y1, hall.Ly);
  return [...new Set(ts)].sort((a, b) => a - b).map(t => [fold(x0 + t * (x1 - x0), hall.Lx), fold(y0 + t * (y1 - y0), hall.Ly)]);
}

// One room of the comparison. scale s ≤ 1 shrinks every length; f is the frequency at which it is measured;
// air is the air in the room, or 'ideal' for the absorption that the similarity rule asks for.
//   level: decibels relative to the direct sound without any loss in air
export function echogram({scale = 1, f = 1000, air = HALL_AIR, idealFor = null, hall = HALL, T = T0}) {
  const c = soundSpeed(T), m = air === 'ideal' ? absorption(idealFor.f, idealFor.air) / scale : absorption(f, air);
  const list = paths(c * T_MAX, hall), d0 = list[0].d;
  return {
    scale, f, c, m, lambda: c / f, length: hall.Lx * scale,
    arrivals: list.map(p => ({...p, t: scale * p.d / c,
      level: -20 * Math.log10(p.d / d0) + 10 * p.bounces * Math.log10(WALL) - m * scale * p.d,
      air: m * scale * p.d})),
  };
}

// The comparison in the figure. n is the scale 1 : n, f the frequency in the hall.
// scaleFrequency: the model is measured at n·f, otherwise at f. air: 'room', 'dry' or 'ideal'.
export function compare({n = 10, f = 2000, scaleFrequency = true, air = 'room'} = {}) {
  const s = 1 / n, fm = scaleFrequency ? f * n : f;
  const hall = echogram({scale: 1, f, air: HALL_AIR});
  // the needed absorption makes the model's echogram equal to the hall's: m′ = m(f)/s. With the frequency scaled, f = s·f′.
  const model = echogram({scale: s, f: fm, air: air === 'room' ? HALL_AIR : air === 'dry' ? DRY_AIR : 'ideal', idealFor: {f, air: HALL_AIR}});
  return {n, s, f, fm, hall, model, needed: absorption(f, HALL_AIR) / s};
}

// The latest arrival at or before time t (in hall seconds), as an index into the arrivals; −1 before the direct sound.
export function lastArrival(arrivals, t, scale = 1) {
  let k = -1; arrivals.forEach((a, i) => { if (a.t <= t * scale + 1e-12) k = i; }); return k;
}

// ---- Additions for the article form of the chapter ----

// The hall with every length multiplied by s.
export function scaledHall(s, hall = HALL) {
  return {Lx: hall.Lx * s, Ly: hall.Ly * s, source: hall.source.map(v => v * s), listener: hall.listener.map(v => v * s)};
}

// A short tone burst of frequency f: a sine under a Gaussian window of about two periods. tau is the time
// since the burst passed, in seconds.
export const burst = (tau, f) => { const u = f * tau; return Math.sin(2 * Math.PI * u) * Math.exp(-u * u / 1.44); };

// The sound pressure at the point (x, y) of a room at the time t after the burst left the source, as a sum over
// the image sources up to `order` reflections. scale s: the room is the hall with every length times s, and
// (x, y) are in the metres of that room. The amplitude falls as 1/√(distance in hall metres) (a wave in the
// plane), and each wall keeps √WALL of the pressure. The levels are relative, so only their ratios matter.
export function imageList(scale = 1, order = 3, hall = HALL) {
  const room = scaledHall(scale, hall), out = [];
  for (let i = -order; i <= order; i++) for (let j = -order; j <= order; j++) {
    const b = Math.abs(i) + Math.abs(j);
    if (b <= order) { const [x, y] = imageSource(i, j, room); out.push({x, y, bounces: b, gain: Math.sqrt(WALL) ** b}); }
  }
  return out;
}
// cut: leave out the images whose burst is more than `cut` periods away (the window is below 0.2 % at 3).
export function field(x, y, t, {scale = 1, f = 125, images = imageList(scale), c = soundSpeed(), cut = Infinity} = {}) {
  let p = 0;
  const lo = Math.max(0, c * (t - cut / f)), hi = c * (t + cut / f), lo2 = lo * lo, hi2 = hi * hi;
  for (const im of images) {
    const dx = x - im.x, dy = y - im.y, d2 = dx * dx + dy * dy;
    if (d2 < lo2 || d2 > hi2) continue;
    const d = Math.sqrt(d2);
    p += im.gain * burst(t - d / c, f) / Math.sqrt(Math.max(d / scale, 1));
  }
  return p;
}
// The length of the room in wavelengths: a number without units that the model must keep.
export const wavelengths = (f, scale = 1, hall = HALL, c = soundSpeed()) => hall.Lx * scale * f / c;

// The three numbers without units of the room (dimensional analysis): c t / L, f L / c and m L,
// for a room of scale s measured at the frequency f in the air `air` ('ideal' asks for m(f_hall)/s).
export function groups({scale = 1, f = 2000, air = HALL_AIR, t = 0, idealFor = null, hall = HALL}) {
  const c = soundSpeed(), L = hall.Lx * scale, m = air === 'ideal' ? absorption(idealFor.f, idealFor.air) / scale : absorption(f, air);
  return {time: c * t / L, waves: f * L / c, air: m * L};
}

// A law y = F(x) keeps its form under a change of unit x → k x when F(k x) = g(k) F(x) for all x.
// Three candidates; unitMismatch measures how far F(k x)/g(k) is from F(x), in decades, on 0.1 ≤ x ≤ 10,
// with g(k) = F(k)/F(1). It is 0 exactly when the law keeps its form for this k (on the sampled points).
export const LAWS = {
  power: x => x ** 1.5,
  exponential: x => Math.exp(-x),
  wiggle: x => x * (2 + Math.cos(2 * Math.PI * Math.log(x) / Math.log(3))),
};
export function unitMismatch(F, k, samples = 201) {
  const g = F(k) / F(1);
  let worst = 0;
  for (let i = 0; i < samples; i++) { const x = 10 ** (-1 + 2 * i / (samples - 1)); worst = Math.max(worst, Math.abs(Math.log10(F(k * x) / (g * F(x))))); }
  return worst;
}

// ---- Audible scale-model hall: multiband handclap impulse response ----
// Seven octave bands spanning human speech and clap brightness; ISO 9613-1 air absorption is applied per band and
// per reflection path, so room air at 1:10 visibly and audibly damps the high frequencies while dried air restores them.
export const AUDIO_BANDS = [125, 250, 500, 1000, 2000, 4000, 8000];
const CLAP_FFT = 512, CLAP_LEN = 256;

// Decompose a short seeded handclap into contiguous raised-cosine bands whose spectra sum identically to 1.
const clapCache = new Map();
function clapKernels(rate) {
  if (clapCache.has(rate)) return clapCache.get(rate);
  const rand = seededRandom(42), base = new Float64Array(CLAP_FFT);
  const attack = Math.max(1, Math.round(rate * .0006)), decay = rate * .0022;
  for (let i = 0; i < CLAP_LEN; i++) {
    const env = i < attack ? i / attack : Math.exp(-(i - attack) / decay);
    const noise = (rand() * 2 - 1) + .45 * Math.sin(2 * Math.PI * 1350 * i / rate);
    base[i] = env * noise;
  }
  const re0 = Float64Array.from(base), im0 = new Float64Array(CLAP_FFT);
  fft(re0, im0);
  // crossover edges midway in log frequency between consecutive octave bands
  const edges = AUDIO_BANDS.slice(0, -1).map((f, i) => Math.sqrt(f * AUDIO_BANDS[i + 1]));
  const kernels = AUDIO_BANDS.map((_, b) => {
    const re = new Float64Array(CLAP_FFT), im = new Float64Array(CLAP_FFT);
    for (let k = 0; k < CLAP_FFT; k++) {
      const f = Math.min(k, CLAP_FFT - k) * rate / CLAP_FFT;
      const lo = b === 0 ? -1 : edges[b - 1], hi = b === AUDIO_BANDS.length - 1 ? Infinity : edges[b];
      if (f >= lo && f < hi) { re[k] = re0[k]; im[k] = im0[k]; }
    }
    fft(re, im, true);
    return Float32Array.from(re.subarray(0, CLAP_LEN));
  });
  clapCache.set(rate, kernels);
  return kernels;
}

// Synthesize a handclap in the hall (scale = 1, stretch = 1) or in a 1:n model (scale = 1/n) played back stretched
// by `stretch` in time (so listening frequency f comes from physical frequency stretch·f in the model).
// Returns {samples, rate, bandEnergy} normalized to a shared lossless reference so hall and model levels stay directly comparable.
export function clapResponse({scale = 1, air = 'room', stretch = 1, rate = 44100, duration = .75, hall = HALL, T = T0} = {}) {
  const c = soundSpeed(T), list = paths(c * duration, hall), d0 = list[0].d;
  const kernels = clapKernels(rate), nb = AUDIO_BANDS.length;
  const airObj = air === 'dry' ? DRY_AIR : HALL_AIR;
  const ms = AUDIO_BANDS.map(f => air === 'ideal' ? absorption(f * stretch * scale, HALL_AIR) / scale : absorption(f * stretch, airObj));
  const lead = Math.round(.008 * rate), tail = Math.ceil(duration * scale * stretch * rate) + CLAP_LEN + lead + 64;
  const out = new Float32Array(tail), bandEnergy = new Float64Array(nb);
  const wBand = new Float64Array(nb);
  for (const p of list) {
    const geo = (d0 / p.d) * Math.sqrt(WALL) ** p.bounces * (p.bounces % 2 === 0 ? 1 : -1);
    const idx = lead + Math.round((p.d - d0) / c * scale * stretch * rate);
    if (idx + CLAP_LEN >= tail) continue;
    const dist = scale * p.d;
    for (let b = 0; b < nb; b++) {
      const g = geo * 10 ** (-ms[b] * dist / 20);
      wBand[b] = g; bandEnergy[b] += g * g;
    }
    for (let j = 0; j < CLAP_LEN; j++) {
      let s = 0;
      for (let b = 0; b < nb; b++) s += wBand[b] * kernels[b][j];
      out[idx + j] += s;
    }
  }
  // normalize by a fixed reference peak (direct clap with no air loss) so hall vs model loudness/timbre are directly comparable
  let refPeak = 0;
  for (let j = 0; j < CLAP_LEN; j++) {
    let s = 0; for (let b = 0; b < nb; b++) s += kernels[b][j];
    refPeak = Math.max(refPeak, Math.abs(s));
  }
  const norm = .78 / (refPeak || 1);
  for (let i = 0; i < out.length; i++) out[i] = Math.max(-1, Math.min(1, out[i] * norm));
  return {samples: out, rate, bandEnergy};
}
