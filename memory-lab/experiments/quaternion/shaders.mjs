// WebGL2 (GLSL ES 3.00) and WebGL1 (GLSL ES 1.00) shaders for 4D Quaternion (ℍ) and Bicomplex (𝔹) Julia raymarching.
// Features:
//  - Quaternion squaring q² = (w² - |v|², 2 w v) with scalar operator-norm squared bound md2 *= 4 * mz2
//  - Bicomplex idempotent splitting 𝔹 ≅ ℂ ⊕ ℂ with exact global Koebe ¼ lower bound (1 - e^(-2G)) / (4|∇G|)
//  - 3 hyperplane slice orientations (z-slice, real w-slice, 45° 4D tilt)
//  - Triangulated banding-free SDF soft shadows, 5-tap distance-scaled geometric AO + origin-trap micro-occlusion
//  - 5 diagnostic passes: Studio, Porosity/AO, Step Heatmap, ε-Level Normals, Cutaway Iso-Contours
//  - Linear-space 1x / 2x2 SSAA + ACES filmic tone mapping + ZERO loop-unroll guard

export const VERT_300 = `#version 300 es
in vec2 aPos;
out vec2 vUv;
void main() {
  vUv = aPos;
  gl_Position = vec4(aPos, 0.0, 1.0);
}`;

export const VERT_100 = `
attribute vec2 aPos;
varying vec2 vUv;
void main() {
  vUv = aPos;
  gl_Position = vec4(aPos, 0.0, 1.0);
}`;

function buildFragmentBody(isES3) {
  const outDecl = isES3 ? 'in vec2 vUv;\nout vec4 fragColor;' : 'varying vec2 vUv;';
  const outName = isES3 ? 'fragColor' : 'gl_FragColor';
  return `${outDecl}
uniform vec2 uRes;
uniform vec3 uCamPos, uCamRight, uCamUp, uCamFwd;
uniform vec4 uC;
uniform float uSlice, uShadowK, uAoStrength;
uniform int uIter, uAlgebra, uSliceMode, uPass, uPalette, uAA, uFrame;
uniform vec3 uPaper, uInk, uBlue, uOchre;

#define BOUND_RADIUS 2.05
#define ZERO (min(uFrame, 0))

vec4 qSqr(vec4 q) {
  return vec4(q.x * q.x - dot(q.yzw, q.yzw), 2.0 * q.x * q.yzw);
}

vec4 slicePoint(vec3 p) {
  if (uSliceMode == 1) return vec4(uSlice, p.x, p.y, p.z);
  if (uSliceMode == 2) {
    float s = 0.70710678;
    return vec4(p.x * s - uSlice * s, p.y, p.z, p.x * s + uSlice * s);
  }
  return vec4(p, uSlice);
}

// Single complex quadratic factor with exact global Koebe ¼ lower bound (1 - exp(-2G)) / (4|∇G|).
float complexKoebeDE(vec2 z0, vec2 c, out vec3 trapOut) {
  vec2 z = z0;
  vec2 dz = vec2(1.0, 0.0);
  float r2 = dot(z, z);
  vec3 tr = vec3(abs(z), r2);
  bool escaped = false;
  float steps = 0.0;
  for (int i = ZERO; i < 24; i++) {
    if (i >= uIter + 4) break;
    dz = 2.0 * vec2(z.x * dz.x - z.y * dz.y, z.x * dz.y + z.y * dz.x);
    z = vec2(z.x * z.x - z.y * z.y, 2.0 * z.x * z.y) + c;
    r2 = dot(z, z);
    steps += 1.0;
    tr = min(tr, vec3(abs(z), r2));
    if (r2 > 256.0) { escaped = true; break; }
  }
  trapOut = tr;
  if (!escaped) return 0.0;
  float dd = max(dot(dz, dz), 1e-18);
  float logR = 0.5 * log(r2);
  float de = sqrt(r2 / dd) * logR;
  float G = logR * exp2(-steps);
  float ratio = G > 1e-5 ? (1.0 - exp(-2.0 * G)) / (4.0 * G) : 0.5 * (1.0 - G);
  return de * ratio;
}

float mapSDF(vec3 p, out vec4 outTrap) {
  vec4 q = slicePoint(p);
  if (uAlgebra == 1) {
    // Segre bicomplex numbers 𝔹 ≅ ℂ ⊕ ℂ via the √2-isometry (a+d + i(b-c), a-d + i(b+c)).
    vec2 z1 = vec2(q.x + q.w, q.y - q.z);
    vec2 z2 = vec2(q.x - q.w, q.y + q.z);
    vec2 c1 = vec2(uC.x + uC.w, uC.y - uC.z);
    vec2 c2 = vec2(uC.x - uC.w, uC.y + uC.z);
    vec3 t1, t2;
    float d1 = complexKoebeDE(z1, c1, t1);
    float d2 = complexKoebeDE(z2, c2, t2);
    outTrap = vec4(min(t1.x, t2.x), min(t1.y, t2.y), length(vec2(t1.x, t2.y)), min(t1.z, t2.z));
    return 0.70710678 * length(vec2(d1, d2));
  }
  // Hamilton quaternions ℍ with operator-norm bound md2 *= 4 * mz2.
  float mz2 = dot(q, q);
  float md2 = 1.0;
  vec4 trap = vec4(abs(q.xyz), mz2);
  for (int i = ZERO; i < 20; i++) {
    if (i >= uIter) break;
    md2 *= 4.0 * mz2;
    q = qSqr(q) + uC;
    mz2 = dot(q, q);
    trap = min(trap, vec4(abs(q.xyz), mz2));
    if (mz2 > 16.0) break;
  }
  outTrap = trap;
  if (mz2 <= 16.0) return 0.0;
  return 0.25 * sqrt(mz2 / max(md2, 1e-12)) * log(mz2);
}

float mapSDFOnly(vec3 p) {
  vec4 dummy;
  return mapSDF(p, dummy);
}

vec2 intersectSphere(vec3 ro, vec3 rd, float r) {
  float b = dot(ro, rd);
  float c = dot(ro, ro) - r * r;
  float h = b * b - c;
  if (h < 0.0) return vec2(-1.0);
  h = sqrt(h);
  return vec2(-b - h, -b + h);
}

// Primary sphere-tracing loop returning vec2(t, stepsNormalized).
vec2 raymarch(vec3 ro, vec3 rd) {
  vec2 bounds = intersectSphere(ro, rd, BOUND_RADIUS);
  if (bounds.y < 0.0) return vec2(-1.0, 0.0);
  float t = max(0.0, bounds.x);
  float tMax = bounds.y;
  float safety = uAlgebra == 1 ? 0.98 : 0.88;
  float cutPlane = 0.0;
  for (int i = ZERO; i < 120; i++) {
    vec3 p = ro + rd * t;
    float d = mapSDFOnly(p);
    if (uPass == 4) {
      // Cutaway mode: clip half-space p.y > 0.0 so we inspect the interior iso-contours.
      d = max(d, p.y - cutPlane);
    }
    if (d < 0.0005 * max(t, 0.25)) return vec2(t, float(i) / 120.0);
    t += d * safety;
    if (t > tMax) break;
  }
  return vec2(-1.0, 1.0);
}

// 6-tap distance-scaled central differences on the smooth ε-level set.
vec3 calcNormal(vec3 p, float t) {
  vec2 e = vec2(0.0006 * max(t, 0.35), 0.0);
  return normalize(vec3(
    mapSDFOnly(p + e.xyy) - mapSDFOnly(p - e.xyy),
    mapSDFOnly(p + e.yxy) - mapSDFOnly(p - e.yxy),
    mapSDFOnly(p + e.yyx) - mapSDFOnly(p - e.yyx)
  ));
}

// Triangulated banding-free SDF soft shadows.
float calcSoftShadow(vec3 ro, vec3 ld) {
  if (uShadowK <= 0.01) return 1.0;
  vec2 bounds = intersectSphere(ro, ld, BOUND_RADIUS);
  if (bounds.y < 0.0) return 1.0;
  float res = 1.0;
  float t = 0.006;
  float tMax = bounds.y;
  float ph = 1e10;
  for (int i = ZERO; i < 56; i++) {
    float h = mapSDFOnly(ro + ld * t);
    if (h < 0.0005) return 0.0;
    float y = h * h / (2.0 * ph);
    float d = sqrt(max(0.0, h * h - y * y));
    res = min(res, uShadowK * d / max(1e-5, t - y));
    ph = h;
    t += clamp(h, 0.002, 0.22);
    if (t > tMax) break;
  }
  return clamp(res, 0.0, 1.0);
}

// 5-tap normal-stepped geometric AO (local porosity probe scaled to view distance).
float calcAO(vec3 p, vec3 n, float t) {
  float occ = 0.0;
  float sca = 1.0;
  float stepScale = clamp(t * 0.35, 0.25, 1.0);
  for (int i = ZERO; i < 5; i++) {
    float h = (0.012 + 0.032 * float(i)) * stepScale;
    float d = mapSDFOnly(p + n * h);
    occ += (h - d) * sca;
    sca *= 0.7;
  }
  return clamp(1.0 - (3.4 * uAoStrength) * occ / stepScale, 0.0, 1.0);
}

vec3 orbitPalette(vec4 trap) {
  if (uPalette == 1) {
    // Book Printed Ink palette (theme-adaptive linear RGB)
    vec3 a = pow(uBlue, vec3(2.2));
    vec3 b = pow(uOchre, vec3(2.2));
    vec3 c = pow(mix(uPaper, uInk, 0.16), vec3(2.2));
    vec3 col = mix(a, b, clamp(trap.y * 1.5, 0.0, 1.0));
    return mix(col, c, clamp(trap.z * trap.z * 1.9, 0.0, 1.0));
  }
  if (uPalette == 2) {
    // Copper oxide: verdigris, oxidized bronze, ivory
    vec3 col = vec3(0.07, 0.22, 0.24);
    col = mix(col, vec3(0.68, 0.36, 0.14), clamp(trap.y * 1.6, 0.0, 1.0));
    return mix(col, vec3(0.86, 0.88, 0.78), clamp(trap.z * trap.z * 2.1, 0.0, 1.0));
  }
  if (uPalette == 3) {
    // Obsidian & amber gold
    vec3 col = vec3(0.08, 0.09, 0.12);
    col = mix(col, vec3(0.88, 0.62, 0.18), clamp(trap.y * 1.7, 0.0, 1.0));
    return mix(col, vec3(0.95, 0.91, 0.82), clamp(trap.z * trap.z * 2.2, 0.0, 1.0));
  }
  // Coral & slate (classic palette)
  vec3 col = vec3(0.16, 0.21, 0.29);
  col = mix(col, vec3(0.84, 0.39, 0.17), clamp(trap.y * 1.6, 0.0, 1.0));
  return mix(col, vec3(0.95, 0.89, 0.77), clamp(trap.z * trap.z * 2.0, 0.0, 1.0));
}

vec3 heatmapColor(float x) {
  vec3 a = vec3(0.06, 0.12, 0.26);
  vec3 b = vec3(0.18, 0.52, 0.74);
  vec3 c = vec3(0.92, 0.68, 0.16);
  vec3 d = vec3(0.86, 0.18, 0.12);
  if (x < 0.33) return mix(a, b, x / 0.33);
  if (x < 0.66) return mix(b, c, (x - 0.33) / 0.33);
  return mix(c, d, (x - 0.66) / 0.34);
}

vec3 backgroundColor(vec3 rd) {
  if (uPalette == 1) {
    vec3 pLin = pow(uPaper, vec3(2.2));
    vec3 iLin = pow(uInk, vec3(2.2));
    return mix(pLin, mix(pLin, iLin, 0.07), clamp(0.5 - 0.5 * rd.y, 0.0, 1.0));
  }
  return mix(vec3(0.035, 0.045, 0.075), vec3(0.10, 0.135, 0.195), clamp(0.5 * rd.y + 0.5, 0.0, 1.0));
}

vec3 renderRay(vec3 ro, vec3 rd) {
  vec3 bg = backgroundColor(rd);

  // In Cutaway mode, also intersect the horizontal slice plane y = 0 inside the bounding sphere
  // to draw glowing 2D iso-contours of the 4D SDF around the cross-section!
  float planeT = -1.0;
  vec3 planeCol = vec3(0.0);
  if (uPass == 4 && abs(rd.y) > 1e-4) {
    float tp = -ro.y / rd.y;
    if (tp > 0.0) {
      vec3 hp = ro + rd * tp;
      if (length(hp) < BOUND_RADIUS * 0.94) {
        float sd = mapSDFOnly(hp);
        if (sd > 0.001) {
          planeT = tp;
          float rings = 0.5 + 0.5 * cos(sd * 55.0);
          float lines = smoothstep(0.92, 0.99, rings);
          vec3 baseP = mix(vec3(0.12, 0.24, 0.44), vec3(0.04, 0.07, 0.12), clamp(sd * 1.6, 0.0, 1.0));
          planeCol = mix(baseP, vec3(0.92, 0.65, 0.28), lines * 0.65);
        }
      }
    }
  }

  vec2 hit = raymarch(ro, rd);
  if (hit.x < 0.0) {
    if (uPass == 2) return heatmapColor(hit.y * 0.35);
    if (planeT > 0.0) return mix(bg, planeCol, 0.78);
    return bg;
  }
  if (planeT > 0.0 && planeT < hit.x) {
    return mix(bg, planeCol, 0.82);
  }

  float t = hit.x;
  vec3 p = ro + rd * t;
  vec4 trap;
  float sdAtHit = mapSDF(p, trap);
  vec3 n = (uPass == 4 && abs(p.y) < 0.003 && sdAtHit < 0.003) ? vec3(0.0, 1.0, 0.0) : calcNormal(p, t);

  if (uPass == 2) return heatmapColor(clamp(hit.y * 1.4, 0.0, 1.0));
  if (uPass == 3) return 0.5 + 0.5 * n;

  float geoAO = calcAO(p, n, t);
  float trapAO = clamp(pow(max(trap.w, 1e-4), 0.35), 0.16, 1.0);
  float ao = mix(1.0, geoAO * trapAO, clamp(uAoStrength, 0.0, 1.0));
  if (uPass == 1) return vec3(ao);

  vec3 ld = normalize(vec3(0.62, 0.78, 0.42));
  vec3 albedo = orbitPalette(trap);
  if (uPass == 4 && abs(p.y) < 0.003 && sdAtHit < 0.003) {
    albedo = vec3(0.88, 0.52, 0.20);
  }
  float shadow = calcSoftShadow(p + n * 0.0025, ld);
  float diff = max(dot(n, ld), 0.0) * shadow;
  vec3 hVec = normalize(ld - rd);
  float spec = pow(max(dot(n, hVec), 0.0), 32.0) * shadow * 0.62;
  float sky = (0.5 + 0.5 * n.y) * ao;
  float bounce = clamp(-n.y, 0.0, 1.0) * ao;
  float rim = pow(clamp(1.0 + dot(n, rd), 0.0, 1.0), 4.0) * ao;

  vec3 col = albedo * (
    diff   * vec3(1.25, 1.12, 0.98) +
    sky    * vec3(0.32, 0.42, 0.56) +
    bounce * vec3(0.15, 0.11, 0.09)
  );
  col += vec3(1.0, 0.95, 0.88) * spec;
  col += vec3(0.36, 0.48, 0.66) * rim * 0.34;
  return col;
}

void main() {
  vec2 fragCoord = (vUv * 0.5 + 0.5) * uRes;
  vec3 total = vec3(0.0);
  int aa = uAA;
  for (int m = ZERO; m < 2; m++) {
    if (m >= aa) break;
    for (int n = ZERO; n < 2; n++) {
      if (n >= aa) break;
      vec2 offset = (vec2(float(m), float(n)) + 0.5) / float(aa) - 0.5;
      vec2 uv = (2.0 * (fragCoord + offset) - uRes) / uRes.y;
      vec3 rd = normalize(uCamRight * uv.x + uCamUp * uv.y + uCamFwd * 2.15);
      total += renderRay(uCamPos, rd);
    }
  }
  vec3 col = total / float(aa * aa);

  if (uPass == 0 || uPass == 4) {
    // ACES filmic tone mapping + sRGB gamma correction
    if (uPalette != 1) {
      col = (col * (2.51 * col + 0.03)) / (col * (2.43 * col + 0.59) + 0.14);
    }
    col = pow(clamp(col, 0.0, 1.0), vec3(1.0 / 2.2));
  } else {
    col = pow(clamp(col, 0.0, 1.0), vec3(1.0 / 2.2));
  }

  if (uPalette != 1) {
    vec2 q = fragCoord / uRes;
    col *= 0.72 + 0.28 * pow(16.0 * q.x * q.y * (1.0 - q.x) * (1.0 - q.y), 0.18);
  }
  ${outName} = vec4(col, 1.0);
}`;
}

export const FRAG_300 = `#version 300 es
precision highp float;
${buildFragmentBody(true)}`;

export const FRAG_100 = `#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
${buildFragmentBody(false)}`;
