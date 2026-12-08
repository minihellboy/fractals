// GLSL for the plate. WebGL 1, no extensions.

// ---------- Points: the chaos game as a cloud, with depth shown as fading ink ----------
export const pointsVertex = `
attribute vec3 aPos;
attribute float aCode;            // last map + 32 · previous map
uniform mat4 uMVP;
uniform vec3 uCentre, uDir, uLight; // uDir points from the centre to the eye
uniform float uRadius, uSize, uColour, uBox;
uniform vec4 uCut;                // plane normal and offset; the side beyond it is cut away
uniform float uCutOn;
uniform vec2 uPick;               // address digits to pick out (−1: none)
uniform vec3 uPalette[8];
uniform vec3 uInk, uPaper, uMark, uDeep;
varying vec3 vColour;
varying float vKeep;
void main() {
  float last = mod(aCode, 32.0), previous = floor(aCode / 32.0);
  gl_Position = uMVP * vec4(aPos, 1.0);
  float fog = clamp(0.5 - 0.5 * dot(aPos - uCentre, uDir) / uRadius, 0.0, 1.0);   // 0 near, 1 far
  vec3 base = uColour > 0.5 ? uPalette[int(mod(last, 8.0))] : uInk;
  float size = uSize;
  if (uPick.x >= 0.0) {
    bool picked = abs(last - uPick.x) < 0.5 && (uPick.y < 0.0 || abs(previous - uPick.y) < 0.5);
    base = picked ? uMark : mix(base, uPaper, 0.72);
    if (picked) size *= 1.25;
  }
  // Nearest points are printed darkest, the far side fades into the paper, and the side turned
  // toward the light is a little paler: enough to read a cloud as a body.
  vec3 away = aPos - uCentre;
  vec3 facing = away / max(length(away), 1e-4);
  if (uBox > 0.5) {   // sets built on the cube are lit face by face
    vec3 a = abs(away);
    facing = a.x > a.y && a.x > a.z ? vec3(sign(away.x), 0.0, 0.0) : a.y > a.z ? vec3(0.0, sign(away.y), 0.0) : vec3(0.0, 0.0, sign(away.z));
  }
  float lit = 0.5 + 0.5 * dot(facing, uLight);
  vec3 dark = uColour > 0.5 || uPick.x >= 0.0 ? base * 0.62 : uDeep;
  float strength = uBox > 0.5 ? 1.1 : 0.35;
  vec3 shade = mix(dark, base, clamp(0.25 + 1.5 * fog + strength * (lit - 0.5), 0.0, 1.0));
  vColour = mix(shade, uPaper, clamp(smoothstep(0.3, 1.0, fog) * 0.8 + (uBox > 0.5 ? 0.45 * (lit - 0.4) : 0.1 * lit), 0.0, 0.9));
  gl_PointSize = size * (1.2 - 0.45 * fog);
  vKeep = uCutOn > 0.5 ? uCut.w - dot(aPos - uCentre, uCut.xyz) : 1.0;
}`;
export const pointsFragment = `
precision mediump float;
varying vec3 vColour;
varying float vKeep;
void main() {
  if (vKeep < 0.0) discard;
  gl_FragColor = vec4(vColour, 1.0);
}`;

// ---------- Lines: the frame of the unit cube ----------
export const linesVertex = `
attribute vec3 aPos;
uniform mat4 uMVP;
void main() { gl_Position = uMVP * vec4(aPos, 1.0); }`;
export const linesFragment = `
precision mediump float;
uniform vec3 uColour;
void main() { gl_FragColor = vec4(uColour, 1.0); }`;

// ---------- Solid: sphere tracing against a distance estimate ----------
// Hart (1996): if |f(x)| never exceeds the distance from x to the surface f = 0, a ray may advance by f
// and cannot pass through the surface. The march stops when f is below the size of a pixel.
export const solidVertex = `
attribute vec2 aCorner;
varying vec2 vScreen;
void main() { vScreen = aCorner; gl_Position = vec4(aCorner, 0.0, 1.0); }`;
export const solidFragment = `
#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
varying vec2 vScreen;
uniform vec3 uCentre, uDir, uRight, uUp;   // camera frame; the eye is at uCentre + uDir · uDist
uniform float uDist, uHalf, uOrtho, uRadius, uPixel;
uniform int uShape, uLevels;               // 0 sponge, 1 tetrahedron, 2 Mandelbulb, 3 Quaternion Julia
uniform float uPower, uCutOn, uCutAt, uSlice;
uniform vec4 uQuatC;
uniform vec3 uPaper, uInk, uDeep;
const int STEPS = 110;
const vec3 DIAGONAL = vec3(0.57735027);

float sponge(vec3 p) {                     // p in the unit cube
  p = 2.0 * p - 1.0;
  float s = 1.0;
  for (int i = 0; i < 8; i++) {
    if (i >= uLevels) break;
    p = abs(p);                            // fold onto the positive octant
    if (p.x < p.y) p.xy = p.yx;            // sort: x >= y >= z
    if (p.x < p.z) p.xz = p.zx;
    if (p.y < p.z) p.yz = p.zy;
    p = 3.0 * p - 2.0;                     // undo the corner map
    if (p.z < -1.0) p.z += 2.0;            // or the edge map
    s *= 3.0;
  }
  vec3 d = abs(p) - 1.0;
  return (length(max(d, 0.0)) + min(max(d.x, max(d.y, d.z)), 0.0)) / (2.0 * s);
}
float tetrahedron(vec3 p) {
  p = 1.0 - 2.0 * p;
  float s = 1.0;
  for (int i = 0; i < 12; i++) {
    if (i >= uLevels) break;
    if (p.x + p.y < 0.0) p.xy = -p.yx;     // three reflections carry the four pieces onto one
    if (p.x + p.z < 0.0) p.xz = -p.zx;
    if (p.y + p.z < 0.0) p.yz = -p.zy;
    p = 2.0 * p - 1.0;
    s *= 2.0;
  }
  float d = max(max(-p.x - p.y - p.z, -p.x + p.y + p.z), max(p.x - p.y + p.z, p.x + p.y - p.z));
  return (d - 1.0) / 1.7320508 / (2.0 * s);
}
float bulb(vec3 p) {
  vec3 c = (p - 0.5) * 2.4, z = c;
  float dr = 1.0, r = length(z);
  for (int i = 0; i < 16; i++) {
    if (i >= uLevels || r > 2.0) break;
    float theta = acos(clamp(z.z / r, -1.0, 1.0)) * uPower, phi = atan(z.y, z.x) * uPower;
    dr = uPower * pow(r, uPower - 1.0) * dr + 1.0;
    z = pow(r, uPower) * vec3(sin(theta) * cos(phi), sin(theta) * sin(phi), cos(theta)) + c;
    r = length(z);
  }
  return 0.5 * log(max(r, 1.0001)) * r / dr / 2.4;
}
vec4 qSqr(vec4 q) {
  return vec4(q.x * q.x - dot(q.yzw, q.yzw), 2.0 * q.x * q.yzw);
}
float quatJulia(vec3 p) {
  vec4 q = vec4((p - 0.5) * 3.0, uSlice);
  float mz2 = dot(q, q), md2 = 1.0;
  for (int i = 0; i < 16; i++) {
    if (i >= uLevels) break;
    md2 *= 4.0 * mz2;
    q = qSqr(q) + uQuatC;
    mz2 = dot(q, q);
    if (mz2 > 16.0) break;
  }
  if (mz2 <= 16.0) return 0.0;
  return 0.25 * sqrt(mz2 / max(md2, 1e-12)) * log(mz2) / 3.0;
}
float shape(vec3 p) {
  if (uShape == 0) return sponge(p);
  if (uShape == 1) return tetrahedron(p);
  if (uShape == 2) return bulb(p);
  return quatJulia(p);
}
float cut(vec3 p) { return dot(p - uCentre, DIAGONAL) - uCutAt; }
// The larger of two distance bounds is a bound for the distance to the intersection (Hart 1996, Theorem 3).
float scene(vec3 p) {
  float d = shape(p);
  return uCutOn > 0.5 ? max(d, cut(p)) : d;
}
void main() {
  vec3 eye = uCentre + uDir * uDist, origin, ray;
  if (uOrtho > 0.5) { origin = eye + (uRight * vScreen.x + uUp * vScreen.y) * uHalf; ray = -uDir; }
  else { origin = eye; ray = normalize(-uDir * uDist + (uRight * vScreen.x + uUp * vScreen.y) * uHalf); }
  // Only the part of the ray inside the bounding ball is marched.
  vec3 oc = origin - uCentre;
  float b = dot(oc, ray), disc = b * b - dot(oc, oc) + uRadius * uRadius;
  vec3 colour = uPaper;
  if (disc > 0.0) {
    float root = sqrt(disc), t = max(-b - root, 0.0), far = -b + root, safety = uShape == 2 ? 0.6 : uShape == 3 ? 0.78 : 1.0;
    float d = 0.0, steps = 0.0;
    bool hit = false;
    for (int i = 0; i < STEPS; i++) {
      d = scene(origin + ray * t);
      float pixel = uPixel * (uOrtho > 0.5 ? 1.0 : t / uDist);
      if (d < pixel) { hit = true; break; }
      t += d * safety;
      steps += 1.0;
      if (t > far) break;
    }
    if (hit) {
      vec3 p = origin + ray * t;
      float h = uPixel * (uOrtho > 0.5 ? 1.0 : t / uDist);
      vec2 k = vec2(1.0, -1.0);
      vec3 normal = normalize(k.xyy * scene(p + k.xyy * h) + k.yyx * scene(p + k.yyx * h) + k.yxy * scene(p + k.yxy * h) + k.xxx * scene(p + k.xxx * h));
      vec3 light = normalize(uUp * 0.75 - uRight * 0.5 + uDir * 0.65);
      float diffuse = clamp(dot(normal, light), 0.0, 1.0);
      float cavity = 1.0 - steps / float(STEPS);           // rays that needed many steps ended in a crevice
      float tone = (0.22 + 0.78 * diffuse) * mix(0.35, 1.0, cavity * cavity);
      float depth = clamp(0.5 - 0.5 * dot(p - uCentre, uDir) / uRadius, 0.0, 1.0);
      colour = mix(uDeep, mix(uInk, uPaper, 0.82), tone);
      // The cut face is flat ink, so the section reads as a printed figure.
      if (uCutOn > 0.5 && cut(p) > shape(p) - h) colour = mix(uInk, uPaper, 0.08 + 0.12 * depth);
      colour = mix(colour, uPaper, depth * 0.28);
    }
  }
  gl_FragColor = vec4(colour, 1.0);
}`;
