// Makes a table for the Lean checker `Fractals.Cert.check` (lean/Fractals/Certificate.lean).
//
//   node compute/lean_cert.mjs p q kt kz [margin] > lean/Fractals/CertData.lean
//
// The ratio of the Takagi function is a = p / q. The tilts [-T, T], T = 1 / (2a - 1), are cut
// into kt cells and the heights [-Z, Z], Z = 1 / (2 (1 - a)) + T / 2, into kz cells. The image of
// a cell under each of the two halves lies in a rectangle of cells. The corners of the rectangle
// are floors of exact fractions, as in the Lean checker.
//
// The table U has whole numbers >= 1 and obeys, on every cell,
//     rhoDen * (largest U over the rectangle of the left half + the same for the right half)
//       <= rhoNum * U(cell).
// How it is found: the script first measures the rate of growth r of the step on this grid. It
// takes rho a little above r (by `margin`, 0.004 if not given), solves U = 1 + step(U) / rho by
// repeating that rule, and rounds 2U up to whole numbers. Then it tests the inequality with
// whole numbers only. Lean repeats this test; nothing in this script is trusted.
const [p, q, kt, kz] = process.argv.slice(2, 6).map(Number), margin = Number(process.argv[6] || .004);
if (!(q > 0 && 2 * p > q && p < q && kt > 0 && kz > 0)) throw new RangeError('usage: lean_cert.mjs p q kt kz [margin], with 1/2 < p/q < 1');

// Exact fractions.
const gcd = (x, y) => { x = x < 0n ? -x : x; y = y < 0n ? -y : y; while (y) [x, y] = [y, x % y]; return x; };
class Q {
  constructor(n, d = 1n) { n = BigInt(n); d = BigInt(d); if (d < 0n) { n = -n; d = -d; } const g = gcd(n, d) || 1n; this.n = n / g; this.d = d / g; }
  add(o) { return new Q(this.n * o.d + o.n * this.d, this.d * o.d); }
  sub(o) { return new Q(this.n * o.d - o.n * this.d, this.d * o.d); }
  mul(o) { return new Q(this.n * o.n, this.d * o.d); }
  div(o) { return new Q(this.n * o.d, this.d * o.n); }
  floor() { const f = this.n / this.d; return Number(this.n % this.d !== 0n && this.n < 0n ? f - 1n : f); }
}
const F = (n, d = 1) => new Q(n, d);
const a = F(p, q), T = F(1).div(F(2).mul(a).sub(F(1))), Z = F(1).div(F(2).mul(F(1).sub(a))).add(T.div(F(2)));
const ht = F(2).mul(T).div(F(kt)), hz = F(2).mul(Z).div(F(kz));
const tEdge = i => T.mul(F(-1)).add(ht.mul(F(i))), zEdge = j => Z.mul(F(-1)).add(hz.mul(F(j)));
const tIndex = t => t.add(T).div(ht).floor(), zIndex = z => z.add(Z).div(hz).floor();

// Rectangles. For branch s = +1 (left half) and s = -1 (right half):
//   tilt:   t' = (t + s) / (2a);   height: z' = (z - (1 - s t) / 4) / a.
// i0[s][i], i1[s][i] are the tilt cells; j0[s][i][j], j1[s][i][j] the height cells (clamped).
const branches = [1, -1], rect = branches.map(s => {
  const i0 = new Int32Array(kt), i1 = new Int32Array(kt), j0 = [], j1 = [];
  for (let i = 0; i < kt; i++) {
    const tl = tEdge(i), th = tEdge(i + 1), two_a = F(2).mul(a);
    i0[i] = Math.max(0, tIndex(tl.add(F(s)).div(two_a))); i1[i] = Math.min(kt - 1, tIndex(th.add(F(s)).div(two_a)));
    // z' grows with t in the left half and falls with t in the right half.
    const cLow = F(1).sub(F(s).mul(s > 0 ? tl : th)).div(F(4)), cHigh = F(1).sub(F(s).mul(s > 0 ? th : tl)).div(F(4));
    const lo = new Int32Array(kz), hi = new Int32Array(kz);
    for (let j = 0; j < kz; j++) {
      lo[j] = Math.max(0, zIndex(zEdge(j).sub(cLow).div(a))); hi[j] = Math.min(kz - 1, zIndex(zEdge(j + 1).sub(cHigh).div(a)));
    }
    j0.push(lo); j1.push(hi);
  }
  return {i0, i1, j0, j1};
});
const step = (U, out) => {
  for (let i = 0; i < kt; i++) for (let j = 0; j < kz; j++) {
    let sum = 0;
    for (const r of rect) {
      let best = 0; const a0 = r.j0[i][j], a1 = r.j1[i][j];
      for (let x = r.i0[i]; x <= r.i1[i]; x++) for (let y = a0; y <= a1; y++) { const v = U[x * kz + y]; if (v > best) best = v; }
      sum += best;
    }
    out[i * kz + j] = sum;
  }
};

// 1. The rate of growth of the step on this grid.
let U = new Float64Array(kt * kz).fill(1), V = new Float64Array(kt * kz), rate = 2; const seen = [];
for (let n = 0; n < 2000; n++) {
  step(U, V); let top = 0, worst = 0;
  for (let k = 0; k < U.length; k++) { if (V[k] > top) top = V[k]; if (U[k] > 0 && V[k] / U[k] > worst) worst = V[k] / U[k]; }
  for (let k = 0; k < U.length; k++) U[k] = V[k] / top;
  rate = worst; seen.push(worst);
  // settled: the largest ratio fell by less than 1 part in 10^7 in 25 steps
  if (n > 60 && worst < 2 - 1e-9 && seen[n - 25] - worst < 1e-7 * worst) break;
}
// 2. A table with entries >= 1 for a rate a little above it.
const rhoDen = 10000, rhoNum = Math.ceil(rate * (1 + margin) * rhoDen), rho = rhoNum / rhoDen;
U.fill(1);
for (let n = 0; n < 200000; n++) {
  step(U, V); let change = 0;
  for (let k = 0; k < U.length; k++) { const v = 1 + V[k] / rho; if (v - U[k] > change * U[k]) change = (v - U[k]) / U[k]; U[k] = v; }
  if (change < 1e-12) break;
}
// 3. Whole numbers, and the test with whole numbers only.
const W = new Float64Array(kt * kz); let uMax = 0;
for (let k = 0; k < U.length; k++) { W[k] = Math.ceil(2 * U[k]); if (W[k] > uMax) uMax = W[k]; }
step(W, V);
for (let k = 0; k < W.length; k++) if (rhoDen * V[k] > rhoNum * W[k]) throw new Error(`the table fails at cell ${k}: raise the margin`);
if (rhoNum * uMax > 2 ** 52) throw new Error('numbers too large for an exact test here');

const dim = 1 + Math.log2(rho);
console.error(`a = ${p}/${q}, grid ${kt} x ${kz}: rate of the step ${rate.toFixed(6)}, certified rate ${rhoNum}/${rhoDen}, largest entry ${uMax}, dimension <= ${dim.toFixed(4)}`);
console.log(`/-
A table for the checker of \`Fractals/Certificate.lean\`, made by \`compute/lean_cert.mjs ${p} ${q} ${kt} ${kz}\`.
Ratio a = ${p}/${q}, ${kt} cells of tilt, ${kz} cells of height, rate ${rhoNum}/${rhoDen}.
-/
import Fractals.Certificate

namespace Fractals

/-- The entries of the table, row by row. -/
def takagiCertEntries : String :=
  "${Array.from(W).join(' ')}"

/-- The table. -/
def takagiCert : Cert where
  p := ${p}
  q := ${q}
  kt := ${kt}
  kz := ${kz}
  rhoNum := ${rhoNum}
  rhoDen := ${rhoDen}
  u := parseNats takagiCertEntries

end Fractals`);
