/*
 * slicelow — a LOWER bound for the growth of the fattest slice of a Takagi graph,
 * from a count on a grid of cells. It is the mirror image of slicecert.c.
 *
 * The graph is that of f(x) = sum over j of a^j * tent(b^j x), tent = distance to the nearest
 * whole number, b even, 1/b < a < 1. A zoomed column is g_t(u) = f(u) + t (u - 1/2), with the
 * tilt |t| <= 1 / (ab - 1). N_n(t, z) is the number of columns of level n on which g_t takes the
 * height z. The count obeys
 *     N_n(t, z) = sum over the b parts e of N_(n-1)(child_e(t, z)),     N_0 = 1 where z is a
 * height of g_t, and 0 elsewhere. The fattest slice is S_n = sup N_n, and the Assouad dimension
 * of the graph is 1 + lim log S_n / (n log b) (chapter "Open problems" of the book).
 *
 * The idea. Let L >= 0 be a bounded function of the state (t, z) that is 0 wherever z is not a
 * height of g_t. Suppose that for every state s
 *     sum over e of L(child_e(s)) >= rho * L(s).
 * Then by induction  N_n(s) >= sum over the columns w of level n of L(s_w) / max L
 *                           >= rho^n L(s) / max L,
 * so S_n >= rho^n * (a constant) for EVERY n, the fattest slice grows at least at the rate rho,
 * and the dimension is at least 1 + log_b rho.
 *
 * The grid. States and heights are cut into cells and L is constant on each cell. One step sets
 *     (A L)(cell) = sum over e of the SMALLEST L over every cell that the image of the cell can
 *                   meet (0 if the image can leave the cells that hold heights of the child).
 * So (A L)(cell) <= sum over e of L(child_e(s)) for every state s of the cell. The program
 *   1. starts with L = 1 on the cells that lie inside the range of heights of g_t for every tilt t
 *      of the cell (found from the values of g_t at points i / b^m, which are known exactly),
 *   2. repeats L <- A L / max (the power method) until the largest entry grows at a steady rate,
 *   3. lowers L where A L < target * L (L <- min(L, A L / target)) until A L >= target * L on
 *      every cell, or the allowed number of passes is used up,
 *   4. prints rho = the smallest value of (A L)(cell) / L(cell) over the cells with L > 0.
 * The printed rho is a proved lower bound whenever it is positive: step 4 is the hypothesis above,
 * tested on every cell. Steps 2 and 3 only serve to find a good L.
 *
 * Safety. Every image is made larger by a margin (EPS) far above the rounding error. Every stored
 * value of A L is rounded down. The final ratio is rounded down.
 *
 * With a_lo < a_hi every image is taken over the whole interval of a, and the result holds for
 * every a in [a_lo, a_hi].
 *
 *   gcc -O3 -march=native -fopenmp -o slicelow slicelow.c -lm       (add -DUSE_FLOAT for 32 bits)
 *   ./slicelow b a_lo a_hi Kt Kz [steps [passes [slack]]]
 * Kt cells of tilt, Kz cells of height; at most `steps` steps of the power method (default 2000)
 * and `passes` lowering passes (default 400); target = (steady rate) * (1 - slack), slack 1e-3.
 */
#define _GNU_SOURCE
#include <math.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef USE_FLOAT
typedef float cell_t;
#define ROUND_DOWN(x) nextafterf((float)(x), -INFINITY)
#else
typedef double cell_t;
#define ROUND_DOWN(x) nextafter((double)(x), -INFINITY)
#endif

#define MAXS 6        /* most cells of tilt that one image can meet */
#define EPS 1e-9      /* margin on tilts and heights */
#define EPSJ 1e-6     /* margin on cell numbers */

typedef struct { int64_t row; double Alo, Ahi, b1, b2, c1, c2; } succ_t;

static int b;
static double alo, ahi, ia1, ia2;
static int64_t NR;              /* number of cells of tilt ("rows") */
static int32_t *jlo, *jhi;      /* per row: first and last height cell that can hold a slice */
static int32_t *ilo, *ihi;      /* per row: first and last height cell that surely holds one */
static double *rlo, *rhi;       /* per row: outer bounds for the heights of the zoomed columns */
static int64_t *off, NC;        /* per row: offset in the table; total number of cells */
static succ_t *succ;            /* NR * b * MAXS */
static uint8_t *nsucc;          /* NR * b */
static double zmin, zmax, hz, Tmax, ht;
static int Kz;

static void die(const char *m) { fprintf(stderr, "error: %s\n", m); exit(1); }
static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) die("out of memory"); return p; }
static double dmin(double x, double y) { return x < y ? x : y; }
static double dmax(double x, double y) { return x > y ? x : y; }

static void set_succ(int64_t row, int e, int64_t to, double Alo, double Ahi) {
  uint8_t *n = &nsucc[row * b + e];
  if (*n >= MAXS) die("too many successor cells; make the cells of tilt larger or the interval of a smaller");
  succ_t *s = &succ[(row * b + e) * MAXS + *n];
  s->row = to; s->Alo = Alo; s->Ahi = Ahi; (*n)++;
}

/* Outer bounds for the heights of every row, exactly as in slicecert.c: a height z of a zoomed
   column lies in one of its b parts, z = a z' - A, with z' a height of the child. */
static void find_ranges(double Z0) {
  double *lo = xmalloc(NR * sizeof(double)), *hi = xmalloc(NR * sizeof(double)), *lo2 = xmalloc(NR * sizeof(double)), *hi2 = xmalloc(NR * sizeof(double));
  for (int64_t r = 0; r < NR; r++) { lo[r] = -Z0; hi[r] = Z0; }
  int passes = 0;
  for (;;) {
    double change = 0;
    #pragma omp parallel for reduction(max : change)
    for (int64_t r = 0; r < NR; r++) {
      double h = -INFINITY, l = INFINITY;
      for (int e = 0; e < b; e++) {
        const succ_t *s = &succ[(r * b + e) * MAXS];
        for (int q = 0; q < nsucc[r * b + e]; q++, s++) {
          double x = hi[s->row], y = lo[s->row];
          h = dmax(h, dmax(alo * x, ahi * x) - s->Alo); l = dmin(l, dmin(alo * y, ahi * y) - s->Ahi);
        }
      }
      h += 1e-13; l -= 1e-13;
      if (h > hi[r]) h = hi[r];
      if (l < lo[r]) l = lo[r];
      change = dmax(change, dmax(hi[r] - h, l - lo[r])); hi2[r] = h; lo2[r] = l;
    }
    double *t = lo; lo = lo2; lo2 = t; t = hi; hi = hi2; hi2 = t; passes++;
    if (change < 1e-10 || passes > 20000) break;
  }
  zmin = INFINITY; zmax = -INFINITY;
  for (int64_t r = 0; r < NR; r++) { if (lo[r] < zmin) zmin = lo[r]; if (hi[r] > zmax) zmax = hi[r]; }
  zmin -= 1e-6; zmax += 1e-6; hz = (zmax - zmin) / Kz; NC = 0;
  for (int64_t r = 0; r < NR; r++) {
    int64_t j0 = (int64_t)floor((lo[r] - zmin) / hz - EPSJ), j1 = (int64_t)floor((hi[r] - zmin) / hz + EPSJ);
    if (j0 < 0) j0 = 0;
    if (j1 > Kz - 1) j1 = Kz - 1;
    jlo[r] = (int32_t)j0; jhi[r] = (int32_t)j1; off[r] = NC; NC += j1 - j0 + 1;
  }
  #pragma omp parallel for
  for (int64_t k = 0; k < NR * b * MAXS; k++) {
    succ_t *s = &succ[k];
    s->b1 = ((zmin + s->Alo) / alo - zmin) / hz - EPSJ; s->b2 = ((zmin + s->Alo) / ahi - zmin) / hz - EPSJ;
    s->c1 = ((zmin + s->Ahi) / alo - zmin) / hz + EPSJ; s->c2 = ((zmin + s->Ahi) / ahi - zmin) / hz + EPSJ;
  }
  rlo = lo; rhi = hi; free(lo2); free(hi2);
  printf("outer ranges of the heights found in %d passes\n", passes);
}

static void build(int Kt) {
  if (b % 2) die("the Takagi model needs an even b");
  Tmax = 1 / (alo * b - 1); ht = 2 * Tmax / Kt;
  NR = Kt;
  jlo = xmalloc(NR * sizeof(int32_t)); jhi = xmalloc(NR * sizeof(int32_t)); off = xmalloc(NR * sizeof(int64_t));
  ilo = xmalloc(NR * sizeof(int32_t)); ihi = xmalloc(NR * sizeof(int32_t));
  succ = xmalloc((size_t)NR * b * MAXS * sizeof(succ_t)); nsucc = calloc((size_t)NR * b, 1);
  if (!nsucc) die("out of memory");
  double glo = 1 / (ahi * b), ghi = 1 / (alo * b);
  for (int64_t i = 0; i < Kt; i++) for (int e = 0; e < b; e++) {
    double sigma = e < b / 2 ? 1 : -1, tent = 2 * e <= b ? (double)e / b : 1 - (double)e / b;
    double de = -tent - sigma / (2.0 * b), ke = .5 - (double)e / b - 1 / (2.0 * b);
    double t0 = -Tmax + i * ht, t1 = t0 + ht;
    double c[4] = {glo * (t0 + sigma), glo * (t1 + sigma), ghi * (t0 + sigma), ghi * (t1 + sigma)};
    double pmin = dmin(dmin(c[0], c[1]), dmin(c[2], c[3])), pmax = dmax(dmax(c[0], c[1]), dmax(c[2], c[3]));
    int64_t i0 = (int64_t)floor((pmin + Tmax) / ht - EPSJ), i1 = (int64_t)floor((pmax + Tmax) / ht + EPSJ);
    if (i0 < 0) i0 = 0;
    if (i1 > Kt - 1) i1 = Kt - 1;
    for (int64_t p = i0; p <= i1; p++) {
      double s0 = -Tmax + p * ht, s1 = s0 + ht;
      double ta = dmax(t0, dmin(s0 / glo, s0 / ghi) - sigma - EPS), tb = dmin(t1, dmax(s1 / glo, s1 / ghi) - sigma + EPS);
      if (ta > tb) continue;
      set_succ(i, e, p, de + dmin(ke * ta, ke * tb) - EPS, de + dmax(ke * ta, ke * tb) + EPS);
    }
  }
  printf("model takagi, b = %d, a in [%.10g, %.10g]; %d cells of tilt in [-%.6f, %.6f]\n", b, alo, ahi, Kt, Tmax, Tmax);
  find_ranges(1 / (2 * (1 - ahi)) + Tmax / 2 + 1e-9);
}

/* Inner ranges. At u = i / b^m the function f has the exact value sum_{j < m} a^j tent(b^j u),
   which grows with a. g_t is continuous, so it takes every height between two of its values.
   For a row of tilts [t0, t1] and every a in [a_lo, a_hi]:
     every g_t has a value <= ub = min over i of (f_hi(u_i) + max(t0 x_i, t1 x_i)),  x_i = u_i - 1/2,
     every g_t has a value >= lb = max over i of (f_lo(u_i) + min(t0 x_i, t1 x_i)),
   so every z in [ub, lb] is a height of every g_t of the row. */
static void find_inner(int m) {
  int64_t n = 1; for (int k = 0; k < m; k++) n *= b;
  double *flo = xmalloc((n + 1) * sizeof(double)), *fhi = xmalloc((n + 1) * sizeof(double));
  for (int64_t i = 0; i <= n; i++) {
    double sl = 0, sh = 0, pl = 1, ph = 1; int64_t q = i, den = n;   /* b^j u = q / den */
    for (int j = 0; j < m; j++) {
      int64_t rem = q % den; double x = (double)rem / den, tent = x <= .5 ? x : 1 - x;
      sl += pl * tent; sh += ph * tent; pl *= alo; ph *= ahi; q = rem * b;
    }
    flo[i] = sl - 1e-12; fhi[i] = sh + 1e-12;
  }
  int64_t empty = 0, cells = 0;
  #pragma omp parallel for reduction(+ : empty, cells)
  for (int64_t r = 0; r < NR; r++) {
    double t0 = -Tmax + r * ht, t1 = t0 + ht, ub = INFINITY, lb = -INFINITY;
    for (int64_t i = 0; i <= n; i++) {
      double x = (double)i / n - .5;
      ub = dmin(ub, fhi[i] + dmax(t0 * x, t1 * x)); lb = dmax(lb, flo[i] + dmin(t0 * x, t1 * x));
    }
    if (ub < rlo[r] - 1e-7 || lb > rhi[r] + 1e-7) die("the inner range leaves the outer range: the two sets of formulas disagree");
    int64_t j0 = (int64_t)ceil((ub - zmin) / hz + EPSJ), j1 = (int64_t)floor((lb - zmin) / hz - EPSJ) - 1;
    if (j0 < jlo[r]) j0 = jlo[r];
    if (j1 > jhi[r]) j1 = jhi[r];
    ilo[r] = (int32_t)j0; ihi[r] = (int32_t)j1;
    if (j1 < j0) empty++; else cells += j1 - j0 + 1;
  }
  printf("inner ranges from %lld points: %lld cells surely hold a slice (%.1f %% of all); %lld rows have none\n",
         (long long)n + 1, (long long)cells, 100.0 * cells / NC, (long long)empty);
  free(flo); free(fhi);
}

/* The smallest entry over every cell that the image of cell (r, j) under part e can meet. */
static inline double branch_min(const cell_t *U, int64_t r, int e, int32_t j) {
  const succ_t *s = &succ[(r * b + e) * MAXS]; int cnt = nsucc[r * b + e]; double best = INFINITY;
  if (!cnt) return 0;
  for (int q = 0; q < cnt; q++, s++) {
    int64_t to = s->row;
    double lo = dmin(j * ia1 + s->b1, j * ia2 + s->b2), hi = dmax((j + 1) * ia1 + s->c1, (j + 1) * ia2 + s->c2);
    int64_t j0 = (int64_t)floor(lo), j1 = (int64_t)floor(hi);
    if (j0 < jlo[to] || j1 > jhi[to]) return 0;
    const cell_t *p = U + off[to] - jlo[to];
    for (int64_t k = j0; k <= j1; k++) if (p[k] < best) { best = p[k]; if (best == 0) return 0; }
  }
  return best;
}

/* V <- A U, rounded down. Returns the largest entry of V; *minr is the smallest V / U over the
   cells with U > 0, *supp the number of those cells. */
static double apply(const cell_t *U, cell_t *V, double *minr, int64_t *supp) {
  double top = 0, lowq = INFINITY; int64_t cnt = 0;
  #pragma omp parallel for schedule(dynamic, 16) reduction(max : top) reduction(min : lowq) reduction(+ : cnt)
  for (int64_t r = 0; r < NR; r++) {
    cell_t *out = V + off[r] - jlo[r]; const cell_t *in = U + off[r] - jlo[r];
    for (int32_t j = jlo[r]; j <= jhi[r]; j++) {
      double sum = 0;
      for (int e = 0; e < b; e++) sum += branch_min(U, r, e, j);
      sum *= 1 - 1e-15;
      cell_t v = (cell_t)sum; if ((double)v > sum) v = ROUND_DOWN(v);
      if (v < 0) v = 0;
      out[j] = v;
      if (v > top) top = v;
      if (in[j] > 0) { double q = (double)v / in[j]; if (q < lowq) lowq = q; cnt++; }
    }
  }
  *minr = lowq; *supp = cnt; return top;
}

int main(int argc, char **argv) {
  if (argc < 6) die("usage: slicelow b a_lo a_hi Kt Kz [steps [passes [slack]]]");
  double t_start = omp_get_wtime();
  b = atoi(argv[1]); alo = atof(argv[2]); ahi = atof(argv[3]); int Kt = atoi(argv[4]); Kz = atoi(argv[5]);
  int steps = argc > 6 ? atoi(argv[6]) : 2000, passes = argc > 7 ? atoi(argv[7]) : 400;
  double slack = argc > 8 ? atof(argv[8]) : 1e-3;
  if (!(alo * b > 1 && ahi < 1 && alo <= ahi)) die("a must lie between 1/b and 1");
  build(Kt);
  ia1 = 1 / alo; ia2 = 1 / ahi;
  printf("heights in [%.6f, %.6f], %d cells of %.3g; %lld cells in all (%.2f GB per table)\n",
         zmin, zmax, Kz, hz, (long long)NC, NC * sizeof(cell_t) / 1e9);
  int m = 1; { double pts = b; while (pts * b <= 4096) { pts *= b; m++; } }
  find_inner(m);
  fflush(stdout);
  cell_t *U = xmalloc(NC * sizeof(cell_t)), *V = xmalloc(NC * sizeof(cell_t));
  #pragma omp parallel for
  for (int64_t r = 0; r < NR; r++) for (int32_t j = jlo[r]; j <= jhi[r]; j++) U[off[r] - jlo[r] + j] = (j >= ilo[r] && j <= ihi[r]) ? 1 : 0;

  /* 2. the power method */
  double *hist = xmalloc((steps + 2) * sizeof(double)), logk = 0, top = 0, minr = 0; int64_t supp = 0; int done = 0;
  for (int n = 1; n <= steps; n++) {
    top = apply(U, V, &minr, &supp);
    if (!(top > 0)) { printf("after %d steps no cell is left: this grid gives no lower bound\nRESULT takagi-low %d %.10g %.10g 0 0 %lld %d\n", n, b, alo, ahi, (long long)NC, n); return 0; }
    logk += log(top); done = n; hist[n] = top;
    #pragma omp parallel for
    for (int64_t k = 0; k < NC; k++) { double v = V[k] / top; cell_t w = (cell_t)v; if ((double)w > v) w = ROUND_DOWN(w); U[k] = w < 0 ? 0 : w; }
    if (n % 10 == 0) { printf("  step %4d: largest entry grows by %.8f   smallest ratio %.8f   mean rate %.8f   %lld cells   %.0f s\n", n, top, minr, exp(logk / n), (long long)supp, omp_get_wtime() - t_start); fflush(stdout); }
    if (n > 60 && fabs(hist[n - 25] - top) < 1e-7 * top && fabs(hist[n - 1] - top) < 1e-8 * top) break;
  }
  double steady = top, target = steady * (1 - slack);
  printf("after %d steps of the power method the largest entry grows by %.8f per step; target %.8f\n", done, steady, target);

  /* 3. lower L until A L >= target * L everywhere, 4. the final test */
  double rho = 0; int used = 0;
  for (int p = 0; p <= passes; p++) {
    top = apply(U, V, &minr, &supp); used = p;
    if (!(top > 0) || supp == 0) { rho = 0; break; }
    rho = minr * (1 - 1e-12);
    if (p % 10 == 0) { printf("  pass %4d: smallest ratio %.8f   %lld cells   %.0f s\n", p, minr, (long long)supp, omp_get_wtime() - t_start); fflush(stdout); }
    if (minr >= target || p == passes) break;
    #pragma omp parallel for
    for (int64_t k = 0; k < NC; k++) if (U[k] > 0) {
      double v = V[k] / target; cell_t w = (cell_t)v; if ((double)w > v) w = ROUND_DOWN(w);
      if (w < 0) w = 0;
      if (w < U[k]) U[k] = w;
    }
  }
  /* U is the table of the last call of apply, unchanged since: (A U)(cell) >= V(cell) >= rho U(cell). */
  double umax = 0;
  #pragma omp parallel for reduction(max : umax)
  for (int64_t k = 0; k < NC; k++) if (U[k] > umax) umax = U[k];
  if (!(rho > 0) || !(umax > 0)) rho = 0;
  printf("after %d lowering passes: A L >= rho L on every cell with rho = %.8f   (%lld cells with L > 0, largest L = %.3g)\n", used, rho, (long long)supp, umax);
  if (rho > 0) {
    printf("rate of the fattest slice >= %.8f;  b a = %.8f at a_hi (rate of an average slice)\n", rho, b * ahi);
    printf("Assouad dimension >= %.6f;  box dimension %.6f at a_hi;  excess over the box dimension >= %.6f\n",
           1 + log(rho) / log(b), 2 + log(ahi) / log(b), 1 + log(rho) / log(b) - (2 + log(ahi) / log(b)));
  } else printf("this grid gives no lower bound\n");
  printf("RESULT takagi-low %d %.10g %.10g %.8f %.6f %lld %d\n", b, alo, ahi, rho, rho > 0 ? 1 + log(rho) / log(b) : 0, (long long)NC, done + used);
  printf("time %.1f s\n", omp_get_wtime() - t_start);
  return 0;
}
