/*
 * slicecert — an upper bound for the growth of the fattest slice of a rough graph,
 * from a count on a grid of cells.
 *
 * The graphs are those of
 *     f(x) = sum over j of a^j * wave(b^j x),     1/b < a < 1,
 * with wave = distance to the nearest whole number (Takagi, b even)
 *   or wave = cos(2 pi x)                           (Weierstrass, any whole b >= 2).
 *
 * A zoomed column is a piece of the graph over one b-adic interval, stretched to [0, 1] and to a
 * height of order 1. N_n(s, z) is the number of columns of level n on which the zoomed column
 * with state s takes the height z. The count obeys
 *     N_n(s, z) = sum over the b halves e of N_(n-1)(child_e(s), (z + shift_e(s)) / a).
 * The fattest slice is S_n = sup N_n, and the Assouad dimension of the graph is
 * 1 + lim log S_n / (n log b) (chapter "Open problems" of the book).
 *
 * States.
 *   Takagi:      s = t, the tilt. The zoomed column is f(u) + t (u - 1/2), |t| <= 1 / (ab - 1).
 *   Weierstrass: s = (c, tau). c holds the last L digits of the address of the column. They fix
 *                the first L terms of the smooth part exactly. tau is the slope at 0 of the rest.
 *                The rest is tau u + rho(u) with |rho''| <= K2, a number that the program bounds.
 *
 * The grid. States and heights are cut into cells. U(cell) is an upper bound for N_n on the cell.
 * One step sets, for every cell,
 *     U'(cell) = sum over e of the largest U over every cell that the image of the cell can meet.
 * Then N_(n+1) <= U' if N_n <= U. The program starts with U = 1 on every cell that can meet the
 * region where N_0 = 1, and repeats the step. At the end it prints
 *     rho = max over cells of U'(cell) / U(cell).
 * From U' <= rho U on every cell it follows that N_(n+k) <= rho^k U for all k. So the rate of
 * growth of S_n is at most rho, and the dimension is at most 1 + log_b rho.
 *
 * Safety. Every image is made larger by a margin (EPS) that is far above the rounding error of
 * the arithmetic. Every stored U is rounded up. The final ratio is rounded up.
 *
 * With two values of a (a_lo < a_hi, Takagi only) every image is taken over the whole interval
 * of a, and the result holds for every a in [a_lo, a_hi].
 *
 *   gcc -O3 -march=native -fopenmp -o slicecert slicecert.c -lm
 *   ./slicecert takagi b a_lo a_hi Kt Kz steps [dump]
 *   ./slicecert weier  b a L Ntau Kz steps [dump]
 *
 * SLICECERT_COUNTS=1 also prints the bound for the count of each of the first 16 levels.
 * SLICECERT_MIN_STEPS=n forbids a stop before step n.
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
#define ROUND_UP(x) nextafterf((float)(x), INFINITY)
#else
typedef double cell_t;
#define ROUND_UP(x) nextafter((double)(x), INFINITY)
#endif

#define MAXS 6        /* most cells of state that one image can meet */
#define EPS 1e-9      /* margin on states and heights */
#define EPSJ 1e-6     /* margin on cell numbers */
#define PI 3.14159265358979323846

typedef struct { int64_t row; double Alo, Ahi, b1, b2, c1, c2; } succ_t;

static int b;
static double alo, ahi, ia1, ia2;
static int64_t NR;              /* number of state cells ("rows") */
static int32_t *jlo, *jhi;      /* per row: first and last height cell that can hold a slice */
static int64_t *off, NC;        /* per row: offset in the table; total number of cells */
static succ_t *succ;            /* NR * b * MAXS */
static uint8_t *nsucc;          /* NR * b */
static double zmin, zmax, hz;
static int Kz;

static void die(const char *m) { fprintf(stderr, "error: %s\n", m); exit(1); }
static void *xmalloc(size_t n) { void *p = malloc(n); if (!p) die("out of memory"); return p; }
static int64_t ipow(int64_t x, int k) { int64_t r = 1; while (k--) r *= x; return r; }
static double dmin(double x, double y) { return x < y ? x : y; }
static double dmax(double x, double y) { return x > y ? x : y; }

static void set_succ(int64_t row, int e, int64_t to, double Alo, double Ahi) {
  uint8_t *n = &nsucc[row * b + e];
  if (*n >= MAXS) die("too many successor cells; make the cells of state larger or the interval of a smaller");
  succ_t *s = &succ[(row * b + e) * MAXS + *n];
  s->row = to; s->Alo = Alo; s->Ahi = Ahi; (*n)++;
}

static void alloc_rows(void) {
  jlo = xmalloc(NR * sizeof(int32_t)); jhi = xmalloc(NR * sizeof(int32_t)); off = xmalloc(NR * sizeof(int64_t));
  succ = xmalloc((size_t)NR * b * MAXS * sizeof(succ_t)); nsucc = calloc((size_t)NR * b, 1);
  if (!nsucc) die("out of memory");
}

/* The range of heights of every state cell. A height z of a zoomed column lies in one of its b
   parts: z = a z' - A, where z' is a height of the child and A is the shift of that part. So the
   largest height obeys  hi(cell) <= max over parts and child cells of (a hi(child) - A_lo), and the
   same with min for the lowest. Start from a bound Z0 that is safe and repeat: every pass keeps
   the bounds safe and brings them closer by the factor a. */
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
      h += 1e-13; l -= 1e-13;                  /* above the rounding error of one pass */
      if (h > hi[r]) h = hi[r];                /* a bound that was safe stays safe */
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
  printf("ranges of the heights found in %d passes\n", passes);
  free(lo); free(hi); free(lo2); free(hi2);
}

/* ---------------------------------- Takagi ---------------------------------- */
static void build_takagi(int Kt) {
  if (b % 2) die("the Takagi model needs an even b");
  double T = 1 / (alo * b - 1), ht = 2 * T / Kt;
  NR = Kt; alloc_rows();
  double glo = 1 / (ahi * b), ghi = 1 / (alo * b);
  for (int64_t i = 0; i < Kt; i++) for (int e = 0; e < b; e++) {
    double sigma = e < b / 2 ? 1 : -1, tent = 2 * e <= b ? (double)e / b : 1 - (double)e / b;
    double de = -tent - sigma / (2.0 * b), ke = .5 - (double)e / b - 1 / (2.0 * b);
    double t0 = -T + i * ht, t1 = t0 + ht;
    double c[4] = {glo * (t0 + sigma), glo * (t1 + sigma), ghi * (t0 + sigma), ghi * (t1 + sigma)};
    double pmin = dmin(dmin(c[0], c[1]), dmin(c[2], c[3])), pmax = dmax(dmax(c[0], c[1]), dmax(c[2], c[3]));
    int64_t i0 = (int64_t)floor((pmin + T) / ht - EPSJ), i1 = (int64_t)floor((pmax + T) / ht + EPSJ);
    if (i0 < 0) i0 = 0;
    if (i1 > Kt - 1) i1 = Kt - 1;
    for (int64_t p = i0; p <= i1; p++) {
      double s0 = -T + p * ht, s1 = s0 + ht;
      /* tilts of this cell whose image can lie in cell p */
      double ta = dmax(t0, dmin(s0 / glo, s0 / ghi) - sigma - EPS), tb = dmin(t1, dmax(s1 / glo, s1 / ghi) - sigma + EPS);
      if (ta > tb) continue;
      set_succ(i, e, p, de + dmin(ke * ta, ke * tb) - EPS, de + dmax(ke * ta, ke * tb) + EPS);
    }
  }
  printf("model takagi, b = %d, a in [%.10g, %.10g]; %d cells of tilt in [-%.6f, %.6f]\n", b, alo, ahi, Kt, T, T);
  find_ranges(1 / (2 * (1 - ahi)) + T / 2 + 1e-9);
}

/* -------------------------------- Weierstrass -------------------------------- */
static void build_weier(int L, int Ntau) {
  double a = alo, g = 1 / (a * b), taumax = 2 * PI * pow(g, L + 1) / (1 - g), htau = 2 * taumax / Ntau;
  double K2 = 4 * PI * PI * pow(a * b * b, -L) / (a * b * b - 1);
  int64_t ncyl = ipow(b, L);
  NR = ncyl * Ntau; alloc_rows();
  #pragma omp parallel for schedule(dynamic, 64)
  for (int64_t c = 0; c < ncyl; c++) for (int e = 0; e < b; e++) {
    /* the first L terms of the smooth part at u = e / b, and the slope there of term L */
    double Qe = 0, w = 1; int64_t bl = 1;
    for (int l = 1; l <= L; l++) { w /= a; bl *= b; double x = (double)(c % bl) / bl; Qe += w * (cos(2 * PI * (x + (double)e / b / bl)) - cos(2 * PI * x)); }
    double t = -2 * PI * pow(g, L) * sin(2 * PI * ((double)c / ncyl + (double)e / b / ncyl)), eb = (double)e / b;
    double D = -(cos(2 * PI * eb) - 1) - Qe - t / (2.0 * b), E = K2 * eb * eb / 2 + K2 * eb / (2.0 * b);
    double ke = .5 - eb - 1 / (2.0 * b), slack = K2 * eb;
    int64_t child = (e + b * c) % ncyl;
    for (int p = 0; p < Ntau; p++) {
      double t0 = -taumax + p * htau, t1 = t0 + htau;
      double pmin = g * (t0 + t - slack), pmax = g * (t1 + t + slack);
      int64_t p0 = (int64_t)floor((pmin + taumax) / htau - EPSJ), p1 = (int64_t)floor((pmax + taumax) / htau + EPSJ);
      if (p0 < 0) p0 = 0;
      if (p1 > Ntau - 1) p1 = Ntau - 1;
      for (int64_t q = p0; q <= p1; q++) {
        double s0 = -taumax + q * htau, s1 = s0 + htau;
        double ta = dmax(t0, s0 / g - t - slack - EPS), tb = dmin(t1, s1 / g - t + slack + EPS);
        if (ta > tb) continue;
        set_succ(c * Ntau + p, e, child * Ntau + q, D - E + dmin(ke * ta, ke * tb) - EPS, D + E + dmax(ke * ta, ke * tb) + EPS);
      }
    }
  }
  printf("model weier, b = %d, a = %.10g; %lld words of %d digits x %d cells of slope in [-%.6f, %.6f]; K2 = %.3g\n",
         b, a, (long long)ncyl, L, Ntau, taumax, taumax, K2);
  find_ranges(2 / (1 - a) + 2 * PI * g / (1 - g) + taumax / 2 + K2 / 2 + 1e-9);
}

/* ---------------------------------- the step ---------------------------------- */
static inline double branch_max(const cell_t *U, int64_t r, int e, int32_t j) {
  const succ_t *s = &succ[(r * b + e) * MAXS]; int cnt = nsucc[r * b + e]; double best = 0;
  for (int q = 0; q < cnt; q++, s++) {
    int64_t to = s->row;
    double lo = dmin(j * ia1 + s->b1, j * ia2 + s->b2), hi = dmax((j + 1) * ia1 + s->c1, (j + 1) * ia2 + s->c2);
    int64_t j0 = (int64_t)floor(lo), j1 = (int64_t)floor(hi);
    if (j0 < jlo[to]) j0 = jlo[to];
    if (j1 > jhi[to]) j1 = jhi[to];
    const cell_t *p = U + off[to] - jlo[to];
    for (int64_t k = j0; k <= j1; k++) if (p[k] > best) best = p[k];
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc < 8) die("usage: slicecert takagi b a_lo a_hi Kt Kz steps [dump]  |  slicecert weier b a L Ntau Kz steps [dump]");
  int weier = !strcmp(argv[1], "weier"); b = atoi(argv[2]);
  int steps; const char *dump = NULL; double t_start = omp_get_wtime();
  if (weier) {
    alo = ahi = atof(argv[3]); int L = atoi(argv[4]), Ntau = atoi(argv[5]); Kz = atoi(argv[6]); steps = atoi(argv[7]); if (argc > 8) dump = argv[8];
    if (!(alo * b > 1 && alo < 1)) die("a must lie between 1/b and 1");
    build_weier(L, Ntau);
  } else {
    alo = atof(argv[3]); ahi = atof(argv[4]); int Kt = atoi(argv[5]); Kz = atoi(argv[6]); steps = atoi(argv[7]); if (argc > 8) dump = argv[8];
    if (!(alo * b > 1 && ahi < 1 && alo <= ahi)) die("a must lie between 1/b and 1");
    build_takagi(Kt);
  }
  ia1 = 1 / alo; ia2 = 1 / ahi;
  printf("heights in [%.6f, %.6f], %d cells of %.3g; %lld cells in all (%.2f GB per table); set up in %.1f s\n",
         zmin, zmax, Kz, hz, (long long)NC, NC * sizeof(cell_t) / 1e9, omp_get_wtime() - t_start);
  fflush(stdout);
  cell_t *U = xmalloc(NC * sizeof(cell_t)), *V = xmalloc(NC * sizeof(cell_t));
  #pragma omp parallel for
  for (int64_t k = 0; k < NC; k++) U[k] = 1;
  double logk = 0, rmax = 0, rate = 0; int done = 0;
  double *hist = xmalloc((steps + 1) * sizeof(double));
  int min_steps = getenv("SLICECERT_MIN_STEPS") ? atoi(getenv("SLICECERT_MIN_STEPS")) : 40;   /* never stop before this step */
  for (int n = 1; n <= steps; n++) {
    double top = 0, hi = 0; int bad = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(max : top, hi) reduction(| : bad)
    for (int64_t r = 0; r < NR; r++) {
      cell_t *out = V + off[r] - jlo[r]; const cell_t *in = U + off[r] - jlo[r];
      for (int32_t j = jlo[r]; j <= jhi[r]; j++) {
        double sum = 0;
        for (int e = 0; e < b; e++) sum += branch_max(U, r, e, j);
        sum *= 1 + 1e-15;                       /* the sum, rounded up */
        out[j] = (cell_t)sum; if ((double)out[j] < sum) out[j] = ROUND_UP(out[j]);
        if (sum > top) top = sum;
        if (in[j] > 0) { double q = sum / in[j]; if (q > hi) hi = q; } else if (sum > 0) bad = 1;
      }
    }
    if (bad) die("a cell without a count got a count: this must not happen");
    rmax = hi * (1 + 1e-15); logk += log(top); rate = exp(logk / n); done = n;
    #pragma omp parallel for
    for (int64_t k = 0; k < NC; k++) { double v = V[k] / top; cell_t w = (cell_t)v; if ((double)w < v) w = ROUND_UP(w); U[k] = V[k] > 0 && w == 0 ? ROUND_UP((cell_t)0) : w; }
    /* For the Weierstrass model the states are the columns whose level is at least the number of
       digits of a word; a slice of a shallower column can meet more. */
    if (n <= 16 && getenv("SLICECERT_COUNTS")) printf("  step %2d: every slice of level %d meets at most %.0f columns%s\n", n, n, floor(exp(logk) * (1 + 1e-9)), weier ? " (in columns as deep as a word of digits, or deeper)" : "");
    if (n % 10 == 0 || n == steps) { printf("  step %4d: largest ratio %.8f   (max U_n)^(1/n) = %.8f   %.0f s\n", n, rmax, rate, omp_get_wtime() - t_start); fflush(stdout); }
    /* Stop when the largest ratio has settled: it fell by less than 1 part in 10^7 in 25 steps,
       and the largest entry grows at the same rate, to 1 part in 10^6. The second test is needed
       for a near 1, where the largest ratio rests on a plateau for many steps before it falls. */
    hist[n] = rmax;
    if (n > min_steps && rmax < b * (1 - 1e-9) && hist[n - 25] - rmax < 1e-7 * rmax && rmax - top < 1e-6 * rmax) break;
  }
  /* U now holds the table of step `done`, scaled. rmax is the largest ratio of the last step:
     (step applied to the table before) <= rmax * (table before), cell by cell. */
  double rho = rmax, best = rho < rate ? rho : rate;
  printf("after %d steps: U' <= rho U on every cell with rho = %.8f\n", done, rho);
  printf("rate of the fattest slice <= %.8f;  b a = %.8f (rate of an average slice),  b sqrt(a) >= %.8f\n", best, b * alo, b * sqrt(alo));
  printf("Assouad dimension <= %.6f;  box dimension %.6f (at a_hi: %.6f);  2 - alpha/2 = %.6f (at a_lo)\n",
         1 + log(best) / log(b), 2 + log(alo) / log(b), 2 + log(ahi) / log(b), 2 + log(alo) / log(b) / 2);
  printf("RESULT %s %d %.10g %.10g %.8f %.6f %lld %d\n", weier ? "weier" : "takagi", b, alo, ahi, best, 1 + log(best) / log(b), (long long)NC, done);
  if (dump) {
    FILE *fp = fopen(dump, "wb"); if (!fp) die("cannot write the dump");
    fwrite(jlo, sizeof(int32_t), NR, fp); fwrite(jhi, sizeof(int32_t), NR, fp); fwrite(U, sizeof(cell_t), NC, fp); fclose(fp);
    printf("table written to %s (jlo, jhi as int32 per state cell, then the table as %s)\n", dump, sizeof(cell_t) == 4 ? "float32" : "float64");
    printf("zmin %.17g zmax %.17g hz %.17g\n", zmin, zmax, hz);
  }
  printf("time %.1f s\n", omp_get_wtime() - t_start);
  return 0;
}
