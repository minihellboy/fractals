# Exact count: for k terms (degree k - 1), the real roots b of polynomials with coefficients +1, -1
# that satisfy 1 < b and b^k < 2. Rational arithmetic only (isolating intervals from sympy).
import itertools, sys
from sympy import Poly, symbols, Rational
x = symbols('x')
for k in range(2, 13):
    hits = []
    for signs in itertools.product((1, -1), repeat=k - 1):
        coeffs = (1,) + signs                      # highest power first, leading coefficient +1
        P = Poly(list(coeffs), x)
        sq = Poly(P.as_expr(), x)
        for (lo, hi), mult in sq.intervals():      # disjoint intervals with rational ends, one real root each
            # refine until the question 1 < b, b^k < 2 is decided
            while True:
                if hi <= 1 or lo ** k >= 2: ok = False; break
                if lo > 1 and hi ** k < 2: ok = True; break
                if lo == hi: ok = (lo > 1 and lo ** k < 2); break
                (lo, hi), = [iv for iv, m in sq.refine_root(lo, hi, eps=(hi - lo) / 8) and [((sq.refine_root(lo, hi, eps=(hi - lo) / 8)), 1)]]
            if ok: hits.append((coeffs, float(lo), float(hi)))
    print(k, len(hits), [(''.join('+' if c > 0 else '-' for c in reversed(co)), round(lo, 7)) for co, lo, hi in hits[:6]])
    sys.stdout.flush()
