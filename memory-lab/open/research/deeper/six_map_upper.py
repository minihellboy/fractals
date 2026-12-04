"""Exact certificate for at most four binary/ternary pressure intersections.

Run with ordinary Python, or use the faster interchangeable FLINT backend:
    uv run --no-project --with python-flint python scripts/research/carpets/six_map_upper.py --backend flint
The sign and covering arguments are in Part VII of the project's proof note.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


class Polynomial(dict):
    """Sparse integer polynomials in the three coordinates of a cone."""
    @staticmethod
    def cast(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial({(0, 0, 0): value}) if value else Polynomial()

    def __add__(self, other):
        result = Polynomial(self)
        for key, coefficient in self.cast(other).items():
            value = result.get(key, 0) + coefficient
            if value:
                result[key] = value
            else:
                result.pop(key, None)
        return result

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({key: -value for key, value in self.items()})

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other) + (-self)

    def __mul__(self, other):
        result = Polynomial()
        for (i, j, k), a in self.items():
            for (u, v, w), b in self.cast(other).items():
                key = (i+u, j+v, k+w)
                result[key] = result.get(key, 0) + a*b
        return Polynomial({key: value for key, value in result.items() if value})

    __rmul__ = __mul__

    def coeffs(self):
        return self.values()


def generators(backend):
    if backend == "flint":
        from flint import fmpz_mpoly_ctx
        return fmpz_mpoly_ctx.get(("X", "Y", "Z")).gens()
    return tuple(Polynomial({ray: 1}) for ray in AXES)


AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def primitive(ray):
    divisor = gcd(*ray)
    return tuple(x//divisor for x in ray)


def edge_point(u, v, a, b):
    return primitive(tuple(abs(b)*x + abs(a)*y for x, y in zip(u, v)))


def normalized(ray):
    return tuple(Fraction(x, sum(ray)) for x in ray)


def double_area(triangle):
    a, b, c = map(normalized, triangle)
    return abs((b[0]-a[0])*(c[1]-a[1]) - (c[0]-a[0])*(b[1]-a[1]))


def clip(polygon, line, side):
    result = []
    for u, v in zip(polygon, polygon[1:]+polygon[:1]):
        a, b = side*dot(u, line), side*dot(v, line)
        if a >= 0:
            result.append(u)
        if a*b < 0:
            result.append(edge_point(u, v, a, b))
    return result


def variance_terms(binary, p, h):
    # q=p+h. Group formally equal rates before evaluating the polynomial.
    q = p+h
    energies = ((0, 0, 0), (0, 1, 0), (0, 1, 1))
    terms = {}
    for rate, weight in [((0, 0, 0), p*p), ((0, 0, 1), q*q), ((0, 1, 1), h*h)]:
        for energy in energies:
            for j in (0, 1):
                key = (j, rate[1]+energy[1], rate[2]+energy[2])
                coefficient = (2*j-1)*binary + p + dot(rate, (binary, p, h)) - 2*dot(energy, (binary, p, h))
                terms[key] = terms.get(key, 0) + weight*coefficient
    return terms


def rate_chambers():
    rates = variance_terms(1, 2, 3).keys()
    planes = set()
    for r, s in combinations(rates, 2):
        line = primitive(tuple(x-y for x, y in zip(r, s)))
        if min(line) < 0 < max(line):
            planes.add(max(line, tuple(-x for x in line)))
    polygons = [list(AXES)]
    for line in sorted(planes):
        parts = []
        for polygon in polygons:
            signs = [dot(line, v) for v in polygon]
            if min(signs) < 0 < max(signs):
                parts.extend(clip(polygon, line, side) for side in (-1, 1))
            else:
                parts.append(polygon)
        polygons = parts
    triangles = [(p[0], p[j], p[j+1]) for p in polygons for j in range(1, len(p)-1)]
    areas = [double_area(triangle) for triangle in triangles]
    if min(areas) <= 0 or sum(areas) != 1:
        raise ArithmeticError("rate chambers failed the exact area check")
    return triangles


def split(triangle):
    vertices = list(map(normalized, triangle))
    edges = combinations(range(3), 2)
    i, j = max(edges, key=lambda e: sum((a-b)**2 for a, b in zip(vertices[e[0]], vertices[e[1]])))
    a, b, c = triangle[i], triangle[j], triangle[3-i-j]
    midpoint = edge_point(a, b, sum(a), sum(b))
    return (a, midpoint, c), (midpoint, b, c)


def cone_sign(poly):
    """Strict sign in the open cone, 0 if identically zero, None if undecided."""
    coeffs = poly.coeffs()
    if not poly:
        return 0
    if min(coeffs) >= 0:
        return 1
    if max(coeffs) <= 0:
        return -1
    return None


def generic_signs(poly):
    sign = cone_sign(poly)
    if sign == 0:
        raise ArithmeticError("an endpoint polynomial is identically zero")
    return (-1, 1) if sign is None else (sign,)


def variations(signs):
    return sum(a != b for a, b in zip(signs, signs[1:]))


def variance_bound(triangle, xyz):
    params = [dot(row, xyz) for row in zip(*triangle)]
    terms = variance_terms(*params)
    interior = tuple(map(sum, zip(*triangle)))
    order = sorted(terms, key=lambda r: dot(r, interior))
    for lower, upper in zip(order, order[1:]):
        if any(dot(lower, v) > dot(upper, v) for v in triangle) or dot(lower, interior) == dot(upper, interior):
            raise ArithmeticError("an exponential rate order is not fixed on this triangle")
    rates = [dot(r, params) for r in order]
    coeffs = [terms[r] for r in order]
    signs = [generic_signs(c) for c in coeffs]
    size = len(order)
    low = [[c] for c in coeffs]
    high = [[1+0*xyz[0]] for _ in coeffs]
    for j in range(size):
        for i in range(j):
            low[j].append(low[j][-1]*(rates[i]-rates[j]))
        for i in reversed(range(j+1, size)):
            high[j].append(high[j][-1]*(rates[i]-rates[j]))

    @lru_cache(None)
    def bound(lo, hi):
        # Keys are signs at zero and eventually at infinity.
        ends = tuple(s*(-1)**lo for s in signs[lo])
        if lo == hi:
            return {(s, s): 0 for s in ends}
        initial = sum(low[j][lo]*high[j][size-1-hi] for j in range(lo, hi+1))
        starts = generic_signs(initial)
        drop_low, drop_high = bound(lo+1, hi), bound(lo, hi-1)
        descartes = max(variations(row) for row in product(*signs[lo:hi+1]))
        result = {}
        for start, end in product(starts, ends):
            by_descartes = descartes - int(descartes % 2 != (start != end))
            by_low = max(n+(start != u)-(end != v) for (u, v), n in drop_low.items())
            by_high = max(n+(start != u) for (u, v), n in drop_high.items() if v == end)
            result[start, end] = min(by_descartes, by_low, by_high)
        return result

    return max(bound(0, size-1).values())


SMALL_CONE = ((1, 0, 1), (20, 1, 19), (20, 1, 20))
PRESSURE_ORDER = (0, 1, 3, 2, 4, 5)


def small_sector(triangle):
    return all(20*p <= binary and binary <= p+h <= binary+p for binary, p, h in triangle)


def leading(mask, signs):
    order = PRESSURE_ORDER
    j = next(j for j in order if not mask & (1 << j))
    return signs[j]*(-1)**sum(bool(mask & (1 << k)) for k in order[:order.index(j)])


def surviving_histories(signs, pressure_start, pivots):
    masks = [0]
    for k in pivots[:-1]:
        masks.append(masks[-1] | (1 << k))
    right = (signs[0],) + tuple(leading(m, signs) for m in masks)
    required = 5 + int(pressure_start == signs[0]) + variations(right)
    for initial in product((1, -1), repeat=5):
        if variations((pressure_start,) + initial + (right[-1],)) >= required:
            yield dict(zip(masks[:-1], initial))


def determinant(a, b):
    return a[0]*b[1] - a[1]*b[0]


def incompatible(rows):
    # The rows stand for A*u+B*v+C > 0. Find a positive combination
    # annihilating the u,v coefficients with nonpositive constant term.
    for a, b, c in rows:
        if not a and not b and cone_sign(c) in (-1, 0):
            return True
    pairs = {}
    for i, j in combinations(range(len(rows)), 2):
        a, b = rows[i], rows[j]
        det = determinant(a, b)
        sign = cone_sign(det)
        pairs[i, j] = det, sign
        if sign == 0:
            for k in (0, 1):
                s = cone_sign(a[k])
                if s in (-1, 1) and cone_sign(b[k]) == -s:
                    if cone_sign(s*(a[k]*b[2]-b[k]*a[2])) in (-1, 0):
                        return True
    for i, j, k in combinations(range(len(rows)), 3):
        a, b, c = rows[i], rows[j], rows[k]
        x, sx = pairs[j, k]
        y, sy = pairs[i, k]
        z, sz = pairs[i, j]
        if sx in (-1, 1) and sy == -sx and sz == sx:
            if cone_sign(sx*(x*a[2]-y*b[2]+z*c[2])) in (-1, 0):
                return True
    return False


def verify_small_sector(xyz):
    binary, p, h = [dot(row, xyz) for row in zip(*SMALL_CONE)]
    zero, one = 0*xyz[0], 1+0*xyz[0]
    q = p+h
    rates = [zero, p, q, binary, binary+p, binary+q]
    if any(cone_sign(rates[j]-rates[i]) != 1 for i, j in zip(PRESSURE_ORDER, PRESSURE_ORDER[1:])):
        raise ArithmeticError("incorrect pressure rate order")
    rows = ([(one, zero, -e) for e in (zero, p, q)]
            + [(zero, one, -e) for e in (zero, p, q)])

    @lru_cache(None)
    def initial(mask):
        terms = []
        for j in range(6):
            if mask & (1 << j):
                continue
            factor = one
            for k in range(6):
                if mask & (1 << k):
                    factor *= rates[k]-rates[j]
            terms.append(tuple(factor*x for x in rows[j]))
        return tuple(map(sum, zip(*terms)))

    for pivots in (PRESSURE_ORDER, PRESSURE_ORDER[::-1]):
        mask = 0
        for pivot in pivots:
            if not any(initial(mask)):
                raise ArithmeticError("an initial pressure moment is identically zero")
            mask |= 1 << pivot

    checked = 0
    for signs in product((1, -1), repeat=6):
        for start in (1, -1):
            required = 5 + int(start == signs[0])
            if variations(tuple(signs[j] for j in PRESSURE_ORDER)) + 1 < required:
                continue
            constraints = [tuple(s*x for x in row) for row, s in zip(rows, signs)]
            constraints.append((-one, one, zero))
            constraints.append((5*one, -5*one, 8*binary) if start == 1 else (-2*one, 2*one, -3*binary))
            if incompatible(constraints):
                continue
            for left in surviving_histories(signs, start, PRESSURE_ORDER):
                for right in surviving_histories(signs, start, PRESSURE_ORDER[::-1]):
                    if any(m in right and s != right[m] for m, s in left.items()):
                        continue
                    history = left | right
                    extras = [tuple(s*x for x in initial(m)) for m, s in history.items()]
                    if not incompatible(constraints + extras):
                        raise ArithmeticError(f"unresolved pressure history {signs}, {start}, {history}")
                    checked += 1
    return checked


def verify(backend="python"):
    xyz = generators(backend)
    histories = verify_small_sector(xyz)
    initial = rate_chambers()
    pending = [(triangle, 0) for triangle in initial]
    counts = Counter()
    area = Fraction(0)
    deepest = 0
    while pending:
        triangle, depth = pending.pop()
        deepest = max(deepest, depth)
        if small_sector(triangle):
            counts["pressure"] += 1
        elif variance_bound(triangle, xyz) <= 2:
            counts["variance"] += 1
        else:
            if depth >= 11:
                raise ArithmeticError(f"unresolved parameter triangle {triangle}")
            pending.extend((sub, depth+1) for sub in split(triangle))
            continue
        area += double_area(triangle)
    if area != 1:
        raise ArithmeticError("the certified leaves do not cover the parameter simplex")
    return {"initial_triangles": len(initial), "variance_leaves": counts["variance"],
            "pressure_leaves": counts["pressure"], "pressure_histories": histories,
            "maximum_depth": deepest, "normalized_area": str(area)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("python", "flint"), default="python")
    print(verify(parser.parse_args().backend))
