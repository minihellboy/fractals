"""Count critical points on a rectangle of real binary/ternary energy parameters.

All interval endpoints are rational. Each accepted cell certifies the whole
positive temperature parameter axis, including its unbounded end.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from certify_six import UNIT, expneg


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __add__(self, other):
        other = as_interval(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-as_interval(other))

    def __mul__(self, other):
        other = as_interval(other)
        corners = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def sign(self):
        return 1 if self.lo > 0 else -1 if self.hi < 0 else 0


def as_interval(value):
    return value if isinstance(value, Interval) else Interval(Q(value), Q(value))


def value(rate, p, q):
    a, b, j = rate
    return a*p + b*q + j


def terms(p, q):
    # Group formally equal rates before evaluating on the parameter box.
    h = q-p
    grouped = {}
    for (a, b), weight in [((0, 0), p*p), ((-1, 1), q*q), ((0, 1), h*h)]:
        for c, d in [(0, 0), (1, 0), (0, 1)]:
            for j in (0, 1):
                rate = (a+c, b+d, j)
                coefficient = weight*value((1+a-2*c, b-2*d, 2*j-1), p, q)
                grouped[rate] = grouped.get(rate, 0) + coefficient
    return sorted(grouped.items(), key=lambda row: value(row[0], p, q).lo)


def rate_difference(fast, slow, p, q):
    return value(tuple(x-y for x, y in zip(fast, slow)), p, q)


@lru_cache(maxsize=16384)
def exp_bounds(x):
    return expneg(x)


def exp_on_interval(x):
    return Interval(Q(exp_bounds(x.hi)[0], UNIT), Q(exp_bounds(x.lo)[1], UNIT))


def certify_cell(p, q, upper_only=False):
    rows = terms(p, q)
    if any(rate_difference(b, a, p, q).lo <= 0 for (a, _), (b, _) in zip(rows, rows[1:])):
        return None
    original = rows.copy()
    signs = []
    while rows:
        signs.append(sum(c for _, c in rows).sign())
        largest, _ = rows.pop()
        rows = [(r, c*rate_difference(largest, r, p, q)) for r, c in rows]
    upper = sum(a != b for a, b in zip(signs, signs[1:]))
    if 0 in signs or upper > 2:
        return None
    if not upper_only:
        mid = sum(c*exp_on_interval(value(r, p, q)*Q(3, 2)) for r, c in original).sign()
        end = original[0][1].sign()
        if mid == 0 or end == 0 or signs[0] == mid or mid == end:
            return None
    return ''.join('+' if s > 0 else '-' for s in signs)


def verify(p, q, max_depth, upper_only=False):
    pending = [(p, q, 0)]
    histories = {}
    deepest = 0
    while pending:
        p_box, q_box, depth = pending.pop()
        signs = certify_cell(p_box, q_box, upper_only)
        if signs:
            histories[signs] = histories.get(signs, 0) + 1
            deepest = max(deepest, depth)
            continue
        if depth == max_depth:
            raise ValueError(f"unresolved cell {p_box}, {q_box}")
        if p_box.hi-p_box.lo >= q_box.hi-q_box.lo:
            mid = (p_box.lo+p_box.hi)/2
            pending.extend((part, q_box, depth+1) for part in
                           (Interval(p_box.lo, mid), Interval(mid, p_box.hi)))
        else:
            mid = (q_box.lo+q_box.hi)/2
            pending.extend((p_box, part, depth+1) for part in
                           (Interval(q_box.lo, mid), Interval(mid, q_box.hi)))
    return histories, deepest


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--radius", type=Q, default=Q(1, 250))
    parser.add_argument("--p", type=Q, nargs=2, metavar=("LO", "HI"))
    parser.add_argument("--q", type=Q, nargs=2, metavar=("LO", "HI"))
    parser.add_argument("--upper-only", action="store_true",
                        help="certify at most two critical points, without interior sign witnesses")
    parser.add_argument("--max-depth", type=int, default=24)
    args = parser.parse_args()
    if not 0 < args.radius < Q(1, 4) or args.max_depth < 0:
        parser.error("choose a positive radius below 1/4 and a nonnegative depth")
    p = Interval(Q(4, 5)-args.radius, Q(4, 5)+args.radius)
    q = Interval(Q(3, 2)-args.radius, Q(3, 2)+args.radius)
    if args.p is not None:
        p = Interval(*args.p)
    if args.q is not None:
        q = Interval(*args.q)
    if not 0 < p.lo <= p.hi < q.lo <= q.hi:
        parser.error("the rectangle must satisfy 0 < p <= p_max < q_min <= q")
    try:
        histories, depth = verify(p, q, args.max_depth, args.upper_only)
    except ValueError as exc:
        parser.exit(1, f"The sign test did not certify the full rectangle. {exc}\n")
    maximum = max(sum(a != b for a, b in zip(chain, chain[1:])) for chain in histories)
    claim = f"at most {maximum}" if args.upper_only else "exactly two"
    noun = "critical point" if args.upper_only and maximum == 1 else "critical points"
    print(f"p in [{p.lo}, {p.hi}], q in [{q.lo}, {q.hi}]: {claim} {noun} for every pair")
    print(f"cells {sum(histories.values())}, maximum subdivision depth {depth}, sign chains {histories}")


if __name__ == "__main__":
    main()
