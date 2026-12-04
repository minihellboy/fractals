"""Exhaustive centers and exact covers for finite correlated base-four digit models.

R and r are radii. They run through powers of four on the integer projection
grid. Scores are finite-scale counts and omit the unknown Assouad constant.
"""
from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from math import log

RULES = (((0, 0), (1, 0), (1, 1), (2, 1)),
         ((0, 0), (0, 1), (1, 1), (1, 2)))


def points(depth):
    layer = [(0, 0)]
    for level in range(depth):
        rule = RULES[level.bit_count() % 2]
        layer = [(4*x+u, 4*y+v) for x, y in layer for u, v in rule]
    return layer


def greedy_jumps(values, r):
    # The leftmost remaining point can be covered as far right as left+2r.
    # Repeated squaring makes counting a long greedy cover logarithmic.
    end = len(values)
    jumps = [[bisect_right(values, x+2*r) for x in values] + [end]]
    while 2**len(jumps) <= end:
        prev = jumps[-1]
        jumps.append([prev[k] for k in prev])
    return jumps


def cover(jumps, left, stop):
    count = 0
    for bit in reversed(range(len(jumps))):
        target = jumps[bit][left]
        if target < stop:
            left = target
            count += 1 << bit
    return count + 1


def worst_window(values, min_levels):
    best = None
    r = 1
    diameter = values[-1] - values[0]
    while r*4**min_levels <= diameter:
        jumps = greedy_jumps(values, r)
        radius = r*4**min_levels
        while radius <= diameter:
            for center in values:
                left = bisect_left(values, center-radius)
                stop = bisect_right(values, center+radius)
                count = cover(jumps, left, stop)
                score = log(count)/log(radius/r)
                if best is None or score > best[0]:
                    best = (score, center, radius, r, count)
            radius *= 4
        r *= 4
    return best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=6)
    parser.add_argument("--min-levels", type=int, default=3)
    args = parser.parse_args()
    if args.depth < 1 or args.min_levels < 1:
        parser.error("depth and minimum number of levels must be positive")
    sample = points(args.depth)
    print(f"{len(sample)} points, Thue–Morse shears, depth {args.depth}")
    print("form  grid_divisor  distinct  center  radius_R  radius_r  covers  score")
    forms = [("x", 1, 0), ("y", 0, 1)] + [(f"x+4^-{j}y", 4**j, 1) for j in range(5)]
    for label, p, q in forms:
        values = sorted({p*x+q*y for x, y in sample})
        result = worst_window(values, args.min_levels)
        denom = 4**args.depth*max(1,p)
        if result is None:
            print(f"{label} {denom} {len(values)} no eligible window")
        else:
            score, center, radius, r, count = result
            print(f"{label} {denom} {len(values)} {center} {radius} {r} {count} {score:.6f}")


if __name__ == "__main__":
    main()
