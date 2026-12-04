"""Finite gap certificates for sums of rescaled digit sets. Standard Python only."""
from fractions import Fraction as Q


def amplified(alphabet, factors):
    result = {Q(0)}
    for factor in factors:
        result = {a + factor * b for a in result for b in alphabet}
    return sorted(result)


def measured(factors):
    """Test the hull separation criterion for all three projected alphabets."""
    slope = Q(101, 100)
    digits = {0, 1}
    alphabets = [digits, {x+y for x in digits for y in digits},
                 {x+slope*y for x in digits for y in digits}]
    ratio = Q(1, 32**len(factors))
    rows = []
    for alphabet in alphabets:
        values = amplified(alphabet, factors)
        gap = min(y-x for x, y in zip(values, values[1:]))
        tail = (values[-1]-values[0]) * ratio / (1-ratio)
        rows.append((len(values), len(alphabet)**len(factors), gap, tail))
    return rows


def near_rational(bits):
    """An infinite rational family with a tiny gap even before amplification."""
    if bits < 64:
        raise ValueError("the coefficient uniqueness bound requires bits >= 64 here")
    base, degree = 64, 4
    digits = base**degree
    # t = (2^bits+1)/2^bits. Each nonzero digit difference has denominator
    # dividing 2^(degree*bits). Rational-root uniqueness holds since all
    # coefficient differences have magnitude < 2^bits.
    sums = base**2 * (2*base-1)**(degree-1)
    differences = (2*base-1)**2 * (4*base-3)**(degree-1)
    bound = max(differences, (4*base-3)**degree)
    width = 3*(base-1)*(2**degree-1)
    k = 1
    # tail < delta/4 for h=3, eta=2^(-degree*bits), rho=2^(-40k).
    while 2*k*width*48*bound**k*2**(degree*bits) >= 2**(40*k)-1:
        k += 1
    return digits, sums, bound, k


def main():
    for factors in ([Q(1)], [Q(1), Q(4,3), Q(13,8)]):
        rows = measured(factors)
        print(f"factors {', '.join(map(str, factors))}")
        for label, (actual, expected, gap, tail) in zip(("D", "D+D", "D+tD"), rows):
            print(f"  {label}  {actual}/{expected} digits  gap {gap}  tail {tail}  separated {gap > tail}")
        if len(factors) > 1 and not all(n == m and gap > tail for n, m, gap, tail in rows):
            raise AssertionError("amplified certificate failed")
    graph = [(0, 1), (0, 3), (1, 0), (1, 3), (3, 0), (3, 1)]
    for label, small in [("x", {x for x, y in graph}), ("y", {y for x, y in graph}),
                         ("x+y", {x+y for x, y in graph})]:
        values = amplified(small, (Q(1), Q(1, 6)))
        gap = min(y-x for x, y in zip(values, values[1:]))
        tail = (values[-1]-values[0])/35
        if (len(values), gap, tail) != (9, Q(1, 6), Q(1, 10)):
            raise AssertionError(f"dimension-one input certificate failed for {label}")
    if {x-y for x, y in graph} != {-3, -2, -1, 1, 2, 3}:
        raise AssertionError("unexpected difference alphabet")
    print("Dimension-one witness: nine digits, gap 1/6 and tail 1/10 in each input.")
    for bits in (64, 128, 512):
        digits, sums, differences, k = near_rational(bits)
        print(f"H={bits}  |D|={digits}  |D+tD|={sums}  K<={differences}  sufficient k={k}")


if __name__ == "__main__":
    main()
