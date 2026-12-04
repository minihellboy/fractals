"""Exact-rational entropy enclosures for three integer sums–differences witnesses.

The original 13-point law is from the Mosaic Intelligence certificate
https://doi.org/10.5281/zenodo.20794135. Part VII.4 describes both refinements.
Decimal.ln is correctly rounded to nearest. Adjacent decimal values enclose
each logarithm. All operations on those endpoints use exact fractions.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction


PUBLISHED = (10**36, [
    224240334409178122023436378222063098, 28152951098208187450922173968724535,
    249659158235346170979535395401210, 21948880049702064522424736656,
    97361833892100293951, 1406,
])
REFINED = (10**85, [
    2242403344091781220234363782220630981826396890481700405890465527601005038230972564417,
    281529510982081874509221739687245347585709932758549637332709369721237029720300753484,
    2496591582353461709795353954012097770139425032025417280011150801964835386699686020,
    219488800497020645224247366556362103558722764105451811278408131185450183120613,
    973618338921002939510457534564738316694341607456366333891547112796488,
    14055199099486919864791374428344359171259223426649178,
])
EXTENDED = (10**85, [
    2242403344091781220234363782220630981826396890481700405890465527409072318069666394213,
    281529510982081874509221739687245347585709932758549637332709369589304982703176628248,
    2496591582353461709795353954012097770139425032025417280011150808773393233374831195,
    219488800497020645224247366556362103558722764105451811278413905476563571475788,
    973618338921002939510457534564738316694341607456369177132275061782063,
    14055199099486919864791374428344360571686277339722155, 689774864147977348,
])
LOWER = "1.7789888414206935498051938874772894751100085774683103512618163097637"


def entropy(counts, total):
    low = high = Fraction(0)
    with localcontext() as context:
        context.prec = 130
        log_total = Decimal(total).ln()
        for count in counts:
            log_count = Decimal(count).ln()
            weight = Fraction(count, total)
            low += weight*(Fraction(log_total.next_minus()) - Fraction(log_count.next_plus()))
            high += weight*(Fraction(log_total.next_plus()) - Fraction(log_count.next_minus()))
    return low, high


def ratio(law):
    total, half_counts = law
    counts = [total - 2*sum(half_counts)] + half_counts
    if min(counts) <= 0:
        raise ValueError("the proposed law must give every support point positive mass")
    n = len(half_counts)
    projected = [Counter() for _ in range(4)]
    for d in range(-n, n+1):
        s = 1 if d % 2 else 2
        x, y = (s+d)//2, (s-d)//2
        for distribution, value in zip(projected, (x, y, x+y, x-y)):
            distribution[value] += counts[abs(d)]
    assert all(sum(distribution.values()) == total for distribution in projected)
    a, b, s, d = [entropy(distribution.values(), total) for distribution in projected]
    return d[0] / max(a[1], b[1], s[1]), d[1] / max(a[0], b[0], s[0])


def verify():
    old, refined, extended = (ratio(law) for law in (PUBLISHED, REFINED, EXTENDED))
    assert old[1] < refined[0] <= refined[1] < Fraction(LOWER) < extended[0]
    assert 4*Fraction(1, 10**35) < extended[0]-old[1] <= extended[1]-old[0] < 5*Fraction(1, 10**35)
    assert 6*Fraction(1, 10**68) < extended[0]-refined[1] <= extended[1]-refined[0] < 7*Fraction(1, 10**68)
    return LOWER


if __name__ == "__main__":
    print("15-point rational witness proves lambda >", verify())
