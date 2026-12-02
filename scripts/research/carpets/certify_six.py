"""Exact rational certificate: a six-map carpet with at least eight transitions.

No floating-point arithmetic is used by the verifier. exp(-x) is enclosed by an
alternating Taylor series on [0,1], then outward-rounded dyadic squaring. For x>=128,
0 < exp(-x) < 2^-128 follows from e>2. The interval and zero-count mathematics is
spelled out in the structural research note. This is not a Lean kernel certificate.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

PRECISION = 128
UNIT = 1 << PRECISION


def ceildiv(n, d):
    return -((-n)//d)


def expneg(x):
    """Integers L,U with L/2^128 <= exp(-x) <= U/2^128 for rational x>=0."""
    x = Q(x)
    if x < 0:
        raise ValueError('Nonnegative argument required')
    if x >= 128:
        return 0, 1
    squarings = 0
    while x > 1:
        x /= 2
        squarings += 1
    term = total = Q(1)
    for k in range(1, 42):
        term *= -x/k
        total += term
        if k == 40:
            upper = total
    lower = total
    lo = (lower.numerator*UNIT)//lower.denominator
    hi = ceildiv(upper.numerator*UNIT, upper.denominator)
    assert 0 <= lo <= hi <= UNIT
    for _ in range(squarings):
        lo, hi = lo*lo//UNIT, ceildiv(hi*hi, UNIT)
    return lo, hi


def exp_interval(rate, lo, hi):
    return expneg(rate*hi)[0], expneg(rate*lo)[1]


def sum_exp(rates, lo, hi):
    rows = [exp_interval(Q(b),lo,hi) for b in rates]
    return sum(x[0] for x in rows), sum(x[1] for x in rows)


B = [Q(2), Q(800)]
D = [Q(120), Q(180), Q(2_000_000)]
A, C = Q(1), Q(5,4)


def pressure_sign(t):
    """Sign of 5*(psi_B-psi_D)=log(S_D^4/S_B^5), certified by integers."""
    bl,bh = sum_exp(B,t,t)
    dl,dh = sum_exp(D,t,t)
    lo,hi = dl**4*UNIT-bh**5, dh**4*UNIT-bl**5
    return (1 if lo>0 else -1 if hi<0 else 0), (lo,hi)


def derivative_numerator(lo, hi):
    lower = upper = Q(0)
    for b in B:
        for d in D:
            coefficient = C*b-A*d
            el,eh = exp_interval(b+d,lo,hi)
            left,right = coefficient*el, coefficient*eh
            lower += min(left,right)
            upper += max(left,right)
    return lower/UNIT,upper/UNIT


def isolate(left, right):
    sl,_ = pressure_sign(left)
    sr,_ = pressure_sign(right)
    assert sl*sr == -1
    for _ in range(180):
        el,eh = derivative_numerator(left,right)
        if (el>0 or eh<0) and right-left < Q(1,10**15):
            assert sum_exp(B,left,right)[0] > UNIT
            assert sum_exp(D,left,right)[0] > UNIT
            return dict(left=str(left),right=str(right),left_sign=sl,right_sign=sr,
                derivative_numerator_lower=str(el),derivative_numerator_upper=str(eh),
                both_pressures_negative=True)
        mid = (left+right)/2
        sm,_ = pressure_sign(mid)
        assert sm != 0, 'Increase precision; no uncertified sign is accepted'
        if sm == sl:
            left = mid
        else:
            right = mid
    raise AssertionError('Failed to certify a transverse crossing')


def verify():
    if not __debug__:
        raise RuntimeError('Assertions are required: run Python without -O')
    samples = list(map(Q,['1/100000000','1/100000','1/1000','1/200']))
    signs = [pressure_sign(t)[0] for t in samples]
    assert signs == [1,-1,1,-1]
    roots = [isolate(a,b) for a,b in zip(samples,samples[1:])]
    # H=e^(920t) E, K=e^(60t) H'. Then K' is an exponential sum
    # with coefficients (rate-980)*(rate-920)*coefficient. All surviving
    # coefficients are strictly negative: K decreases, H has <=2 zeros,
    # and F has <=3 zeros by Rolle. The three certified roots are all of them.
    curvature_terms = [(b+d-980,(b+d-980)*(b+d-920)*(C*b-A*d)) for b in B for d in D]
    curvature_terms = [(r,a) for r,a in curvature_terms if a]
    assert len(curvature_terms)==4 and all(a<0 for r,a in curvature_terms)
    # Before common rescaling: inactive column A0=1/100, B0=10^8.
    # Horizontal dimension d>2 since sum exp(-2Aj)>1.
    assert sum_exp([Q(1,100),A,C],Q(2),Q(2))[0] > UNIT
    # At tau=10^-8: inactive term <=e^-1; active weighted terms <=2e^-2+3e^-5/2.
    assert expneg(Q(1))[1]+2*expneg(Q(2))[1]+3*expneg(Q(5,2))[1] < UNIT
    # The last sample is before tmax because column B still has S_B>1.
    assert sum_exp(B,samples[-1],samples[-1])[0] > UNIT
    # Common power c=10 gives horizontal and vertical gaps, and preserves the partition.
    assert sum_exp([Q(1,100),A,C],Q(10),Q(10))[1] < UNIT
    for rates in [[Q(100_000_000)],B,D]:
        assert sum_exp(rates,Q(10),Q(10))[1] < UNIT
    assert min(B)>A and min(D)>C
    return dict(status='verified using Python integer/Fraction arithmetic only',precision_bits=PRECISION,
        method='Taylor terms 0..40 upper and 0..41 lower; outward dyadic squaring; e>2 tail',
        normalized_log_parameters=[['1/100',['100000000']],['1',['2','800']],['5/4',['120','180','2000000']]],
        geometric_common_power='10',tau='1/100000000',
        sample_t=list(map(str,samples)),sample_signs=signs,roots=roots,
        crossing_upper_certificate=dict(H='exp(920t)*E(t)',K='exp(60t)*H_prime(t)',
            K_prime_terms=[dict(rate=str(r),coefficient=str(a)) for r,a in curvature_terms],
            argument='All K-prime coefficients are negative; Rolle gives at most two zeros of E and three of F'),
        conclusion='Exactly three transverse switches between strictly concave pressures, inside the negative envelope: exactly eight second-order transition points for this carpet',
        scope='Uses the published spectrum formula and Corollary D; not an exact value of f(6) and not Lean-certified')


if __name__ == '__main__':
    result = verify()
    out = Path(__file__).resolve().parents[3]/'research/2026-11-15-structural'
    out.mkdir(parents=True,exist_ok=True)
    (out/'six-map-certificate.json').write_text(json.dumps(result,indent=2)+'\n')
    print('PASS: exact rational signs +,-,+,-; exactly three transverse negative-pressure crossings; valid six-map geometry; exactly eight transitions in this example; f(6) >= 8')
    for i,root in enumerate(result['roots'],1):
        print(f'Root {i}: {root["left"]} < t < {root["right"]}; derivative sign {root["right_sign"]}')
