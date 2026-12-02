"""Probe of 2 December 2026: does a Budan-Fourier rule bound the crossings of a two-map and a
three-map column pressure by four (which would give f(6) = 10)?

E(t) = sum_{i,l} (A2*B1i - A1*B2l) exp(-(B1i + B2l) t) is the numerator of (psi_1 - psi_2)'.
Crossings on t > 0 are at most 1 + (zeros of E on t > 0). Two generalized-derivative sequences
(smallest rates removed first, largest rates removed first) each bound the zeros of E on (0, inf)
by a count of sign changes at t = 0. The sequences are our own reading of what the rule of
F. Bihan, arXiv:2611.12613, gives for sums of exponentials; the paper itself was read only in
its abstract. Exact rational arithmetic for the bounds; floating point only for the true counts
in the flagged cases. This is a scan, not a proof.

Result of 2 December 2026 (200,000 samples, seed 2): the smaller of the two bounds is at most 3
in 199,996 cases and equals 4 in 4 cases (true count there: 0 or 2). So the rule with these two
orders is not yet a proof. Not tried: the free shift in each step (any rho between two rates).

Usage: python budan_fourier_probe.py [samples] [seed]
"""
import random, sys, math
from fractions import Fraction as Fr
from collections import Counter
def sgn(x): return (x>0)-(x<0)
def changes(seq):
    s=[sgn(x) for x in seq if x!=0]
    return sum(1 for a,b in zip(s,s[1:]) if a!=b)
def sample(rng):
    def lu(lo,hi):  # log-uniform rational
        return Fr(math.exp(rng.uniform(math.log(lo),math.log(hi)))).limit_denominator(10**6)
    A1=Fr(1); A2=lu(0.05,20)
    mode=rng.random()
    if mode<0.5:   # wide
        b11=A1+lu(1e-3,50); b12=b11+lu(1e-3,200)
        b21=A2+lu(1e-3,50); b22=b21+lu(1e-3,200); b23=b22+lu(1e-3,400)
    else:          # near the region of the ten-transition example (ratios like 0.9, 1.4, alpha 1.6)
        b11=A1+lu(1e-4,2); b12=b11+lu(0.2,5)*1
        b21=A2+lu(1e-4,2); b22=b21+lu(0.2,5); b23=b22+lu(0.05,5)
    return A1,[b11,b12],A2,[b21,b22,b23]
def terms(A1,B1,A2,B2):
    d={}
    for x in B1:
        for y in B2:
            d[x+y]=d.get(x+y,0)+(A2*x-A1*y)
    return sorted((r,c) for r,c in d.items() if c!=0)
def bf(tm):
    r=[x for x,_ in tm]; c=[y for _,y in tm]; s=len(tm)
    G=[]
    for k in range(s):
        tot=Fr(0)
        for j in range(k,s):
            p=c[j]
            for i in range(k): p*= (r[j]-r[i])
            tot+=p
        G.append(tot)
    return changes(c), changes(G)
def bf_rev(tm):
    r=[x for x,_ in tm]; c=[y for _,y in tm]; s=len(tm); H=[]
    for m in range(s,0,-1):
        tot=Fr(0)
        for j in range(m):
            p=c[j]
            for i in range(m,s): p*=(r[i]-r[j])
            tot+=p
        H.append(tot)
    return changes(H)
def true_changes(tm):
    r=[float(x) for x,_ in tm]; c=[float(y) for _,y in tm]
    r0=r[0]; n=0; prev=0
    # t on a log grid; factor out exp(-r0 t)
    for k in range(4000):
        t=10**(-7+ (k/4000)*10)
        v=sum(cj*math.exp(-(rj-r0)*t) for rj,cj in zip(r,c))
        s_=sgn(v)
        if s_ and prev and s_!=prev: n+=1
        if s_: prev=s_
    return n

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 2)
    hist = Counter(); flagged = []
    for _ in range(n):
        P = sample(rng); tm = terms(*P)
        VD, V0 = bf(tm); V1 = bf_rev(tm); b = min(VD - V0, V1)
        hist[b] += 1
        if b >= 4: flagged.append((P, VD, V0, V1, true_changes(tm)))
    print('samples', n, 'histogram of the smaller bound:', dict(sorted(hist.items())))
    print('cases with bound >= 4:', len(flagged), 'true sign changes there:', dict(Counter(f[4] for f in flagged)))
    for f in flagged[:6]:
        print([round(float(x), 5) for x in (f[0][0], *f[0][1], f[0][2], *f[0][3])], 'Descartes', f[1], 'V(0)', f[2], 'reverse', f[3], 'true', f[4])
