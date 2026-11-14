from fractions import Fraction as F
import itertools, math
class Q5:
    __slots__=('p','q')
    def __init__(s,p,q=0): s.p=F(p); s.q=F(q)
    def __add__(s,o): o=o if isinstance(o,Q5) else Q5(o); return Q5(s.p+o.p,s.q+o.q)
    __radd__=__add__
    def __neg__(s): return Q5(-s.p,-s.q)
    def __sub__(s,o): return s+(-(o if isinstance(o,Q5) else Q5(o)))
    def __rsub__(s,o): return Q5(o)-s
    def __mul__(s,o): o=o if isinstance(o,Q5) else Q5(o); return Q5(s.p*o.p+5*s.q*o.q, s.p*o.q+s.q*o.p)
    __rmul__=__mul__
    def inv(s): d=s.p*s.p-5*s.q*s.q; return Q5(s.p/d,-s.q/d)
    def __truediv__(s,o): o=o if isinstance(o,Q5) else Q5(o); return s*o.inv()
    def __float__(s): return float(s.p)+float(s.q)*math.sqrt(5)
    def key(s): return (s.p,s.q)
    def __eq__(s,o): return s.key()==o.key()
    def __hash__(s): return hash(s.key())
    def __repr__(s): return f"({s.p}+{s.q}√5)"
a=Q5(F(1,16),F(1,16)); b=8
# child d of zoomed column g_t(u)=T(u)+t(u-1/2) on [d/8,(d+1)/8]:
# T((d+u)/8) = tent((d+u)/8) + a T(u); tent(x)=x for x<=1/2 (d<=3), 1-x (d>=4)
def child(t,z,d):
    # g_t((d+u)/8) = s*(d+u)/8 + c0 + a T(u) + t((d+u)/8 - 1/2), s=+1,c0=0 (d<=3) or s=-1,c0=1
    s,c0=(1,0) if d<=3 else (-1,1)
    slope=(t+s)*F(1,8)          # coefficient of u
    const=c0+s*F(d,8)+t*(F(d,8)-F(1,2))   # value at u=0 minus a*T(0)
    tp=slope/a                  # new tilt t' with a*(T(u)+t'(u-1/2)) + const + a t'/2
    cst=const+a*tp*F(1,2)
    zp=(z-cst)/a
    return tp,zp
