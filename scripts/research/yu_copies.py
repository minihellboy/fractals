import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from q5 import *
from collections import Counter
# zero-tilt columns of level 3 and their offsets: follow (t, offset) symbolically: g = c + a^k (T + t (u-1/2))
def descend(t,c,scale,d):
    tp,zp=child(t,Q5(0),d)       # zp = -cst/a  -> cst = -a*zp
    cst=-(a*zp)
    return tp, c+scale*cst, scale*a
res=Counter()
for w in itertools.product(range(8),repeat=3):
    t,c,sc=Q5(0),Q5(0),Q5(1)
    for d in w: t,c,sc=descend(t,c,sc,d)
    if t==Q5(0):
        ys=c/(Q5(1)-sc)          # fixed height of the copy map
        res[ys]+=1
for ys,n in res.most_common(6): print(n, ys, float(ys))
