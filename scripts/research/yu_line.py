import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from q5 import *
import numpy as np
K=7; N=8**K; u=np.arange(N+1)/N; T=np.zeros(N+1); af=float(a)
for j in range(40):
    x=(8.0**j*u)%1.0; T+=af**j*np.minimum(x,1-x)
cache={}
def rng(t):
    k=round(float(t),12)
    if k not in cache:
        g=T+float(t)*(u-0.5); cache[k]=(g.min(),g.max())
    return cache[k]
amb=[0]
def alive(t,z):
    lo,hi=rng(t); zf=float(z); m=2e-6
    if zf<lo-m or zf>hi+m: return False
    if zf<lo+m or zf>hi-m: amb[0]+=1
    return True
def run(ys,depth):
    st={(Q5(0),ys):1}
    for n in range(1,depth+1):
        new={}
        for (t,z),m in st.items():
            for d in range(8):
                tp,zp=child(t,z,d)
                if alive(tp,zp): new[(tp,zp)]=new.get((tp,zp),0)+m
        st=new; c=sum(st.values())
        print(n,c,len(st),round(math.log(c)/(n*math.log(8)),4),"ambiguous so far",amb[0],flush=True)
ys=Q5(F(7756,52019),F(2116,260095)) if len(sys.argv)<2 else Q5(F(4912,52019),F(8208,260095))
run(ys,int(sys.argv[2]) if len(sys.argv)>2 else 9)
