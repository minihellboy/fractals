import numpy as np, mpmath as mp, sys
mp.mp.dps=30
f=lambda x: x**6+x**5+x**4-x**3-x**2-x-1
a=float(mp.findroot(f,1.086)/2)
# Takagi on a fine grid, for ranges of g_t = T + t(u-1/2)
N=1<<18
u=np.arange(N+1)/N
T=np.zeros(N+1)
for j in range(60):
    x=(2.0**j*u)%1.0; T+=a**j*np.minimum(x,1-x)
c=1/16+a/8+a**2/4+a**3/2; ys=c/(1-a**7)
def rng(t):
    g=T+t*(u-0.5); return g.min(), g.max()
cache={}
def alive(t,z,eps=1e-9):
    key=round(t,9)
    if key not in cache: cache[key]=rng(t)
    lo,hi=cache[key]; return lo-eps<=z<=hi+eps
def run(t0,z0,depth):
    states={(round(t0,10),round(z0,10)):1}
    out=[]
    for n in range(depth):
        new={}
        for (t,z),m in states.items():
            for (t1,z1) in (((t+1)/(2*a),(z-(1-t)/4)/a),((t-1)/(2*a),(z-(1+t)/4)/a)):
                if alive(t1,z1):
                    k=(round(t1,10),round(z1,10)); new[k]=new.get(k,0)+m
        states=new
        out.append((n+1,sum(states.values()),len(states)))
    return out,states
o,st=run(0.0,ys,int(sys.argv[1]) if len(sys.argv)>1 else 28)
print("a=",a,"y*=",ys)
for n,cnt,ns in o: print(n,cnt,ns, (np.log2(cnt)/n if cnt>0 else 0))
