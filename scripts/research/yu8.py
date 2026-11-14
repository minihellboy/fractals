import numpy as np, sys
b=8; a=(5**0.5+1)/16
K=8; N=b**K
u=np.arange(N+1,dtype=np.float64)/N
T=np.zeros(N+1)
for j in range(40):
    x=(float(b)**j*u)%1.0; T+=a**j*np.minimum(x,1-x)
def best(t,n,ret=False):
    g=T+t*(u-0.5); B=b**(K-n)
    G=g[:N].reshape(-1,B); lo=np.minimum(G.min(1),g[B::B]); hi=np.maximum(G.max(1),g[B::B])
    ev=np.concatenate([np.stack([lo,np.ones_like(lo)],1),np.stack([hi,-np.ones_like(hi)],1)])
    o=np.lexsort((-ev[:,1],ev[:,0])); c=np.cumsum(ev[o,1]); i=c.argmax()
    return (int(c[i]), ev[o][i,0]) if ret else int(c[i])
tilts={0.0}; fr={0.0}
for m in range(3):
    fr={round((t+s)/(a*b),12) for t in fr for s in (1,-1)}; tilts|=fr
print("level-set (tilt 0) counts and fattest over",len(tilts),"tilts")
for n in range(1,6):
    c0,z0=best(0.0,n,True); S=max(best(t,n) for t in tilts)
    print(n, "tilt0:",c0, "dim est", round(np.log(c0)/(n*np.log(8)),4), "z=",round(z0,6), "| fattest:",S, round(np.log(S)/(n*np.log(8)),4))
