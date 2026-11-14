import numpy as np, sys
a=float(sys.argv[1]); M=int(sys.argv[2]); NMAX=int(sys.argv[3])
K=22; N=1<<K
u=np.arange(N+1)/N
T=np.zeros(N+1)
for j in range(80):
    x=(2.0**j*u)%1.0; T+=a**j*np.minimum(x,1-x)
# tilts of all zoomed columns of level <= M (from t=0 by t -> (t±1)/(2a))
tilts={0.0}
fr={0.0}
for m in range(M):
    fr={round((t+s)/(2*a),12) for t in fr for s in (1,-1)}; tilts|=fr
tilts=sorted(tilts)
def best(t,n):
    g=T+t*(u-0.5); B=1<<(K-n)
    G=g[:N].reshape(-1,B); lo=np.minimum(G.min(1),g[B::B]); hi=np.maximum(G.max(1),g[B::B])
    ev=np.concatenate([np.stack([lo,np.ones_like(lo)],1),np.stack([hi,-np.ones_like(hi)],1)])
    o=np.lexsort((-ev[:,1],ev[:,0])); return int(np.cumsum(ev[o,1]).max())
for n in range(4,NMAX+1):
    S=max(best(t,n) for t in tilts)
    print(n,S, round(np.log2(S)/n,4), flush=True)
