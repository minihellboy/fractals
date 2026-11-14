import numpy as np, sys, math, time
# Lehmer: x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1
c=[1,1,0,-1,-1,-1,-1,-1,0,1,1]  # coefficients from x^10 down to x^0
d=10
low=np.array(c[::-1][:d],dtype=np.int64)  # a_0..a_9 ; x^10 = -(a_0 + a_1 x + ... + a_9 x^9)
beta=max(abs(r) for r in np.roots(c))
NMAX=int(sys.argv[1])
# Y_{n+1} = beta*Y_n + eps ; vectors in basis 1,x,..,x^9
Y=np.zeros((1,d),dtype=np.int64); W=np.array([1.0])
H=[0.0]
t0=time.time()
for n in range(1,NMAX+1):
    top=Y[:,d-1].copy()
    Z=np.zeros_like(Y); Z[:,1:]=Y[:,:-1]; Z-=np.outer(top,low)   # multiply by beta
    A=Z.copy(); A[:,0]+=1; B=Z; B[:,0]-=1
    V=np.concatenate([A,B]); P=np.concatenate([W,W])/2
    # merge equal vectors
    V2,inv=np.unique(V,axis=0,return_inverse=True)
    P2=np.bincount(inv.ravel(),weights=P)
    Y,W=V2,P2
    Hn=-(W*np.log(W)).sum(); H.append(Hn)
    print(n,len(W),round(Hn,6),round(Hn-H[-2],6),round(Hn/n,6),f"{time.time()-t0:.0f}s",flush=True)
    if len(W)>3e7: break
print("log beta =",math.log(beta))
