import numpy as np, sys
# bump psi(u)=exp(-1/(u(1-u))) on (0,1); Fourier transform by quadrature
u=np.linspace(1e-6,1-1e-6,200001); du=u[1]-u[0]
psi=np.exp(-1/(u*(1-u))); dpsi=np.gradient(psi,du)
L1=psi.sum()*du; L1d=np.abs(dpsi).sum()*du
def hat(xi): return abs((psi*np.exp(-2j*np.pi*xi*u)).sum()*du)
def bound(xi):   # rigorous-ish tail: |psi^(xi)| <= ||psi''''||_1/(2 pi xi)^4 ; use quadrature for moderate xi
    return hat(xi) if xi<400 else 0.0
h0=hat(0)
def check(a,b,kappa,J,tent=False):
    main=a**J/2*(h0-hat(2*b**J))
    other=0.0
    for j in range(0,J+60):
        if j==J: continue
        ks=[1] if not tent else range(1,400,2)
        for k in ks:
            ck=1.0 if not tent else 1.0/k**2   # relative to the first harmonic
            other+=a**j/2*ck*(bound(abs(k*b**j-b**J))+bound(k*b**j+b**J))
    M=1/(1-a)+2*kappa
    lip=(kappa*L1+M*L1d)/(2*np.pi*b**J)
    return main,other,lip,(main-other-lip)/L1
for (a,b) in [(0.95,1.1),(0.7,2.0),(0.6,1.8),(0.9,1.2)]:
    kappa=2*np.pi/(a*b-1)
    for J in range(5,400,5):
        m,o,l,eps=check(a,b,kappa,J)
        if eps>0:
            print(f"cosine a={a} b={b}: J={J} main={m:.3e} others={o:.3e} lipschitz={l:.3e} -> osc >= {eps:.3e}"); break
    else: print("cosine",a,b,"no J found up to 400")
