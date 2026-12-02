"""Cross-check the new constructions, separately from their written proofs.

Run from the repository:
  uv run --with mpmath --with numpy python scripts/research/carpets/structural_checks.py
The six-map certificate is exact. Block inequalities are checked on finite rational
samples. Carpet examples use high precision and are NOT interval certificates.
"""
from fractions import Fraction as Q
from pathlib import Path
import json
import mpmath as mp
from gl import Carpet
from proof_checks import add_inactive
from certify_six import verify


def block_checks():
    cases = 0
    for n in range(2, 41):
        for eta in [Q(1), Q(1, 1000), Q(1, 10**12)]:
            eps = eta/(100*2**n)
            Y = [Q(j, n-1) for j in range(n)]
            Z = [Q(1, 2**(j+1)) for j in range(n)]
            for j in range(n):
                for k in range(j):
                    dx, dz = eps*(Y[j]-Y[k]), Z[j]-Z[k]
                    assert dz*dz <= dx*dx+dz*dz <= Q(101,100)**2*dz*dz
            # Rational parametrization of the unit circle; |angle| <= 2|u|.
            for u in [Q(0), eps/(400*n), -eps/(400*n), eps/(200*n), -eps/(200*n)]:
                co, si = (1-u*u)/(1+u*u), 2*u/(1+u*u)
                P = sorted(eps*co*y+si*z for y,z in zip(Y,Z))
                assert min(b-a for a,b in zip(P,P[1:])) > eps/(2*n)
                assert P[-1]-P[0] < 2*eps
                cases += 1
            # eta <= |sin| is a sufficient, stronger off-direction hypothesis.
            for co,si in [(Q(0),Q(1)), (Q(3,5),Q(4,5)), (Q(3,5),Q(-4,5))]:
                if eta > abs(si):
                    continue
                for j in range(n):
                    for k in range(j):
                        main = abs(si*(Z[j]-Z[k]))
                        actual = abs(eps*co*(Y[j]-Y[k])+si*(Z[j]-Z[k]))
                        assert Q(99,100)*main <= actual <= Q(101,100)*main
                cases += 1
    print(f'PASS: {cases} finite rational block cases, including both cancellation signs; not an all-scale proof', flush=True)


def sharp_construction(k, n0=1):
    mp.mp.dps = 80
    s = mp.log((1+mp.sqrt(5))/2)/2
    base = lambda t: -mp.log(mp.exp(-2*t)+mp.exp(-4*t))
    A, B = [mp.mpf(1)], [[mp.mpf(2),mp.mpf(4)]]
    points = []
    for i in range(1,k):
        p, radius = s*i/k, s/(4*k)
        slope = mp.diff(base,p)
        H = p*slope-base(p)
        gap = lambda t: slope*t-H-base(t)
        eta = min(mp.log(2)-H,gap(p-radius),gap(p+radius))/3
        a = mp.log(2)/(H+eta)
        # A small positive split, chosen far below the finite strict margins.
        split = min(mp.mpf('1e-4'),eta*mp.mpf('1e-3'))
        A.append(a)
        B.append([(slope-split)*a,(slope+split)*a])
        points.append(p)
    tau = s/(10*k)
    logs, scaled_tau = add_inactive(A,B,tau,n0)
    return logs, scaled_tau


def sharp_checks():
    rows=[]
    for k,n0 in [(k,1) for k in range(1,8)]+[(4,2)]:
        logs,tau=sharp_construction(k,n0)
        carpet=Carpet(logs,dps=70,logs=True)
        parts=carpet.partition()
        transitions=carpet.transitions()
        word=[p[2] for p in parts]
        expected=[0]
        for i in range(1,k):
            expected.extend([i,0])
        assert word==expected, (k,word)
        assert len(transitions)==4*k-2
        assert all(r['order']=='2' for r in transitions)
        assert abs(carpet.t_min-tau)<mp.mpf('1e-55')
        assert sum(carpet.a)<1
        assert all(sum(bs)<1 and all(0<b<a<1 for b in bs) for a,bs in zip(carpet.a,carpet.b))
        ends=[mp.mpf(0)]+[r['theta'] for r in transitions]+[mp.mpf(1)]
        for left,right in zip(ends,ends[1:]):
            theta=(left+right)/2
            assert abs(carpet.spectrum_piecewise(theta)-carpet.spectrum_direct(theta))<mp.mpf('1e-50')
        rows.append(dict(k=k,N=2*k+n0,word=word,transitions=len(transitions),
            log_parameters=[[mp.nstr(a,65),[mp.nstr(b,65) for b in bs]] for a,bs in logs]))
        print(f'PASS: k={k}, N={2*k+n0}, word={word}, {len(transitions)} second-order transitions; independent minimization agrees (70 digits)',flush=True)
    out=Path(__file__).resolve().parents[3]/'research/2026-11-15-structural'
    out.mkdir(parents=True,exist_ok=True)
    (out/'sharp-family-examples.json').write_text(json.dumps(dict(
        scope='High-precision cross-checks only. The all-k proof is in the structural note.',examples=rows),indent=2)+'\n')


if __name__=='__main__':
    assert verify()['sample_signs']==[1,-1,1,-1]
    print('PASS: exact rational six-map interval certificate',flush=True)
    block_checks()
    sharp_checks()
