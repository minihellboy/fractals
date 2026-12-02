"""High-precision cross-checks of the written proof; not an interval certificate.

Run: uv run --with mpmath --with numpy python scripts/research/carpets/proof_checks.py
"""
import json
from pathlib import Path
import mpmath as mp
from gl import Carpet
from transition_bounds import derivative_numerator, validate


def construction(k, extra_map=False, perturb='0'):
    """The all-k construction in the proof, with the inactive-column equations enforced."""
    mp.mp.dps = 80
    eps = mp.mpf(perturb)
    p = [mp.mpf(j + 1) / (4 * (k + 1)) for j in range(k)]
    tau = p[0] / 2
    A = [mp.log(2) / (1 - x*x) for x in p]
    B = [[(2*(1-x)-eps)*a, (2*(1-x)+eps)*a] for x, a in zip(p, A)]
    return add_inactive(A, B, tau, 2 if extra_map else 1)


def add_inactive(A, B, tau, n0):
    A, B = list(A), [list(bs) for bs in B]
    S = [sum(mp.exp(-b*tau) for b in bs) for bs in B]
    d = mp.mpf(4)
    while True:
        W = sum(mp.exp(-a*d) for a in A)
        V = sum(mp.exp(-a*d)*s for a, s in zip(A, S))
        if W < mp.mpf('.5') and V < 1:
            A0 = -mp.log1p(-W) / d
            z = (1-V)/(1-W)
            B0 = (mp.log(n0)-mp.log(z))/tau
            if B0 > A0:
                break
        d *= 2
    A.append(A0)
    B.append([B0]*n0)
    c = max([d] + [mp.log(len(bs))/min(bs) for bs in B]) + 1
    logs = [(-c*a, [-c*b for b in bs]) for a, bs in zip(A, B)]
    return logs, tau/c


def two_crossing_construction(n=5):
    mp.mp.dps = 80
    s = mp.log((1+mp.sqrt(5))/2)/2
    p, q = s/3, 2*s/3
    psi = lambda t: -mp.log(mp.exp(-2*t)+mp.exp(-4*t))
    slope = mp.diff(psi,p)
    entropy = p*slope-psi(p)
    tangent = lambda t: slope*t-entropy
    eta = min(mp.log(2)-entropy, tangent(q)-psi(q))/2
    a2 = mp.log(2)/(entropy+eta)
    eps = mp.mpf('.001')
    return add_inactive([mp.mpf(1),a2], [[mp.mpf(2),mp.mpf(4)],
        [(slope-eps)*a2,(slope+eps)*a2]],p/10,n-4)


def main():
    validate()
    mp.mp.dps = 80
    # Differentiate independently of gl.py and compare with the exact merged numerator.
    for A, B, C, D in [(1,[2,3],2,[4,6]), (3,[4,5,5],2,[3,7]), (1,[2,2],1,[2])]:
        terms = derivative_numerator(A,B,C,D)
        fun = lambda t: -mp.log(sum(mp.exp(-b*t) for b in B))/A + mp.log(sum(mp.exp(-d*t) for d in D))/C
        for t in map(mp.mpf, ['-2','0','.17','1','5']):
            num = sum(mp.mpf(v.numerator)/v.denominator * mp.exp(-mp.mpf(r.numerator)/r.denominator*t) for r,v in terms.items())
            den = A*C*sum(mp.exp(-b*t) for b in B)*sum(mp.exp(-d*t) for d in D)
            assert abs(mp.diff(fun,t)-num/den) < mp.mpf('1e-65')
    print('PASS: pressure derivative identity, repeated rates and constant nonzero differences (80 digits)')
    entropy = lambda z: mp.log1p(mp.exp(-2*z)) + 2*z*mp.exp(-2*z)/(1+mp.exp(-2*z))
    for a,b in [(1,2),(2,3),(1,10)]:
        vals=[mp.log(entropy(a*mp.mpf(t)))-mp.log(entropy(b*mp.mpf(t)))
              for t in ['.001','.01','.1','1','10','100']]
        assert all(u<v for u,v in zip(vals,vals[1:]))
    print('PASS: binary entropy ratio has the predicted monotonicity in cross-checks')
    examples = []
    for n in range(3,18):
        k = (n-1)//2
        for perturb in ['0', '.01']:
            logs, tau = construction(k, n%2==0, perturb)
            carpet = Carpet(logs, dps=70, logs=True)
            rows = carpet.transitions()
            assert carpet.nmaps == n
            assert abs(carpet.t_min-tau) < mp.mpf('1e-55')
            assert len(carpet.partition()) == k
            expected = k if perturb == '0' else 2*k
            order = '1' if perturb == '0' else '2'
            assert len(rows) == expected and all(r['order']==order for r in rows)
            assert sum(carpet.a) < 1
            assert all(sum(bs)<1 and all(0<b<a<1 for b in bs) for a,bs in zip(carpet.a,carpet.b))
            # Compare the piecewise formula against independent convex minimization
            # in every interval between transition parameters, including narrow ones.
            endpoints = [mp.mpf(0)] + [r['theta'] for r in rows] + [mp.mpf(1)]
            for left, right in zip(endpoints, endpoints[1:]):
                theta = (left+right)/2
                assert abs(carpet.spectrum_piecewise(theta)-carpet.spectrum_direct(theta)) < mp.mpf('1e-50')
            examples.append(dict(N=n,perturbation=perturb,parts=k,transitions=len(rows),order=order,
                log_parameters=[(mp.nstr(a,65),[mp.nstr(b,65) for b in bs]) for a,bs in logs]))
            print(f'PASS: N={n}, perturb={perturb}, {k} active pieces, {len(rows)} transitions of order {order}; direct minimization agrees', flush=True)
    for n in [5,6]:
        logs,tau=two_crossing_construction(n)
        carpet=Carpet(logs,dps=70,logs=True)
        rows=carpet.transitions()
        assert carpet.nmaps==n and len(carpet.partition())==3 and len(rows)==6
        assert all(r['order']=='2' for r in rows)
        assert abs(carpet.t_min-tau)<mp.mpf('1e-55')
        assert sum(carpet.a)<1
        assert all(sum(bs)<1 and all(0<b<a<1 for b in bs) for a,bs in zip(carpet.a,carpet.b))
        endpoints=[mp.mpf(0)]+[r['theta'] for r in rows]+[mp.mpf(1)]
        for left,right in zip(endpoints,endpoints[1:]):
            t=(left+right)/2
            assert abs(carpet.spectrum_piecewise(t)-carpet.spectrum_direct(t))<mp.mpf('1e-50')
        examples.append(dict(N=n,kind='two-crossing construction',parts=3,transitions=6,order='2',
            log_parameters=[(mp.nstr(a,65),[mp.nstr(b,65) for b in bs]) for a,bs in logs]))
        print(f'PASS: N={n}, two-crossing construction, 6 second-order transitions; independent minimization agrees',flush=True)
    path=Path(__file__).resolve().parents[3]/'research/2026-11-15-contributions/construction-examples.json'
    path.write_text(json.dumps(dict(status='high-precision cross-check; not an interval certificate',examples=examples),indent=2)+'\n')


if __name__ == '__main__':
    main()
