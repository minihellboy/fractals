"""Independent symbolic checks of the identities used in the two-map proof."""
import sympy as s

z, x, t = s.symbols('z x t', positive=True)
a, b, A, C, mu, nu = s.symbols('a b A C mu nu', positive=True)
h = lambda z: s.log(2*s.cosh(z))-z*s.tanh(z)
assert s.simplify(s.diff(h(z),z)+z/s.cosh(z)**2) == 0
logk = 2*x-2*s.log(s.cosh(s.exp(x)))
assert s.simplify(s.diff(logk,x,2)+2*s.exp(x)*s.tanh(s.exp(x))+
                  2*s.exp(2*x)/s.cosh(s.exp(x))**2) == 0
F = (mu/A-nu/C)*t-s.log(2*s.cosh(a*t))/A+s.log(2*s.cosh(b*t))/C
assert s.simplify(s.diff(F/t,t)-(h(a*t)/A-h(b*t)/C)/t**2) == 0
print('PASS: SymPy exact identities for entropy derivative, log-tail integrand curvature and (pressure difference / t) derivative')
