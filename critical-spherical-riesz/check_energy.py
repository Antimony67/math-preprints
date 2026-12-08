"""Independent floating-point checks, using ordered pairs on the unit sphere."""
from math import exp, expm1, fsum, gamma, log, pi, sqrt

EULER = 0.577215664901532860606512090082402431


def integrate(f, a, b, tol=1e-13):
    """Adaptive Simpson quadrature on a finite interval."""
    def step(x, y, fa, fm, fb, old, eps, depth):
        m = (x+y)/2
        l, r = f((x+m)/2), f((y+m)/2)
        left = (m-x)*(fa+4*l+fm)/6
        right = (y-m)*(fm+4*r+fb)/6
        correction = left+right-old
        if depth == 0 or abs(correction) <= 15*eps:
            return left+right+correction/15
        return (step(x,m,fa,l,fm,left,eps/2,depth-1)
                + step(m,y,fm,r,fb,right,eps/2,depth-1))
    fa, fm, fb = f(a), f((a+b)/2), f(b)
    return step(a,b,fa,fm,fb,(b-a)*(fa+4*fm+fb)/6,tol,25)


def critical_constant():
    # Poisson self-duality converts the small-t part into a sum of E1's.
    z0 = 2*pi/sqrt(3)
    multiplicity = {}
    for i in range(-8,9):
        for j in range(-8,9):
            k = i*i+i*j+j*j
            if k: multiplicity[k] = 1+multiplicity.get(k,0)
    terms = []
    for k, n in multiplicity.items():
        z = z0*k
        # E1(z)=exp(-z)*integral_0^infty exp(-v)/(z+v)dv.
        integral = integrate(lambda v: exp(-v)/(z+v),0,45,1e-12) if z<48 else 0
        terms.append(n*exp(-z)*(1/z+integral))
    theta_constant = (EULER-1+fsum(terms))/4
    closed = 0.75*log(2*pi)+EULER/2-0.25*log(3)-1.5*log(gamma(1/3))
    assert abs(theta_constant-closed)<2e-12
    print('Critical coefficient, independent lattice sum / closed form',
          f'{theta_constant:.13f}', f'{closed:.13f}')


def finite_identity(name, points):
    n = len(points)
    rates = [n*sum((a-b)**2 for a,b in zip(x,y))/4
             for i,x in enumerate(points) for j,y in enumerate(points) if i!=j]
    e = sum(n/(4*r) for r in rates)
    def integrand(t):
        if t==0: return 0.0
        return 1+fsum(exp(-r*t) for r in rates)/n+expm1(-n*t)/t
    j = integrate(integrand,0,1) + sum(exp(-r)/r for r in rates)/n
    e1n = exp(-n)*integrate(lambda v:exp(-v)/(n+v),0,45)
    expected = 4*e/n**2 - log(n)-EULER+1-e1n
    assert abs(j-expected) < 2e-12
    print(name, 'N =', n, 'ordered energy =', e, 'J =', f'{j:.12f}')


if __name__=='__main__':
    critical_constant()
    finite_identity('antipodal',[(1,0,0),(-1,0,0)])
    finite_identity('tetrahedron',
                    [tuple(x/sqrt(3) for x in v)
                     for v in [(1,1,1),(-1,-1,1),(-1,1,-1),(1,-1,-1)]])
    finite_identity('octahedron',
                    [tuple(sign if i==j else 0 for i in range(3))
                     for j in range(3) for sign in (1,-1)])
