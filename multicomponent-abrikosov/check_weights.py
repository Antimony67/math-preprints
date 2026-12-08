"""Exact flux-four test of the two Weyl weights; planar theta-series check."""
from fractions import Fraction
from math import exp, log, log1p, pi, sqrt


def sum_i(terms):
    """Sum integer multiples of i^phase, with integer real and imaginary parts."""
    bins = [0, 0, 0, 0]
    for phase, coefficient in terms:
        bins[phase % 4] += coefficient
    return bins[0] - bins[2], bins[1] - bins[3]


def check_weyl():
    # The unnormalized density operator is the sum of two real rank-one matrices.
    fields = ((1, 2, -1, 0), (2, 0, 1, 1))
    rho = [[sum(v[j]*v[k] for v in fields) for k in range(4)] for j in range(4)]
    weights_a, weights_b = {}, {}
    for a in range(4):
        for b in range(4):
            re, im = sum_i((a*j, rho[j][(j+b) % 4]) for j in range(4))
            weights_a[a, b] = re*re + im*im
            re, im = sum_i((a*(j-k), rho[j][k]*rho[(j+b) % 4][(k+b) % 4])
                           for j in range(4) for k in range(4))
            assert im == 0 and re >= 0
            weights_b[a, b] = re
    for (a, b), value in weights_b.items():
        assert sum_i((a*j-b*i, s) for (i, j), s in weights_a.items()) == (4*value, 0)
    tr = sum(rho[i][i] for i in range(4))
    assert weights_a[0, 0] == tr*tr and weights_a != weights_b
    assert weights_b[0, 0] == sum(x*x for row in rho for x in row)
    print("Integer Fourier duality at all 16 residues passed.")
    print("Normalized purity =", Fraction(weights_b[0, 0], tr*tr))


def theta(r, cutoff=12):
    c = 2*pi*r/sqrt(3)
    value = sum(exp(-c*(u*u + u*v + v*v))
                for u in range(-cutoff, cutoff+1) for v in range(-cutoff, cutoff+1))
    # q(u,v) >= (u²+v²)/2. Union bound on the two tails.
    a = c/2
    log_tail = (log(4) - a*(cutoff+1)**2 - log1p(-exp(-a*(2*cutoff+3)))
                + log1p(2*exp(-a)/(1-exp(-3*a))))
    return value, log_tail/log(10)


if __name__ == "__main__":
    check_weyl()
    for r in (1, 2, 3, 4):
        value, log_tail = theta(r)
        print(f"r={r} theta={value:.12f} ; log10 truncation bound {log_tail:.3f} (roundoff additional)")
