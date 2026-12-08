"""Exact checks of the two fourth-order coefficient identities, with a lattice diagnostic."""
from fractions import Fraction
from math import comb, exp, factorial, pi, sqrt


def check_jet():
    # Each key is the product of the two Taylor coefficients indicated by its indices.
    coefficient = {}
    for j in range(5):
        key = tuple(sorted((j, 4-j)))
        coefficient[key] = coefficient.get(key, 0) + 12*(-1)**j
    hirota = {(0, 4): factorial(4), (1, 3): -4*factorial(3), (2, 2): 3*factorial(2)**2}
    assert hirota == coefficient


def check_laguerre():
    # With u=2*pi*s^2 and x=2*pi*|frequency|^2, extract u^4 in
    # exp(u)*sum_j (-x*u)^j/(j!)^2. Compare as polynomials in x.
    product = [Fraction((-1)**j, factorial(4-j)*factorial(j)**2) for j in range(5)]
    target = [Fraction((-1)**j*comb(4,j), factorial(j)*factorial(4)) for j in range(5)]
    assert product == target and Fraction(144, factorial(4)) == 6


def moment(lattice, cutoff=8):
    total = 0.0
    for u in range(-cutoff, cutoff+1):
        for v in range(-cutoff, cutoff+1):
            norm2 = (2/sqrt(3))*(u*u+u*v+v*v) if lattice == 'triangular' else u*u+v*v
            x = 2*pi*norm2
            l4 = sum((-1)**j*comb(4,j)*x**j/factorial(j) for j in range(5))
            total += l4*exp(-pi*norm2)
    return total


if __name__ == '__main__':
    check_jet()
    check_laguerre()
    print('PASS: both polynomial identities checked exactly.')
    for lattice in ('triangular', 'square'):
        print(lattice, 'Gaussian-Laguerre sum (floating point)', moment(lattice))
