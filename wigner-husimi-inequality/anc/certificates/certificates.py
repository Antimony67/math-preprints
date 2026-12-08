"""Exact rational checks appearing in the Wigner--Husimi manuscript.
Run with Python 3.9 or later. Only the standard library is used.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm


def rice_gap(n):
    """The coefficient difference after division by 2**n, with pi/2 >= 157/100."""
    def b(k):
        return Q((2*k + 1)*comb(2*k, k), 4**k)
    return sum(
        comb(n, k)*(Q(157, 100)*b(k)*b(n-k) - Q(1, 2**k*factorial(k+2)))
        for k in range(n+1)
    ) / 2**n - (n+1)


def ceil_rational(x):
    return -(-x.numerator // x.denominator)


def laguerre_norm_upper(n, steps_per_unit=128, end=24):
    """Upper bound for integral from 0 to infinity of exp(-t)*abs(L_n(2t))."""
    D = steps_per_unit
    coefficients = [Q((-2)**m*comb(n,m), factorial(m)) for m in range(n+1)]
    # beta_{j,r} is a polynomial in the panel index j. Store its coefficients
    # in ascending order for fast, exact evaluation by Horner's rule.
    basis = []
    for r in range(n+1):
        polynomial = []
        for k in range(n+1):
            coefficient = Q(0)
            for m in range(k, min(n,k+r)+1):
                i = m-k
                coefficient += coefficients[m]*Q(comb(m,i)*comb(r,i), D**m*comb(n,i))
            polynomial.append(coefficient)
        basis.append(polynomial)
    common_den = lcm(*(c.denominator for row in basis for c in row))
    integer_basis = [[int(c*common_den) for c in row] for row in basis]
    step_weight = 1 / (1 + Q(1,D) + Q(1,2*D**2))
    grid = 10**32
    weight = Q(1)
    total = Q(0)
    for j in range(end*D):
        absolute_sum = 0
        for row in integer_basis:
            value = 0
            for c in reversed(row):
                value = value*j+c
            absolute_sum += abs(value)
        total += weight*Q(absolute_sum, common_den*D*(n+1))
        weight = Q(ceil_rational(weight*step_weight*grid),grid)
    # Taylor expansion about end, and integral exp(-u)*u**i = i!.
    tail = sum(abs(sum(coefficients[m]*Q(factorial(m),factorial(m-i))*end**(m-i)
                       for m in range(i,n+1))) for i in range(n+1))
    return total+weight*tail


def verify():
    gaps = [rice_gap(n) for n in range(20)]
    assert min(gaps) > Q(1,64)
    print("Smallest Rice gap:", min(gaps), "at n =", gaps.index(min(gaps)))
    lower_pi = Q(157,50)
    husimi = [Q(128,35), Q(315,256)*lower_pi, Q(256,63), Q(693,512)*lower_pi]
    reference = [2884773,3028601,3164902,3294563]
    for n, m_squared_lower, published in zip(range(8,12), husimi, reference):
        upper = laguerre_norm_upper(n)
        actual = ceil_rational(10**6*upper)
        assert actual == published and Q(actual,10**6) < Q(79,100)*m_squared_lower
        print(f"n={n}: ceil(10^6 U)={actual},  U < 0.79 M^2")
    # Bound exp(5/2) above by summing through degree 12 and bounding the
    # positive Taylor tail by a geometric series. The lower bound uses degree 7.
    h = Q(5,2)
    short = sum(h**k/factorial(k) for k in range(8))
    long = sum(h**k/factorial(k) for k in range(13))
    upper_exp = long+h**13/factorial(13)/(1-h/14)
    assert 12 < short and upper_exp < Q(1219,100)
    assert sum(h**k/factorial(k) for k in range(5))/upper_exp > Q(89,100)


if __name__ == "__main__":
    verify()
