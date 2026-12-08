"""Exact finite certificate for the vacuum--number Wigner-Husimi inequality.

Run with Python 3.8 or newer. The default tests n=2,...,11. Pass particular
indices as arguments to run a subset. Section 4 and Appendix A of the paper give the two analytical
tail estimates and the mathematical meaning of the positive margins.
"""
from bisect import bisect_left
from fractions import Fraction
from math import comb, factorial, isqrt
import sys


SCALE = 1 << 224
ANGLE_COUNT = 128
RADIAL_GRID = ((0, 4, 128), (4, 16, 64), (16, 40, 24), (40, 100, 8))


def ceil_div(a, b):
    return -((-a) // b)


def lower(x):
    return x.numerator * SCALE // x.denominator


def upper(x):
    return ceil_div(x.numerator * SCALE, x.denominator)


def mul_lower(a, b):
    return a * b // SCALE


def mul_upper(a, b):
    return ceil_div(a * b, SCALE)


def sqrt_bounds(x):
    lower_root = isqrt(x.numerator * SCALE**2 // x.denominator)
    return lower_root, lower_root + 1


def angular_cos_upper(index):
    # cos decreases on [0,pi], and 3.14 < pi. The Taylor tail after
    # degree 32 starts with a negative term and decreases in magnitude.
    x = Fraction(314 * index, 100 * ANGLE_COUNT)
    partial = sum((-1)**k * x**(2*k) / factorial(2*k) for k in range(17))
    return upper(partial)


COS_UP = [angular_cos_upper(j) for j in range(ANGLE_COUNT)]
if COS_UP != sorted(COS_UP, reverse=True):
    raise ArithmeticError("Angular upper bounds must be ordered.")
NEG_COS = [-value for value in COS_UP]
COS_PREFIX = [0]
for value in COS_UP:
    COS_PREFIX.append(COS_PREFIX[-1] + value)


def angular_upper(offset, slope):
    """Upper bound for the average of max(0, offset + slope*cos(theta))."""
    if offset >= slope:
        return offset
    if offset <= -slope:
        return 0
    count = bisect_left(NEG_COS, ceil_div(offset * SCALE, slope))
    numerator = count * offset * SCALE + slope * COS_PREFIX[count]
    return ceil_div(numerator, ANGLE_COUNT * SCALE)


def exp_bounds(step):
    # The maximum step is 1/8. These alternating sums enclose exp(-step).
    upper_sum = sum((-step)**k / factorial(k) for k in range(21))
    lower_sum = upper_sum - step**21 / factorial(21)
    return lower(lower_sum), upper(upper_sum)


def laguerre_lower(coefficients, left, width):
    # Exact coefficients of the polynomial at left + width*u, 0 <= u <= 1.
    shifted = [coefficients[-1]]
    for constant in reversed(coefficients[:-1]):
        middle = [left*shifted[k] + width*shifted[k-1]
                  for k in range(1, len(shifted))]
        shifted = [constant + left*shifted[0], *middle, width*shifted[-1]]
    return lower(shifted[0] + sum(min(value, 0) for value in shifted[1:]))


def radial_cells(n):
    coefficients = [Fraction((-1)**(k+n)*comb(n, k)*2**k, factorial(k))
                    for k in range(n+1)]
    cells = []
    density_lo = density_hi = SCALE
    for start, stop, denominator in RADIAL_GRID:
        width = Fraction(1, denominator)
        exp_lo, exp_hi = exp_bounds(width)
        for index in range(start*denominator, stop*denominator):
            left = Fraction(index, denominator)
            y_lo = sqrt_bounds((2*left)**n / factorial(n))[0]
            y_hi = sqrt_bounds((2*(left+width))**n / factorial(n))[1]
            diag_lo = laguerre_lower(coefficients, left, width)
            mass_lo = mul_lower(density_lo, SCALE-exp_hi)
            mass_hi = mul_upper(density_hi, SCALE-exp_lo)
            cells.append((y_lo, y_hi, diag_lo, mass_lo, mass_hi))
            density_lo = mul_lower(density_lo, exp_lo)
            density_hi = mul_upper(density_hi, exp_hi)
    return cells


def coherent_lower(u, y):
    if y == 0:
        return 0
    if y <= u:
        return y*y // (4*u)
    return y-u + u*u // (4*y)


def certify(n):
    if not 2 <= n <= 11:
        raise ValueError("The certificate accepts indices from 2 through 11.")
    fourth = 70*n**4 + 140*n**3 + 170*n*n + 100*n + 24
    # The bound on D_n^8 used in the large-u proof.
    if Fraction(22, 7)**4 * 3*fourth >= 4*6**4 * (Fraction(24, 25)*2**(n-1))**8:
        raise ArithmeticError("The analytic large-u bound failed.")
    cells = radial_cells(n)
    max_u = 2*sqrt_bounds(Fraction(60**n, factorial(n)))[1]
    stack = [(0, max_u)]
    leaf_count = 0
    weakest = None
    while stack:
        left, right = stack.pop()
        amplitude = 0
        negative = SCALE // 1024  # uniform analytic radial-tail allowance
        for y_lo, y_hi, diag_lo, mass_lo, mass_hi in cells:
            amplitude += mul_lower(mass_lo, coherent_lower(right, y_lo))
            offset = -mul_lower(left, left) - diag_lo
            slope = mul_upper(2*right, y_hi)
            negative += mul_upper(mass_hi, angular_upper(offset, slope))
        margin = (mul_lower(amplitude, amplitude)
                  + mul_lower(2*left, amplitude) - SCALE - 2*negative)
        if margin > 0:
            leaf_count += 1
            weakest = margin if weakest is None else min(weakest, margin)
            continue
        midpoint = (left + right) // 2
        if midpoint - left < SCALE // 2**26:
            raise ArithmeticError(f"Unresolved interval for n={n}: [{left}, {right}]/{SCALE}")
        stack.extend(((midpoint, right), (left, midpoint)))
    print(f"n={n:2d}  intervals={leaf_count:2d}  "
          f"certified margin >= {weakest*10**6//SCALE}/1000000", flush=True)


if __name__ == "__main__":
    for photon_index in (map(int, sys.argv[1:]) if sys.argv[1:] else range(2, 12)):
        certify(photon_index)
