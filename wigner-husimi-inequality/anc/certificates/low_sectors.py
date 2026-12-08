"""Rational interval proof for the vacuum--n-photon Wigner--Husimi bound.
Covers n=2,...,7 and every real amplitude ratio. See Appendix A of the paper.
The certificate only uses standard-library integer and rational arithmetic.
"""
from bisect import bisect_right
from fractions import Fraction as Rat
from itertools import accumulate
from math import comb, factorial, isqrt, lcm

VALUE = 2**26
WEIGHT = 2**100
PANELS_PER_UNIT = 64
ANGLES = 128


def ceil(value):
    return -(-value.numerator // value.denominator)


def scaled_sqrt_lower(value):
    return isqrt((VALUE**2 * value.numerator) // value.denominator)


def poly_eval(coefficients, argument):
    result = 0
    for coefficient in reversed(coefficients):
        result = result*argument + coefficient
    return result


def bernstein_data(n):
    """Signed Laguerre coefficients; its Bernstein coefficients as polynomials in j."""
    a = [Rat((-1)**n*(-2)**m*comb(n,m), factorial(m)) for m in range(n+1)]
    rows = []
    for r in range(n+1):
        row = []
        for k in range(n+1):
            total = Rat(0)
            for m in range(k, min(n,k+r)+1):
                i = m-k
                total += a[m]*Rat(comb(m,i)*comb(r,i), PANELS_PER_UNIT**m*comb(n,i))
            row.append(total)
        rows.append(row)
    den = lcm(*(v.denominator for row in rows for v in row))
    return a, den, [[int(v*den) for v in row] for row in rows]


def radial_data(n, cutoff, end):
    a, den, rows = bernstein_data(n)
    h = Rat(1,PANELS_PER_UNIT)
    exp_lower = 1-h+h**2/2-h**3/6
    exp_upper = 1-h+h**2/2
    weight_lower = weight_upper = WEIGHT
    cells, tail_weight = [], {}
    upper_y = upper_abs_laguerre = 0
    for j in range(PANELS_PER_UNIT*end):
        values = [poly_eval(row,j) for row in rows]
        lo_laguerre = min(values)*VALUE // den
        lo_y = scaled_sqrt_lower((2*j*h)**n / factorial(n))
        hi_y = 1+scaled_sqrt_lower((2*(j+1)*h)**n / factorial(n))
        if j < PANELS_PER_UNIT*cutoff:
            upper_y = max(upper_y,hi_y)
            upper_abs_laguerre = max(upper_abs_laguerre,ceil(Rat(max(map(abs,values))*VALUE,den)))
        if j == PANELS_PER_UNIT*cutoff:
            tail_weight[cutoff] = Rat(weight_upper,WEIGHT)
        # Endpoint bounds for exp(-s) enclose the mass of this whole panel.
        weight_lower = weight_lower*exp_lower.numerator // exp_lower.denominator
        cells.append((weight_lower//PANELS_PER_UNIT,ceil(Rat(weight_upper,PANELS_PER_UNIT)),
                      lo_y,hi_y,lo_laguerre))
        weight_upper = ceil(Rat(weight_upper)*exp_upper)
    tail_weight[end] = Rat(weight_upper,WEIGHT)

    def tails(boundary):
        # exp(-boundary) times the sum of the (absolute) Taylor derivatives.
        y2 = Rat(2**n,factorial(n))*sum(Rat(factorial(n),factorial(n-k))*boundary**(n-k)
                                           for k in range(n+1))
        lag = sum(abs(sum(a[m]*Rat(factorial(m),factorial(m-k))*boundary**(m-k)
                          for m in range(k,n+1))) for k in range(n+1))
        return tail_weight[boundary]*y2, tail_weight[boundary]*lag
    return cells, upper_y, upper_abs_laguerre, tails(cutoff), tails(end)


def angle_bounds():
    # Upper endpoints of -cos(theta) on panels of [0,pi]. For the inner
    # endpoints, theta <= (22/7) j/ANGLES < 3.14 < pi. The degree-18
    # Taylor polynomial bounds cos from below at each of these arguments.
    upper = []
    for j in range(1,ANGLES):
        z=Rat(22*j,7*ANGLES)
        assert z < Rat(157,50)
        cosine_lower=sum((-1)**m*z**(2*m)/factorial(2*m) for m in range(10))
        upper.append(ceil(-VALUE*cosine_lower))
    upper.append(VALUE)
    assert upper == sorted(upper)
    return upper, [0]+list(accumulate(upper)), bisect_right(upper,0)


def positive_sum(base, multiplier, left, right, angles, prefixes):
    """Sum max(0,base+multiplier*angle) over a consecutive interval of panels."""
    if multiplier == 0:
        return max(0,base)*(right-left)
    first_positive = bisect_right(angles,(-base)//multiplier,left,right)
    return (right-first_positive)*base + multiplier*(prefixes[right]-prefixes[first_positive])


def certify(n):
    assert 2 <= n <= 7
    s0, end = 2*n+8, max(36,4*n+12)
    cells, y_max, lag_max, tail0, tail_end = radial_data(n,s0,end)
    cap = 1
    while (cap*VALUE)**2 < 2*cap*VALUE*y_max + lag_max*VALUE:
        cap *= 2
    assert cap*VALUE >= y_max
    assert (Rat(2**n)-tail0[0])/2 - 1 - 2*sum(tail0) > 0

    # At u<=1/64 use E|u+Y exp(i theta)|>=E Y. Bound the two
    # occurrences of pi in M_n^2 and the diagonal D_n by rational numbers.
    if n%2 == 0:
        m2lo = m2hi = Rat(2**n*factorial(n//2)**2, factorial(n))
    else:
        k = (n+1)//2
        factor = Rat(2**n*factorial(2*k)**2,4**(2*k)*factorial(k)**2*factorial(n))
        m2lo, m2hi = Rat(157,50)*factor, Rat(22,7)*factor
    poly = 70*n**4+140*n**3+170*n*n+100*n+24
    target = m2lo-Rat(4,64)-Rat(1,4096)
    assert m2hi < 4 and target > 0 and Rat(22,7)**4*poly/1728 < target**8

    angles, prefixes, split = angle_bounds()
    negative_tail = ceil(sum(tail_end)*WEIGHT*VALUE**3*ANGLES)
    left, stop = VALUE//64, cap*VALUE
    count, worst = 0, None
    while left < stop:
        right = min(stop,ceil(Rat(65*left,64)))
        mean_increment = 0
        neg = negative_tail
        for wl, wh, yl, yh, lag_lo in cells:
            if yl <= right:
                increment = yl**2 // (4*right)
            else:
                increment = yl-right+right**2//(4*yl)
            mean_increment += wl*increment
            base = -(left**2+lag_lo*VALUE)*VALUE
            left_part = positive_sum(base,2*left*yl,0,split,angles,prefixes)
            right_part = positive_sum(base,2*right*yh,split,ANGLES,angles,prefixes)
            neg += wh*(left_part+right_part)
        denominator = WEIGHT**2*VALUE**3*ANGLES
        numerator = (mean_increment**2*VALUE*ANGLES
                     +2*left*mean_increment*WEIGHT*VALUE*ANGLES-denominator-2*neg*WEIGHT)
        assert numerator > 0, (n,left,right)
        gap = Rat(numerator,denominator)
        worst = gap if worst is None else min(worst,gap)
        count += 1
        left = right  # closed panels share an endpoint
    return cap, count, (10**6*worst.numerator)//worst.denominator


if __name__ == "__main__":
    for n in range(2,8):
        cap, count, gap = certify(n)
        print(f"n={n}  cap={cap}  panels={count}  gap >= {gap}/1000000",flush=True)
