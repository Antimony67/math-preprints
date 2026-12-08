#!/usr/bin/env python3
"""Recompute the finite Segal–Bargmann witness using exact rational arithmetic."""

from fractions import Fraction
from math import factorial


def weighted_pairing(left, right, precision):
    """Integral of left(z)*conjugate(right(z)) with real coefficients."""
    return sum(
        (coefficient * right.get(degree, 0) * factorial(degree) / precision**degree
         for degree, coefficient in left.items()),
        Fraction(0),
    )


def multiply(left, right):
    product = {}
    for i, a in left.items():
        for j, b in right.items():
            product[i + j] = product.get(i + j, Fraction(0)) + a * b
    return product


def verify():
    t = Fraction(13, 14)
    weights = (3, 8, -2, 7, 7, -5)
    g = {4*j: Fraction(weight, 4**j * factorial(2*j))
         for j, weight in enumerate(weights)}
    f = {degree: coefficient * t**degree for degree, coefficient in g.items()}
    square = multiply(g, g)
    A = weighted_pairing(f, g, Fraction(1))
    second = weighted_pairing(f, f, t)
    B = weighted_pairing(square, square, Fraction(2))
    expected_A = Fraction(788073485367739729924969644341, 21933131150205859020295634944)
    expected_B = Fraction(7773419935444835319481413, 18889465931478580854784)
    if A != second or A != expected_A or B != expected_B:
        raise ArithmeticError("the Gaussian moments do not match the printed fractions")
    lower = 27*t**2*(1-t)*A**2/(4*B)
    threshold = Fraction(13, 10)
    if not lower > threshold or not threshold**2 > Fraction(27, 16):
        raise ArithmeticError("the strict comparison failed")
    print("pairing = weighted second moment =", A)
    print("fourth moment =", B)
    print("lower bound for pairing ratio to the fourth power =", lower)
    print("excess over 13/10 =", lower - threshold)
    print("PASS")


if __name__ == "__main__":
    verify()
