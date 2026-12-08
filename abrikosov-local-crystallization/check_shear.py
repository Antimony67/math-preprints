"""Independent numerical check of the shear competitors, not of the unknown square minimum."""
from decimal import Decimal as D, localcontext


def pell_pairs(count):
    p, q = 1, 0
    for _ in range(count):
        p, q = 2*p + 3*q, p + 2*q
        assert p*p - 3*q*q == 1
        yield p, q


def lattice_sum(stretch, pi, b, cutoff=12):
    total = D(0)
    curvature = D(0)
    for j in range(-cutoff, cutoff+1):
        for k in range(-cutoff, cutoff+1):
            x2 = (D(j) + D(k)/2)**2/b
            y2 = b*k*k
            total += (-pi*(stretch*x2 + y2/stretch)).exp()
            q = pi*(x2+y2)
            curvature += 2*q*(q-2)*(-q).exp()
    return total, curvature


def check():
    with localcontext() as ctx:
        ctx.prec = 65
        pi = D('3.141592653589793238462643383279502884197169399375105820974944592307816')
        b = D(3).sqrt()/2
        reference, curvature = lattice_sum(D(1), pi, b)
        print('Pell square supercells; numerical trial values, cut off at 12.')
        print('       p        q       flux       flux^2 times trial excess')
        errors = []
        for p, q in pell_pairs(6):
            # stretch is exp(2s), so horizontal and vertical periods become equal.
            stretch = D(3).sqrt()*q/p
            flux = 2*p*q
            trial, _ = lattice_sum(stretch, pi, b)
            value = flux**2 * (trial-reference)
            assert value > 0
            errors.append(abs(value-curvature/24))
            print(f'{p:8d} {q:8d} {flux:10d}       {value:.12f}')
        assert all(y < x for x, y in zip(errors, errors[1:]))
        print(f'Limit for this trial family = {curvature/24:.12f}')


if __name__ == '__main__':
    check()
