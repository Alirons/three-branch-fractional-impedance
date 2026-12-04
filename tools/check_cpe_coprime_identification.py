"""Exact full-degree GL example with a double negative pole, over Q(sqrt(97))."""

from itertools import combinations

import sympy as sp


def main():
    z = sp.symbols("z")
    radical = sp.sqrt(97)

    def poly(expr):
        return sp.Poly(expr, z, extension=radical)

    def cubic(order, shift):
        v = order * (1 - order) / 2
        w = (2 - order) * v / 3
        return poly(z**3 + (shift - order) * z**2 - v * z - w)

    a = (radical - 9) / 2
    p = (1 + a) / 4
    h = (11 * a - 1) / 4
    assert sp.Rational(2, 5) < a < sp.Rational(1, 2) and h > 0
    A = cubic(a, h)
    B = cubic(sp.Rational(1, 2), sp.Rational(7, 4))
    D = cubic(sp.Rational(1, 3), 0)
    assert A == poly((z - p) * (z + a)**2)
    assert B == poly((z - sp.Rational(1, 4)) * (z**2 + 3*z/2 + sp.Rational(1, 4)))
    assert D.discriminant() < 0
    assert all(left.gcd(right).is_one for left, right in combinations([A, B, D], 2))
    weights = (2, 3, 5)
    Q = A * B * D
    N = weights[0]*B*D + weights[1]*A*D + weights[2]*A*B
    assert Q.degree() == 9 and N.gcd(Q).is_one
    assert Q.gcd(Q.diff()) == poly(z + a)
    assert Q.sqf_part().degree() == 8

    # Recover the branch carrying the repeated pole from the two Laurent coefficients
    # of the full normalized record. The other two branches are regular at this point.
    repeated = Q.gcd(Q.diff())
    r = -repeated.nth(0)
    cofactor = Q.exquo(poly((z - r)**2))
    q0 = cofactor.eval(r)
    c2 = sp.cancel(N.eval(r) / q0, extension=radical)
    c1 = sp.cancel((N.diff().eval(r) * q0 - N.eval(r) * cofactor.diff().eval(r)) / q0**2,
                   extension=radical)
    recovered_p = sp.cancel(r + c2 / c1, extension=radical)
    assert sp.simplify(recovered_p - p) == 0
    recovered_weight = sp.simplify(c2 * (r - recovered_p))
    recovered_A = poly((z - recovered_p) * (z - r)**2)
    assert recovered_weight == weights[0] and recovered_A == A

    # After removing the recovered term, this example has precisely one factor
    # irreducible of degree three over the exact coefficient field. It has zero shift.
    pair_den = Q.exquo(recovered_A)
    pair_num = (N - recovered_weight*pair_den).exquo(recovered_A)
    cubics = [factor for factor, _ in pair_den.factor_list()[1] if factor.degree() == 3]
    assert len(cubics) == 1
    recovered_D = cubics[0]
    recovered_B = pair_den.exquo(recovered_D)

    def weight_at(den):
        other = pair_den.exquo(den)
        remainder = (pair_num * other.invert(den)).rem(den)
        assert remainder.degree() == 0
        return remainder.nth(0)

    def parameters(den, weight):
        v, w = -den.nth(1), -den.nth(0)
        order = sp.cancel(2 - 3*w/v, extension=radical)
        shift = sp.cancel(den.nth(2) + order, extension=radical)
        assert cubic(order, shift) == den
        return tuple(map(sp.simplify, (order, shift, weight)))

    assert parameters(recovered_A, recovered_weight) == (a, h, 2)
    assert parameters(recovered_B, weight_at(recovered_B)) == (sp.Rational(1, 2), sp.Rational(7, 4), 3)
    assert parameters(recovered_D, weight_at(recovered_D)) == (sp.Rational(1, 3), 0, 5)
    print("Three physical, pairwise coprime cubics; reduced degree 9, eight distinct poles.")
    print("All three exponents, shifts and weights recovered exactly from the normalized record.")


if __name__ == "__main__":
    main()
