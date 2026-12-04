"""Certify a varying-order octic ambiguity family by outward rational interval arithmetic."""

from dataclasses import dataclass
from fractions import Fraction

from check_cpe_cancellation_ambiguity import GRID, Interval


point = Interval.point
ZERO, ONE, TWO = map(point, (0, 1, 2))
SLOPE = Fraction("-0.90974")
CURVATURE = Fraction("0.118")
WIDTH = Fraction("0.000006")
CELLS = 1250


@dataclass(frozen=True)
class Jet:
    """Value, partial derivative in x, and derivative along x = predictor(c) + constant."""

    val: Interval
    dx: Interval = ZERO
    along: Interval = ZERO

    def __add__(self, other):
        return Jet(self.val + other.val, self.dx + other.dx, self.along + other.along)

    def __sub__(self, other):
        return Jet(self.val - other.val, self.dx - other.dx, self.along - other.along)

    def __mul__(self, other):
        return Jet(self.val * other.val, self.dx * other.val + self.val * other.dx,
                   self.along * other.val + self.val * other.along)

    def __truediv__(self, other):
        value = self.val / other.val
        return Jet(value, (self.dx - value * other.dx) / other.val,
                   (self.along - value * other.along) / other.val)

    def sqrt(self):
        value = self.val.sqrt()
        return Jet(value, self.dx / (TWO * value), self.along / (TWO * value))


def pencil(c, x):
    # These cancelled formulas agree with K and gap whenever delta is nonzero.
    wrap = (lambda z: Jet(point(z))) if isinstance(c, Jet) else point
    one, two, three, four, six = map(wrap, (1, 2, 3, 4, 6))

    def v(z):
        return z * (one - z) / two

    vc, vx = v(c), v(x)
    wc, wx = (two - c) * vc / three, (two - x) * vx / three
    j = three * (c + x) - two - c*c - c*x - x*x
    k = two * vc * vx / j
    gap = three * k * (one - c - x) / j
    n = (gap + (gap*gap + four*k).sqrt()) / two
    p = n - gap
    t, m = wc / k, wx / k
    prod, total = n * m, n + m
    root_sum = three - three*prod/total - x
    discr = root_sum*root_sum - four*six*prod*prod/(total*x)
    g = (root_sum - discr.sqrt()) / two
    q = (v(g) + prod) / total
    coeff = q * (m + t) - m*t
    y = two - three*q*m*t/coeff
    margins = (wx-wc, k, discr, coeff, c, one-c, x, one-x, g, one-g, y, one-y,
               q, p-q, one/two-p, t, m-t, n-m, c+n+t-p, x+n+m-p, g+n+m-q, y+m+t-q,
               x-g, c-x, y-c, (one/m-one/n) - (one/q-one/p))
    return v(y) - coeff, margins


def predictor(c):
    offset = c - Fraction(1, 2)
    return Fraction("0.45968535") + SLOPE * offset + CURVATURE * offset**2


def box(a, b):
    return Interval(point(a).low, point(b).high)


def certify(cells):
    left, right = Fraction("0.49"), Fraction("0.51")
    step = (right - left) / cells
    derivative_low = None
    for index in range(cells):
        a, b = left + index*step, left + (index+1)*step
        mid = (a+b)/2
        c = Jet(box(a, b), ZERO, ONE)
        tangent = box(SLOPE + 2*CURVATURE*(a-Fraction(1, 2)),
                      SLOPE + 2*CURVATURE*(b-Fraction(1, 2)))
        x = Jet(box(predictor(b) - WIDTH, predictor(a) + WIDTH), ONE, tangent)
        residual, margins = pencil(c, x)
        assert all(z.val.low > 0 for z in margins), (index, "physical inequalities")
        lower = Fraction(residual.dx.low, GRID)
        assert lower > 0, (index, "strict monotonicity")
        derivative_low = lower if derivative_low is None else min(lower, derivative_low)
        center, _ = pencil(point(mid), point(predictor(mid)))
        drift = Fraction(max(abs(residual.along.low), abs(residual.along.high)), GRID)
        deviation = Fraction(max(abs(center.low), abs(center.high)), GRID) + drift*step/2
        # Mean value along the centre line, then at fixed c on each side.
        assert deviation < WIDTH * lower, (index, "opposite signs", float(deviation), float(lower))
    return derivative_low


if __name__ == "__main__":
    lower = certify(CELLS)
    assert lower > Fraction(249, 100)
    print(f"All {CELLS} rational cells passed on 49/100 <= c <= 51/100.")
    print(f"Uniform lower bound on the x derivative: {lower}")
