"""Reproduce the rational sign and feasibility certificate for the T=2 collision."""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


GRID = 10**16


def ceildiv(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    """Closed enclosure; stored integers are in units of 1/GRID."""

    low: int
    high: int

    @classmethod
    def point(cls, q):
        q = Fraction(q) * GRID
        return cls(q.numerator // q.denominator, ceildiv(q.numerator, q.denominator))

    def __add__(self, other):
        return Interval(self.low + other.low, self.high + other.high)

    def __sub__(self, other):
        return Interval(self.low - other.high, self.high - other.low)

    def __mul__(self, other):
        corners = [a * b for a in (self.low, self.high) for b in (other.low, other.high)]
        return Interval(min(corners) // GRID, ceildiv(max(corners), GRID))

    def __truediv__(self, other):
        assert other.low > 0 or other.high < 0
        lo, hi = self.low, self.high
        dlo, dhi = other.low, other.high
        if dhi < 0:
            lo, hi, dlo, dhi = -hi, -lo, -dhi, -dlo
        # With positive denominators the extremal endpoint is fixed by
        # the numerator's sign. Round the exact integer ratio outwards.
        return Interval(lo * GRID // (dhi if lo >= 0 else dlo),
                        ceildiv(hi * GRID, dlo if hi >= 0 else dhi))

    def sqrt(self):
        assert self.low >= 0
        lo, hi = isqrt(self.low * GRID), isqrt(self.high * GRID)
        return Interval(lo, hi + (hi * hi < self.high * GRID))

    def intersect(self, other):
        lo, hi = max(self.low, other.low), min(self.high, other.high)
        assert lo <= hi
        return Interval(lo, hi)

    def strictly_inside(self, low, high):
        return Fraction(low) < Fraction(self.low, GRID) <= Fraction(self.high, GRID) < Fraction(high)

    def decimal(self):
        return f"[{self.low / GRID:.13g}, {self.high / GRID:.13g}]"


def construction(x, first_order=Fraction(1, 12)):
    one, two, three, four, six = map(Interval.point, (1, 2, 3, 4, 6))

    def v(a):
        return a * (one - a) / two

    first_v = first_order * (1-first_order) / 2
    va = Interval.point(first_v)
    wa = Interval.point((2-first_order) * first_v / 3)
    vx = v(x)
    wx = (two - x) * vx / three
    delta = wa - wx
    # Cancel x-a symbolically before enclosing the two quotients.
    a = Interval.point(first_order)
    denom = three*(a+x) - two - a*a - a*x - x*x
    mass = (two*va*vx / denom).intersect((wa*vx-wx*va) / delta)
    gap = (three*mass*(one-a-x) / denom).intersect(mass*(vx-va) / delta)
    n = (gap + (gap * gap + four * mass).sqrt()) / two
    p = n - gap
    t, m = wa / mass, wx / mass
    prod, total = n * m, n + m
    root_sum = three - three * prod / total - x
    root_prod = six * (prod * prod) / (total * x)
    discr = root_sum * root_sum - four * root_prod
    g = (root_sum - discr.sqrt()) / two
    q = (v(g) + prod) / total
    coefficient = q * (m + t) - m * t
    y = two - three * (q * m * t) / coefficient
    residual = v(y) - coefficient
    assert delta.low > 0 or delta.high < 0
    assert min(mass.low, total.low, discr.low, coefficient.low) > 0
    return dict(p=p, q=q, n=n, m=m, t=t, g=g, y=y, residual=residual)


def main():
    left = Interval.point(Fraction("0.88623216"))
    right = Interval.point(Fraction("0.88623220"))
    whole = construction(Interval(left.low, right.high))
    fl, fr = construction(left)["residual"], construction(right)["residual"]
    assert fl.strictly_inside("-0.0000006550", "-0.0000006549")
    assert fr.strictly_inside("0.0000008656", "0.0000008657")
    limits = dict(p=("0.2190", "0.2191"), q=("0.1747", "0.1748"),
                  n=("0.4137", "0.4138"), m=("0.2065", "0.2066"),
                  t=("0.2692", "0.2693"), g=("0.0482", "0.0483"),
                  y=("0.9414", "0.9416"))
    for key, bounds in limits.items():
        assert whole[key].strictly_inside(*bounds)
        print(f"{key} in {whole[key].decimal()}")
    p, q, n, m, t = (whole[key] for key in ("p", "q", "n", "m", "t"))
    positive = (t - m) / (q + m)
    negative_pole = (p + t) / (p + n)
    hidden = (n * negative_pole - q * positive) / (negative_pole + positive)
    crossed_v = q * (n + hidden) - n * hidden
    assert crossed_v.high < 0
    weight_a = (p + t) * (n - t)
    weight_b = (q + t) * (t - m)
    weight_u = (p + m) * (n - t)
    weight_v = (q + n) * (t - m)
    assert weight_a.strictly_inside("0", "0.071")
    assert weight_b.strictly_inside("0", "0.028")
    assert Fraction(weight_u.low, GRID) > Fraction("0.061") and weight_v.low > 0
    print(f"Residual at endpoints: {fl.decimal()}, {fr.decimal()}")
    print(f"Crossed candidate coefficient v in {crossed_v.decimal()}")


if __name__ == "__main__":
    main()
