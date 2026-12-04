"""Exact interval, pole, and counting checks for the degree-eight GL ambiguity."""

from fractions import Fraction as Q
from itertools import combinations, permutations

from check_cpe_cancellation_ambiguity import Interval, construction


def check_double_pole():
    # For order 1/2 the repeated negative magnitude is the unique positive
    # root of r^3+r/8-1/8. Evaluate both endpoints exactly before enclosing it.
    lo, hi = Q("0.41756"), Q("0.41757")
    assert lo**3+lo/8-Q(1, 8) < 0 < hi**3+hi/8-Q(1, 8)
    r = Interval(Interval.point(lo).low, Interval.point(hi).high)
    p = Interval.point(Q(1, 16))/(r*r)
    v, w = Interval.point(Q(3, 32)), Interval.point(Q(5, 128))
    gap = (w-v*r)/(r*r)
    s = (gap+(gap*gap+Interval.point(4)*w/r).sqrt())/Interval.point(2)
    q = s-gap
    assert p.strictly_inside("0.358", "0.359")
    assert q.strictly_inside("0.3060", "0.3062")
    assert s.strictly_inside("0.3055", "0.3057")


def main():
    check_double_pole()
    left, right = (Interval.point(Q(x)) for x in ("0.45968534", "0.45968536"))
    first = Q(1, 2)
    box = construction(Interval(left.low, right.high), first)
    fl = construction(left, first)["residual"]
    fr = construction(right, first)["residual"]
    assert fl.strictly_inside("-0.000000047", "-0.000000046")
    assert fr.strictly_inside("0.000000042", "0.000000043")
    limits = dict(p=("0.3567", "0.3568"), q=("0.3356", "0.3357"),
                  n=("0.4631", "0.4632"), m=("0.3859", "0.3860"),
                  t=("0.3782", "0.3783"), g=("0.3064", "0.3065"),
                  y=("0.6698", "0.6704"))
    for name, bounds in limits.items():
        assert box[name].strictly_inside(*bounds)
    p, q, n, m, t = (box[name] for name in ("p", "q", "n", "m", "t"))
    a, v = (p+t)*(n-t), (q+n)*(m-t)
    u, b = (p+m)*(n-t), (q+t)*(m-t)
    assert min(w.low for w in (a, v, u, b)) > 0
    assert a.low > v.high  # Equal weights on these two cubics give a unique realization.

    # Rational evaluations enclose N at all five real factors in the first circuit.
    # Substitute the zeros symbolically to avoid subtracting an interval from itself.
    zero = Interval.point(0)
    value_p = a*(p-q)*(p+m)
    value_q = v*(q-p)*(q+t)
    value_n = a*(zero-n-q)*(m-n) + v*(zero-n-p)*(t-n)
    value_m = v*(zero-m-p)*(t-m)
    value_t = a*(zero-t-q)*(m-t)
    assert min(value_p.low, value_n.low, value_m.low) > 0
    assert max(value_q.high, value_t.high) < 0

    # The off-diagonal 3-by-3 grid has no three pairwise reverse-ordered slots.
    slots = list(permutations(range(3), 2))
    for triple in combinations(slots, 3):
        assert any((i-k)*(j-l) >= 0 for (i, j), (k, l) in combinations(triple, 2))
    print(f"Endpoint residuals {fl.decimal()} and {fr.decimal()}")
    print("Five visible real poles, four positive weights, at most two admissible allocations.")


if __name__ == "__main__":
    main()
