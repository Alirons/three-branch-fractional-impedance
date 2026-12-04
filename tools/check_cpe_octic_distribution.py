"""Certify the physical zero set of the octic residual by rational enclosures.

Run from the project root with ordinary Python (assertions enabled).
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F

from check_cpe_octic_family import Jet, ONE, ZERO, box, point


LEFT, RIGHT = F("0.47"), F("0.60")
TUBE = F("0.002")
SLOPE = F("-0.9")
CONSTANTS = {n: point(n) for n in (1, 2, 3, 4, 6, 12, 24)}
JET_CONSTANTS = {n: Jet(v) for n, v in CONSTANTS.items()}


def guide(c):
    return F("0.91") + SLOPE*c


def value(x):
    return x.val if isinstance(x, Jet) else x


@dataclass
class Geometry:
    residual: object
    g: object
    y: object
    n: object
    m: object
    t: object
    p: object
    q: object
    coeff: object


class Excluded(Exception):
    """One strict necessary physical inequality fails on the whole box."""


def geometry(c, x, *, prune=False):
    wrap = (JET_CONSTANTS if isinstance(c, Jet) else CONSTANTS).__getitem__
    one, two, three, four = map(wrap, (1, 2, 3, 4))

    def positive(z, label):
        if prune and value(z).high <= 0:
            raise Excluded(label)

    vc, vx = c*(one-c)/two, x*(one-x)/two
    j = three*(c+x)-two-c*c-c*x-x*x
    if prune and value(j).high < point(F(1, 100)).low:
        raise Excluded("small J")
    assert value(j).low > 0
    k = two*vc*vx/j
    gap = three*k*(one-c-x)/j
    n = (gap+(gap*gap+four*k).sqrt())/two
    assert value(n).low > 0
    p = k/n
    m, t = (two-x)*j/(wrap(6)*vc), (two-c)*j/(wrap(6)*vx)
    positive(n-m, "n<=m")
    positive(one/two-m, "large m")
    positive(t-n+three*t*n/two, "reciprocal gap")
    prod, total = n*m, n+m
    ell = three-three*prod/total-x
    disc = ell*ell-wrap(24)*prod*prod/(total*x)
    if prune and value(disc).high <= point(F(1, 4)).low:
        raise Excluded("discriminant")
    # Rationalized smaller root; all physical points have ell>0.
    g = wrap(12)*prod*prod/(total*x*(ell+disc.sqrt()))
    positive(x-g, "g>=x")
    q = (g*(one-g)/two+prod)/total
    positive(p-q, "p<=q")
    coeff, w = q*(m+t)-m*t, q*m*t
    positive(coeff, "coefficient")
    positive(three*w-coeff, "y>=1")
    y = two-three*w/coeff
    positive(y-c, "y<=c")
    return Geometry(y*(one-y)/two-coeff,g,y,n,m,t,p,q,coeff)


def exhaust():
    pending = [(F(1, 6), F(9, 10), F(1, 6), F(1, 2), 0)]
    totals = Counter()
    while pending:
        a, b, l, r, depth = pending.pop()
        if l >= b:
            totals["x>=c"] += 1
            continue
        if LEFT <= a and b <= RIGHT and guide(a)-TUBE <= l and r <= guide(b)+TUBE:
            totals["covered by tube"] += 1
            continue
        c, x = box(a,b), box(l,r)
        try:
            f = geometry(c,x,prune=True).residual
            if f.low > 0 or f.high < 0:
                totals["residual"] += 1
                continue
            if max(b-a,r-l) <= F(1,250):
                mid = geometry(point((a+b)/2),point((l+r)/2)).residual
                jet = geometry(Jet(c,ZERO,ONE),Jet(x,ONE,ZERO)).residual
                radius = (max(abs(jet.along.low),abs(jet.along.high))*(b-a)
                          + max(abs(jet.dx.low),abs(jet.dx.high))*(r-l))/2
                if mid.low > radius or mid.high < -radius:
                    totals["mean value"] += 1
                    continue
        except Excluded as e:
            totals[str(e)] += 1
            continue
        except (AssertionError, ZeroDivisionError):
            # An operation whose denominator contains zero, or a square root
            # with an uncertain lower bound, calls for a finer enclosure.
            pass
        assert depth < 46, (a,b,l,r)
        if b-a >= r-l:
            m = (a+b)/2
            pending.extend(((a,m,l,r,depth+1),(m,b,l,r,depth+1)))
        else:
            m = (l+r)/2
            pending.extend(((a,b,l,m,depth+1),(a,b,m,r,depth+1)))
    return totals


def strict_on_edges():
    counts = Counter()
    for sign in (-1, 1):
        e = sign*TUBE
        pending = [(LEFT,RIGHT,0)]
        while pending:
            a,b,depth = pending.pop()
            try:
                c = Jet(box(a,b), ZERO, ONE)
                x = Jet(box(guide(b)+e,guide(a)+e), ZERO, point(SLOPE))
                f = geometry(c,x).residual
                mid = (a+b)/2
                v = geometry(point(mid),point(guide(mid)+e)).residual
                radius = max(abs(f.along.low),abs(f.along.high))*(b-a)/2
                if (sign == -1 and v.high < -radius) or (sign == 1 and v.low > radius):
                    counts[sign] += 1
                    continue
            except AssertionError:
                pass
            assert depth < 24, (a,b,e)
            mid = (a+b)/2
            pending.extend(((a,mid,depth+1),(mid,b,depth+1)))
    return counts


def strip():
    totals = Counter()
    pending = [(LEFT,RIGHT,-TUBE,TUBE,0)]
    while pending:
        a,b,l,r,depth = pending.pop()
        try:
            c = Jet(box(a,b),ZERO,ONE)
            x = Jet(box(guide(b)+l,guide(a)+r),ONE,point(SLOPE))
            h = geometry(c,x)
            f = h.residual
            mc, me = (a+b)/2, (l+r)/2
            mid = geometry(point(mc),point(guide(mc)+me)).residual
            radius = (max(abs(f.dx.low),abs(f.dx.high))*(r-l)
                      + max(abs(f.along.low),abs(f.along.high))*(b-a))/2
            if mid.low > radius or mid.high < -radius:
                totals["no zero"] += 1
                continue
            if f.dx.low > 0:
                one = Jet(ONE)
                margins = (h.g,one-h.g,h.y,one-h.y,h.n,h.m,h.t,h.p,h.q,h.coeff,
                           c+h.n+h.t-h.p,x+h.n+h.m-h.p,
                           h.g+h.n+h.m-h.q,h.y+h.m+h.t-h.q)

                def tangent(v):
                    # f.dx is positive, so this gives the sign of dv/dc on f=0.
                    return v.along*f.dx-v.dx*f.along

                if (all(v.val.low > 0 for v in margins)
                        and tangent(x).high < 0 and tangent(h.g).low > 0
                        and tangent(h.y).high < 0 and tangent(h.n-h.m).high < 0
                        and tangent(h.p-h.q).high < 0):
                    totals["monotone on graph"] += 1
                    continue
        except (AssertionError,ZeroDivisionError):
            pass
        assert depth < 48, (a,b,l,r)
        if b-a >= r-l:
            m = (a+b)/2
            pending.extend(((a,m,l,r,depth+1),(m,b,l,r,depth+1)))
        else:
            m = (l+r)/2
            pending.extend(((a,b,l,m,depth+1),(a,b,m,r,depth+1)))
    return totals


def enclosed(v, left, right):
    return v.strictly_inside(F(left),F(right))


def endpoints_and_half():
    c0, c1 = F("0.47891873586"), F("0.47891873588")
    assert guide(c0)-TUBE < c0 < guide(c0)+TUBE
    assert guide(c1)-TUBE < c1 < guide(c1)+TUBE
    assert geometry(point(c0),point(c0)).residual.high < 0
    assert geometry(point(c1),point(c1)).residual.low > 0
    edge = geometry(box(c0,c1),box(c0,c1))
    assert enclosed(edge.g,"0.29036","0.29038") and enclosed(edge.y,"0.68785","0.68787")

    # At the right endpoint n=m and the cubic in the central exponents
    # has a double root x. Elimination gives the cubic isolated here.
    def cubic(x):
        return 12*x**3-36*x**2+33*x-8

    x0, x1 = F("0.37999409513"), F("0.37999409515")
    assert cubic(x0) < 0 < cubic(x1)
    x = box(x0,x1)
    derivative = point(36)*x*x-point(72)*x+point(33)
    assert derivative.low > 0
    m = point(2)*(point(2)-point(6)*x+point(3)*x*x)/(point(3)*(ONE-point(2)*x))

    def shared(c):
        c = point(c)
        j = point(3)*(c+x)-point(2)-c*c-c*x-x*x
        return (point(2)-x)*j/(point(3)*c*(ONE-c))

    a, b = F("0.58833153"), F("0.58833156")
    assert shared(a).high < m.low and shared(b).low > m.high
    assert guide(a)-TUBE < x0 and x1 < guide(b)+TUBE

    # The single own-exponent section at the high pole alpha=1/2.
    half, xl, xr = F(1,2),F("0.45968534"),F("0.45968536")
    assert guide(half)-TUBE < xl < xr < guide(half)+TUBE
    assert geometry(point(half),point(xl)).residual.high < 0
    assert geometry(point(half),point(xr)).residual.low > 0
    h = geometry(point(half),box(xl,xr))
    assert enclosed(h.g,"0.306449","0.306452")
    assert enclosed(h.n,"0.463120","0.463122")
    assert enclosed(point(half)+h.n+h.t-h.p,"0.984613","0.984615")
    assert enclosed(h.g+h.n+h.m-h.q,"0.819807","0.819813")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this certificate with assertions enabled (without -O).")
    print("Global cover:", exhaust(), flush=True)
    print("Opposite signs:", strict_on_edges(), flush=True)
    print("Continuation and monotone projections:", strip(), flush=True)
    endpoints_and_half()
    print("Both endpoints and the high-pole half-order section passed.")
