"""Exact algebra checks for the two-cancellation exclusion in the T=2 GL model."""

import sympy as sp


def equal(left, right):
    assert sp.cancel(left - right) == 0, (left, right)


def main():
    L, J, R, d, u, g = sp.symbols("L J R d u g")
    x, y, z = sp.symbols("x y z")
    half = sp.Rational(3, 2)
    N, M, T, K = L-d, L+d, J+u, J-u
    P, Q = R-g, R+g
    A, E = L+R, L-J
    Z = J+R+(d**2-g**2)/A
    left = (M-T)*(M-K)*(N+P)*(N+Q)
    right = (T-N)*(K-N)*(M+P)*(M+Q)
    equal(left-right, 4*d*A*(E*Z-d**2+u**2))
    c = (L-R)/2-(d**2-g**2)/(2*A)
    kap = (L-c)**2-d**2
    equal(kap, (R+c)**2-g**2)
    equal(kap-((J-c)**2-u**2), E*Z-d**2+u**2)

    points = [(N+T-P, P*N*T), (M+T-Q, Q*M*T),
              (M+K-P, P*M*K), (N+K-Q, Q*N*K)]

    def slope(i, j):
        xi, yi = points[i]
        xj, yj = points[j]
        return (yj-yi)/(xj-xi)

    equal(slope(0, 2), P*(J-E*u/(d-u)))
    equal(slope(3, 1), Q*(J+E*u/(d+u)))
    b = g/u
    B = b/d
    sl, sr = (L-d)*(R-J*b)/(1+b), (L+d)*(R+J*b)/(1-b)
    equal(slope(3, 0), sl)
    equal(slope(2, 1), sr)
    G = (sr-sl)/(2*d)
    equal(G, R+B*((sr+sl)/2+L*J))
    equal(G, (R+J*b**2+L*(R+J)*B)/(1-b**2))
    equal((sr+sl)/2+L*J, (L+d*b)*(R+J)/(1-b**2))
    equal(4*(x+y+z)**3-108*x*y*z,
          (x+y-2*z)**2*(4*(x+y)+z)+27*z*(x-y)**2)
    equal(x**3-sp.Rational(27, 2)*(x-half)*(3-x),
          (x-2)**2*(x+4)+sp.Rational(27, 2)*(x-sp.Rational(65, 36))**2+
          sp.Rational(71, 96))
    p, q, n, m, t, k = sp.symbols("p q n m t k")
    inv_balance = ((1/m-1/t)*(1/m-1/k)*(1/n+1/p)*(1/n+1/q)
                   -(1/t-1/n)*(1/k-1/n)*(1/m+1/p)*(1/m+1/q))
    pole_balance = (t-m)*(k-m)*(p+n)*(q+n)-(n-t)*(n-k)*(p+m)*(q+m)
    equal(inv_balance * m**2*n**2*p*q*t*k, pole_balance)
    numerator = ((p+t)*(n-t)*(z-q)*(z+m)+(q+t)*(t-m)*(z-p)*(z+n))/(z+t)
    common_numerator = (p+m)*(n-t)*(z-q)+(q+n)*(t-m)*(z-p)
    equal(numerator, common_numerator)
    assert sp.degree(common_numerator, z) == 1
    print("Residue identity, midpoint and chord formulas, curvature bounds verified.")

    # In coordinates of the two fixed points, a mate has the opposite coordinate.
    xi, eta, a, bb, e = sp.symbols("xi eta a bb e")
    pole = lambda h: (xi+eta*h)/(1-h)
    coord = lambda r: (r-xi)/(r+eta)
    root_values = [(pole(-1/e), pole(-a), pole(bb)),
                   (pole(1/e), pole(a), pole(bb)),
                   (pole(-1/e), pole(a), pole(-bb)),
                   (pole(1/e), pole(-a), pole(-bb))]
    for triple in root_values:
        equal(sp.prod(sp.cancel(coord(r)) for r in triple), a*bb/e)
    center, w = (xi-eta)/2, (xi+eta)/2
    equal((pole(a)-center)*(pole(-a)-center), w**2)
    # Fixed-point parity, complementary sum, and the common affine-plus-pole curve.
    k, ww, cc, U, V, W, S, theta = sp.symbols("k w c U V W S theta")
    pro = W-ww*V+ww**2*U-ww**3
    den = W+ww*V+ww**2*U+ww**3
    equal(pro-k*den, (1-k)*(W+ww**2*U)-ww*(1+k)*(V+ww**2))
    kappa = ww**2
    V = theta*(W+kappa*U)-kappa
    comp = (S-U)*W-kappa*V
    xx = 3*cc+U
    yy = -(cc**3+cc**2*U+cc*V+W)
    ss = 3*cc+S-kappa*theta
    lam = -cc*(cc+kappa*theta)
    mu = -cc**3+cc*kappa-3*cc*lam+(1+cc*theta)*kappa**2*theta
    nu = -(1+cc*theta)*kappa**2*(1-theta*(S-kappa*theta))
    equal((xx-ss)*(yy-lam*xx-mu)-nu, (1+cc*theta)*comp)
    equal(cc+kappa*((1-k)/(ww*(1+k))), (cc+ww-k*(ww-cc))/(1+k))
    print("All four parity products and the common rational interpolant verified.")

    s, la, mu, nu = sp.symbols("s la mu nu")
    quartic = (x-s)*x**3-((la*x+mu)*(x-s)+nu)*(x-half)*(3-x)
    equal(sp.expand(quartic).coeff(x, 4), 1+la)
    equal(quartic.subs(x, half), (half-s)*half**3)
    f = lambda t: t**3/((t-half)*(3-t))
    sec = lambda i,j: -1-sp.Rational(9,4)/((i-half)*(j-half))+18/((3-i)*(3-j))
    second = lambda i,j,k: (sp.Rational(9,4)/((i-half)*(j-half)*(k-half))
                             +18/((3-i)*(3-j)*(3-k)))
    equal(f(y)-f(x), (y-x)*sec(x, y))
    equal(sec(y, z)-sec(x, y), (z-x)*second(x, y, z))
    print("GL divided differences and the quartic leading coefficient verified.")

    # Certified intervals for the earlier unique record (in units of 1/10000).
    # If q shared both negative poles, GL would require 2V-3W=aV>0.
    qlo, qhi = sp.Rational(2678, 10000), sp.Rational(2679, 10000)
    nlo, nhi = sp.Rational(5367, 10000), sp.Rational(5368, 10000)
    mlo, mhi = sp.Rational(3025, 10000), sp.Rational(3026, 10000)
    upper = 2*(qhi*(nhi+mhi)-nlo*mlo)-3*qlo*nlo*mlo
    assert upper < 0
    print("The four-pole criterion rejects a second realization for the known unique record.")


if __name__ == "__main__":
    main()
