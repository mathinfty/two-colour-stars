"""Exact algebra checks for stars.tex (Python 3, SymPy).

This does not prove the compactness, perturbation or limiting arguments.
It tests symbolic identities, finite expansions and explicit constants.
"""
from fractions import Fraction as Q
from math import factorial
import sympy as sp

checks = []


def same(label, lhs, rhs=0):
    difference = sp.cancel(sp.together(lhs - rhs))
    if difference != 0:
        raise ArithmeticError(f"{label}: residual {sp.factor(difference)}")
    checks.append(label)


def require(label, condition):
    if not condition:
        raise ArithmeticError(label)
    checks.append(label)


def direction(expr, derivs):
    return sum(sp.diff(expr, v) * dv for v, dv in derivs.items())


def steps():
    s, r, t, v, D = sp.symbols("s r t v D")
    f = sp.Function("f")
    d = lambda u: sp.diff(f(u), u)
    sec = lambda x, y: (f(y) - f(x)) / (y - x)
    area = t**2 + 2*s*(D-t) + 2*(r-s)*(v-t)
    value = s*f(D) + (r-s)*f(v) + (t-r)*f(t) + (v-t)*f(r) + (D-v)*f(s)
    path = {t: 1, v: -(t-r)/(r-s)}
    same("three heights, area", direction(area, path))
    same("three heights, variation", direction(value, path),
         (t-r)*(d(t)+sec(r,t)-d(v)-sec(s,r)))
    path = {r: 1, s: -(v-r)/(D-v)}
    same("nested splits, area", direction(area.subs(t,r), path))
    same("nested splits, variation", direction(value.subs(t,r), path),
         (v-r)*(d(r)+sec(r,v)-d(s)-sec(v,D)))
    path = {t: 1, s: -(t-s)/(D-t)}
    J = d(t)+sec(s,t)-d(s)-sec(t,D)
    same("last step, area", direction(area.subs({r:s, v:t}), path))
    same("last step, variation", direction(value.subs({r:s, v:t}), path), (t-s)*J)
    B = sec(s,t)-d(s)
    # The manuscript uses this identity only at J = 0.
    same("last step, derivative including nonstationary remainder", direction(J, path),
         sp.diff(d(t), t)+(d(t)-sec(s,t))/(t-s)
         +((t-s)*sp.diff(d(s), s)-2*B+J)/(D-t))
    path = {D: 1, s: -s/(D-s)}
    same("split, area", direction(2*s*D-s**2, path))
    same("split, endpoint variation", direction(s*f(D)+(D-s)*f(s), path),
         s*(d(D)+f(s)/s-d(s)-sec(s,D)))


def curvature():
    a, b, x, z = sp.symbols("a b x z")
    score = a/x - b/(1-x)
    same("curvature polynomial", (sp.diff(score, x)+score**2)*x**2*(1-x)**2,
         (a+b)*(a+b-1)*x**2 - 2*a*(a+b-1)*x + a*(a-1))
    k = Q(7, 5)
    h = lambda t: 1 + (2-k)*t-k*t*t
    lo, hi = Q(1086,1000), Q(1087,1000)
    require("root bracket", h(lo)>0>h(hi))
    require("numerator at the maximum", 2*hi*(1+hi)<Q(454,100))
    series = lambda x, n: sum(x**j/factorial(j) for j in range(n+1))
    require("exponential at the maximum", k*lo>Q(152,100)
            and series(Q(152,100),5)>Q(455,100))
    elo, ehi = Q(405,100), Q(406,100)
    require("exponential at 7/5", elo<series(k,6)
            and series(k,6)+k**7/factorial(7)/(1-k/8)<ehi)
    for E in (elo,ehi):
        A, C = (E-1-k)/k**2, ((k-2)*E+k+2)/k**3
        require(f"affine bounds at {E}", A > 2*C and A-C<Q(1,2))
    for deg, target in [(0, (sp.exp(k)-1-k)/k**2),
                        (1, ((k-2)*sp.exp(k)+k+2)/k**3)]:
        same(f"integral {deg}", sp.integrate(z**deg*(1-z)*sp.exp(k*z), (z,0,1)), target)


def transition():
    z = sp.symbols("z", positive=True)
    h = (z+1/z)/2
    w = h/z
    same("weighted mean", w*h+(1-w)/z-1, (z-1)**2*(z**2-2*z-1)/(4*z**3))
    m, b, u = sp.symbols("m b u", positive=True)
    y = u/(1-u)
    R = w*h**m*(1-(h-1)*y)**b + (1-w)*z**(-m)*(1+(1-1/z)*y)**b
    same("clique first variation", sp.diff(R,z).subs(z,1))
    same("clique second variation", sp.diff(R,z,2).subs(z,1), -m+b*u/(1-u))


def uniqueness():
    # B = bD/(1-D), C = bs/(1-s), R = rho(s)/rho(D), Y = rho(D).
    n, b, w, B, C, R, Y, D, s = sp.symbols("n b w B C R Y D s")
    U = B-C
    S = n-C+w*(n-B)
    deriv = {s:-s, D:w*D, w:1-w*w, B:w*B*(1+B/b), C:-C*(1+C/b),
             R:-R*S, Y:w*(n-B)*Y}
    dx = lambda expr: direction(expr, deriv)
    M = B+R*U/(1-R)
    G = n+1-1/w-M
    F = s*D*Y+(D-s)*s*R*Y
    same("fixed beta", dx(2*s*D-s*s).subs(s,D*(1-w)))
    same("split score", (dx(F)-s*(D-s)*Y*(1-R)*G).subs(s,D*(1-w)))
    same("M second derivative", (1-R)*dx(dx(M)), dx(dx(B))-R*dx(dx(C))
         -R*(2*dx(U)*S+U*dx(S))/(1-R)+R*(1+R)*U*S**2/(1-R)**2)
    z = sp.symbols("z")
    y = z*(1-w)/(1+z)
    subst = {B:b*z/w,C:b*y/w}
    J = 1+w*z
    L = w*(1+z)*(1+2*w*z)
    K = (1-w)*(w+2*y)/(1+z)
    A = 2*(J-y)+w*(1-w)
    E = (1-w)/(1+z)-w-w*w*z
    T = w*S/(1-R)
    h = b*z*(w+z)/(1+z)
    same("wU", (w*U).subs(subst), h)
    same("scaled B second derivative", (w*w*dx(dx(B))/U).subs(subst), L)
    same("scaled C second derivative", (w*w*dx(dx(C))/U).subs(subst), K)
    same("scaled U derivative", (w*dx(U)/U).subs(subst), J-y)
    same("scaled S derivative", (w*w*dx(S)-w*(1-w)*w*S).subs(subst), E*h)
    same("main concavity identity", (-(1-R)*w*w*dx(dx(G))/U).subs(subst),
         (2*(1-w*w)*(1-R)/h+L-R*K+R*((1+R)*T*T-A*T-E*h/(1-R))).subs(subst))
    same("L lower bound", L-w*J**2, w*z+(2-w)*(w*z)**2)
    same("K upper bound", (1-w*w)/2-K,
         w*(1-w)*z/(1+z)+(1-w)**2*(z-1)**2/(2*(1+z)**2))
    same("E positive case", 3+2*w*z-A-E, 2*y+w*w*(1+z)+(w+z)/(1+z))
    d = 1-w
    same("constant at 1/2", ((w+5*R*d/2-9*R/(4*(1+R)))*4*(1+R)).subs(w,sp.Rational(1,2)),
         2-2*R+5*R**2)
    same("linear coefficient", 1+2*w-3/(3-w), w*(5-2*w)/(3-w))
    same("large w denominator", w*(2+d+d**2/2)-sp.Rational(21,16),
         (2*w-1)*(4*w**2-14*w+21)/16)
    V = sp.symbols("V", positive=True)
    same("fixed D log decomposition", sp.diff(-n*sp.log(1-w)-b*sp.log(1+w*V), w),
         (n-b*V)/(1-w)+b*V*w*(1+V)/((1-w)*(1+w*V)))


def dh_case():
    """Eliminate the nontrivial split parameter for the four-vertex star."""
    u, x = sp.symbols("u x")
    s = u*x
    D = u*(1+x**2)/(2*x)
    f = lambda t: t**2*(1-t)
    P = s*f(D)+(D-s)*f(s)
    reduced = u*(3*x**4+6*x**3+2*x**2-2*x-1)-2*x**3-4*x**2+2*x
    same("proper split factorization", 8*x**2*(P-u*f(u)), u**3*(x-1)**2*reduced)
    # Deng and Hou, arXiv:2606.23351, equation (2).
    quintic = 6*u**5-384*u**4+338*u**3-89*u**2-4*u+2
    same("Deng-Hou quintic", sp.resultant(reduced, sp.diff(reduced, x), x), 768*u*quintic)
    require("one root in the low-density range",
            sp.Poly(quintic, u).count_roots(0, sp.Rational(1, 2)) == 1)
    require("the root is below one third", quintic.subs(u, 0) > 0
            and quintic.subs(u, sp.Rational(1, 3)) < 0)


def scale():
    """Check the exact normalized formulas and the first-order correction."""
    e, a, c, k, t, lam = sp.symbols("eps eta c k t lam")
    n = (1-c)/e**3
    b = n*(1-c)/c
    eta = c/(n*e)
    x = c*(1-lam*e**2)
    B = b*x/(1-x)
    same("scaled n-B", e*(n-B), lam/(1+lam*eta))
    same("scaled logarithmic derivative",
         (n/x-b/(1-x))*sp.diff(x, lam)/e, -lam/((1-lam*e**2)*(1+lam*eta)))
    D, w, Y, R = sp.symbols("D w Y R")
    s = D*(1-w)
    same("area in terms of w", 2*s*D-s**2, D**2*(1-w**2))
    same("split value in terms of w", s*D*Y+(D-s)*s*R*Y,
         D**2*(1-w**2)*Y*(1+w*R)/(1+w))
    same("lower bound parameter",
         w*(b*D/(1-D)-b*s/(1-s)), b*D*w**2/((1-D)*(1-D+D*w)))
    J = k-t**2/2
    same("geometric expansion", sp.series((1-(1-k*e**2)/sp.sqrt(1-t**2*e**2))/e**2,
                                          e, 0, 2).removeO(), J)
    # Replace eps and eta by eps*z and eta*z, then keep terms through order z.
    z = sp.symbols("z")
    first = lambda p: sp.series(p, z, 0, 2).removeO()
    G = J-1/t + e - J**2*a
    P = (k**2-J**2)/2 - t + (J**3-k**3)*a/3 + t**2*e/2
    same("first-order stationarity", first(J/(1+J*a*z)-1/t+e*z), G.subs({a:a*z,e:e*z}))
    integrand = first(-lam/((1-lam*e**2*z**2)*(1+lam*a*z)))
    same("first-order tie", sp.integrate(integrand, (lam,k,J))
         - first(sp.log(1+t*e*z)/(e*z)), P.subs({a:a*z,e:e*z}))
    # Work exactly modulo r^3-4 with r the positive cube root of 4.
    r = sp.symbols("r")
    def cubic(label, expr):
        num, den = sp.fraction(sp.cancel(expr))
        if sp.rem(den, r**3-4, r) == 0:
            raise ArithmeticError("zero denominator")
        same(label, sp.rem(num, r**3-4, r))
    pt = {k:3/r, t:r, e:0, a:0}
    for i, F in enumerate([G, P]):
        cubic(f"leading equation {i+1}", F.subs(pt))
        dk = -e+13*a/(3*r**2)
        dt = 10*a/9
        cubic(f"correction equation {i+1}",
              direction(F, {k:dk,t:dt,e:e,a:a}).subs(pt))
    jac = sp.Matrix([G,P]).jacobian([k,t]).subs(pt)
    cubic("Jacobian determinant", jac.det()-sp.Rational(3,2))
    cubic("location correction", dk-r*dt+e+a/(9*r**2))


def finite_graphons():
    """Compare sparse candidates with small simple-graph step graphons, exactly.

    The test is a finite consistency check. The normalized degrees are d_i/N
    and the graphon density is sum(d_i)/N**2. No injective-count inequality at
    finite N is asserted. The split search needs just one feasible witness.
    """
    from collections import Counter
    from itertools import combinations_with_replacement, product
    from math import comb

    def graphical(ds):
        # Havel-Hakimi applied to a nondecreasing list.
        if sum(ds) % 2:
            return False
        stack = list(reversed(ds))
        while stack:
            r = stack.pop(0)
            if r == 0:
                return True
            if len(stack) < r or not stack[r-1]:
                return False
            for j in range(r):
                stack[j] -= 1
            stack.sort(reverse=True)
        return True

    def nonnegative(p, z, q):
        # Sign test for p+z*sqrt(q) with rational coefficients and q >= 0.
        if p >= 0:
            return z >= 0 or p*p >= z*z*q
        return z > 0 and z*z*q >= p*p

    def witness(a, b, q, value):
        c, e = Q(a-1, a+b-1), Q(a, a+b-1)
        if q > e:
            return witness(b, a, 1-q, value)
        f = lambda x: x**a*(1-x)**b
        if c <= q:
            if value > f(q):
                raise ArithmeticError(("regular", a, b, q, value))
            return "regular"
        if c*c <= q:
            if value > q*f(c)/c:
                raise ArithmeticError(("regular block", a, b, q, value))
            return "regular block"
        # Expand u*f(u)-value in the basis (1,u) with u^2=q.
        p, z = -value, Q(0)
        for j in range(b+1):
            k = a+1+j
            term = (-1)**j*comb(b,j)*q**(k//2)
            if k % 2:
                z += term
            else:
                p += term
        if nonnegative(p, z, q):
            return "clique"
        for j in range(1, 4097):
            s = Q(j, 4096)
            if s*s >= q:
                break
            if q+s*s > 2*c*s:
                continue
            D = (q+s*s)/(2*s)
            if value <= s*f(D)+(D-s)*f(s):
                return "proper split"
        raise ArithmeticError(("no split witness on this grid", a, b, q, value))

    flags = Counter()
    pairs = list(product(range(1, 6), repeat=2))
    total = 0
    for N in range(1, 11):
        largest = {}
        weights = {(a,b): [i**a*(N-i)**b for i in range(N)] for a,b in pairs}
        for ds in combinations_with_replacement(range(N), N):
            if not graphical(ds):
                continue
            total += 1
            m = sum(ds)
            for a,b in pairs:
                w = weights[a,b]
                val = sum(w[i] for i in ds)
                key = (a,b,m)
                largest[key] = max(val, largest.get(key, 0))
        for (a,b,m),num in largest.items():
            flags[witness(a, b, Q(m,N*N), Q(num,N**(a+b+1)))] += 1
    if (total, sum(flags.values())) != (22083, 4375):
        raise ArithmeticError(("unexpected coverage", total, flags))
    print(f"Step graphons: {total} degree lists, {total*len(pairs)} comparisons.")
    print(f"Witnesses by density, order and colour counts: {dict(flags)}")


if __name__ == "__main__":
    for func in (steps, curvature, transition, uniqueness, dh_case, scale):
        before = len(checks)
        func()
        print(f"{func.__name__}: {len(checks)-before} exact checks")
    print(f"All {len(checks)} symbolic checks passed. SymPy {sp.__version__}.")
    finite_graphons()
