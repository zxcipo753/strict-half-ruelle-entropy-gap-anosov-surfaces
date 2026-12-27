#!/usr/bin/env python3
"""Finite checks for the strict half-Ruelle gap on Anosov surfaces.

Python 3.9+ standard library only.

Model jets, finite combinatorics and power counts cannot certify analytic estimates,
external results, convergence of quantum states or the entropy theorem.
"""
from fractions import Fraction as F
from itertools import combinations, product, accumulate
from math import factorial
from random import Random
import sys

if not __debug__:
    sys.exit("Run with assertions enabled.")

rng = Random(27122026)
counts = {}


def check_result(label, n):
    assert n > 0
    counts[label] = n
    print("PASS", label, n)


def nonzero(n=9):
    return F(rng.choice([-1, 1]) * rng.randint(1, n), rng.randint(1, n))


def frame_and_entropy():
    n = 0
    for i, j, k in product(range(1, 11), repeat=3):
        r, t, curvature = F(i, 4), -F(j, 5), -F(k, 3)
        dr, dt = -r*r-curvature, -t*t-curvature
        gap = r-t
        rho = gap/2
        assert (dr-dt)/gap == -(r+t)
        assert r+(dr-dt)/(2*gap) == rho
        assert t+(dr-dt)/(2*gap) == -rho
        assert (t-r)/gap == -1
        # Normal growth and transverse Hessian from the Jacobi slopes.
        assert t-r == -2*rho
        speed = F(i+j, 7)
        assert (r+(dr-dt)/(2*gap))/speed == rho/speed
        a, b = r, -t
        l = b/(a+b)
        assert l*a+(1-l)*b == 2*l*a
        assert (l*a)/(l*a+(1-l)*b) == F(1, 2)
        # Entropy and law reweighting commute with mixture formation.
        p, c, d = F(i, i+j), F(j+2, 4), F(k+3, 5)
        z = p*c+(1-p)*d
        assert p*c/z+(1-p)*d/z == 1
        assert (p*c/z)*(a/c)+((1-p)*d/z)*(b/d) == (p*a+(1-p)*b)/z
        I, cap, eps = p*a+(1-p)*b, max(a, b), F(1, k+2)
        assert (F(1, 2)+eps)*I == I-cap/2+(cap-I)/2+eps*I
        assert (F(1, 2)+eps)*I >= I-cap/2+eps*min(a, b)
        n += 1
    # A model near the equal-rate limit, no lower bound uniform in that limit.
    for k in range(1, 80):
        e = F(1, 2**k)
        a, b = 1-e, 1+e
        I = 2*a*b/(a+b)
        assert (b-I)/2 == (e+e*e)/2
    check_result("Riccati frame, clock, entropy, perturbations", n+79)
    # Piecewise constant clock on a cyclic orbit. At each phase the
    # initial base index is translated by a permutation. Weighting by
    # clock time therefore yields the same fiber marginal at all phases.
    n = 0
    for d, k in product(range(2, 10), range(2, 11)):
        c = [F(i*i+2, 3) for i in range(d)]
        Z = sum(c)
        roofs = [sum(c[(i+j) % d] for j in range(k))/k for i in range(d)]
        assert sum(roofs) == Z
        for j in range(k):
            row = {((i+j) % d): c[(i+j) % d]/(k*Z) for i in range(d)}
            assert all(row[z] == c[z]/Z/k for z in range(d))
            assert sum(row.values()) == F(1, k)
        arcs = [F(i, k) for i in range(k)]
        cuts = set()
        for m in range(1, 21):
            shift = F(m*m, 37) % 1
            cuts.update((z-shift) % 1 for z in arcs)
            assert len(cuts) <= k*m
        n += 1
    check_result("suspension clock reweighting and translated circle cuts", n)


def phase_and_reconstruction():
    # Gradients of Euclidean plane waves in rational circle coordinates.
    # The frozen map (E,y) -> E dS has determinant 2E/(1+y^2).
    n = 0
    for k in range(-40, 41):
        y, E = F(k, 13), F(100+k, 100)
        p, q = (1-y*y)/(1+y*y), 2*y/(1+y*y)
        dp, dq = -4*y/(1+y*y)**2, 2*(1-y*y)/(1+y*y)**2
        assert p*p+q*q == 1 and p*dp+q*dq == 0
        assert E*(p*dq-q*dp) == 2*E/(1+y*y)
        assert (E**2-1) == (E+1)*F(k, 100)
        n += 1
    # Transverse generating functions c*z^2/2 + y*z and d*z^2/2 + x*z.
    # Their difference is critical at z=(x-y)/(c-d).
    # d(xi db) pulled back to labels equals -Phi_xy dx wedge dy.
    for _ in range(512):
        x, y, c, d = nonzero(), nonzero(), abs(nonzero()), -abs(nonzero())
        gap = c-d
        z = (x-y)/gap
        assert c*z+y == d*z+x
        assert gap*z*z/2+(y-x)*z == -(x-y)**2/(2*gap)
        zx, zy = 1/gap, -1/gap
        px, py = c*zx, c*zy+1
        assert px*zy-py*zx == -1/gap
        # Contact coordinate relabeling. A ratio loses only a constant.
        j11, j12, j21, j22, u, v, w, t = [abs(nonzero()) for _ in range(8)]
        assert (u*w*j11)*(v*t*j22)/((u*t*j12)*(v*w*j21)) == j11*j22/(j12*j21)
        n += 1
    # Powers of h. Two wave transforms, two isometric band changes and
    # one nondegenerate transverse stationary phase integral.
    assert -2+2*F(1, 2)+F(1, 2) == -F(1, 2)
    # Exact grid control. Test phases in cycles. At z=j/N, z'=k/N
    # and 2*pi*h=N^-2 every phase is integral, even after pulling
    # one grid back under a non-affine reparametrization.
    for N in range(2, 28):
        for j, k in product(range(N), repeat=2):
            z, w = F(j, N), F(k, N)
            x = z/(1+z)
            assert (N*N*z*w).denominator == 1
            assert N*N*(x/(1-x))*w == j*k
            assert 1/(1-x)**2 > 0
        assert F(1, N*N)*N*N == 1
        n += 1
    check_result("phase signs, Jacobians, energy band, arithmetic grids", n)


# Jets in (u,v), represented by sparse polynomials, through total order 4.
ORDER = 4


class Jet:
    def __init__(self, a=0):
        if isinstance(a, Jet):
            self.p = a.p
        elif isinstance(a, dict):
            self.p = {k: F(v) for k, v in a.items() if v and sum(k) <= ORDER}
        else:
            self.p = {(0, 0): F(a)} if a else {}

    def __add__(self, other):
        p = self.p.copy()
        for k, b in Jet(other).p.items():
            p[k] = p.get(k, 0)+b
        return Jet(p)

    __radd__ = __add__

    def __neg__(self):
        return Jet({k: -a for k, a in self.p.items()})

    def __sub__(self, other):
        return self+(-Jet(other))

    def __rsub__(self, other):
        return Jet(other)-self

    def __mul__(self, other):
        p = {}
        b = Jet(other).p
        for (i, j), v in self.p.items():
            for (k, l), w in b.items():
                if i+j+k+l <= ORDER:
                    e = (i+k, j+l)
                    p[e] = p.get(e, 0)+v*w
        return Jet(p)

    __rmul__ = __mul__

    def deriv(self, axis):
        p = {}
        for e, a in self.p.items():
            if e[axis]:
                t = list(e)
                t[axis] -= 1
                p[tuple(t)] = e[axis]*a
        return Jet(p)

    def at(self, i=0, j=0):
        return self.p.get((i, j), F(0))*factorial(i)*factorial(j)


def symplectic_jets():
    # Formal generating function W(u,V) = l*u*V + l*b(u)*V^2/2
    #                                      + e(u)*V^3/6.
    # Solve old v=W_u, new u'=W_V. This supplies independent area
    # preserving examples through each order used in the computation.
    u, v = Jet({(1, 0): 1}), Jet({(0, 1): 1})
    n = 0
    for _ in range(160):
        l = 1+abs(nonzero())
        b0, b1, b2, e0, e1, e2, t = [nonzero() for _ in range(7)]
        b = b0+b1*u+b2*u*u
        e = e0+e1*u+e2*u*u
        g = v*(1/l)
        for _ in range(4):
            g = (v-l*b.deriv(0)*g*g*F(1, 2)-e.deriv(0)*g*g*g*F(1, 6))*(1/l)
        f = l*u+l*b*g+e*g*g*F(1, 2)
        fu, fv, gu, gv = f.deriv(0), f.deriv(1), g.deriv(0), g.deriv(1)
        err = fu*gv-fv*gu-1
        assert all(i+j >= 4 for i, j in err.p)
        assert (fu.at(), fv.at(), gu.at(), gv.at()) == (l, b0, 0, 1/l)
        assert g.at(1, 1) == 0
        assert g.at(0, 2) == -b1/l**2
        assert g.at(1, 2) == -2*b2/l**2
        # Model expanding slope c=t*v^2/2. Compute its transformed jet.
        c = t*v*v*F(1, 2)
        num, den = gu+gv*c, fu+fv*c
        transformed_vv = num.at(0, 2)/den.at()/gv.at()**2
        assert num.at() == 0 and num.at(0, 1) == 0 and num.at(1, 1) == 0
        assert transformed_vv == t-2*b2/l
        a, s0, s1 = nonzero(), nonzero(), nonzero()
        assert (fu.at()*a+fv.at())/gv.at() == l*l*a+l*b0
        # S1 [[l,b],[0,1/l]] S0^-1 in the upper right entry.
        b_new = fv.at()-s0*fu.at()+s1*(gv.at()-s0*gu.at())
        assert b_new == b0-l*s0+s1/l
        assert l*l*(a+s0)+l*b_new == l*l*a+l*b0+s1
        n += 1
    check_result("symplectic jets and slope transport", n)


def shear_and_density():
    n = 0
    for _ in range(400):
        # Finite-past Taylor coefficients of orders >=3. Check summation
        # and recurrence by independent computations.
        m = rng.randint(3, 7)
        ls = [1+abs(nonzero(4)) for _ in range(7)]
        bs = [nonzero(5) for _ in ls]
        a = F(0)
        for l, b in zip(ls, bs):
            a1 = (l*l*a-l*b)/l**m
            assert b-l*a+a1*l**m/l == 0
            a = a1
        pref, direct = F(1), F(0)
        for l, b in zip(reversed(ls), reversed(bs)):
            term = -pref**2*l*b/(pref*l)**m
            assert abs(term) <= abs(b)/(pref*l)
            direct += term
            pref *= l
        assert direct == a
        # Cubic remainder under repeated recentering and dilation.
        assert (pref**2)/(pref**m) <= 1/pref
        # Height errors and their geometric bound.
        shrink = F(rng.randint(1, 8), 10)
        assert sum(shrink**k for k in range(10)) == (1-shrink**10)/(1-shrink)
        # Implicit chart: U = s + A(s)v, V = t + z*u*t^2.
        # At t=0, log area differentiated in t gives A'(s)+2zs.
        s, z, k, j = nonzero(), nonzero(), nonzero(), nonzero()
        A, Ap = k*s+j*s**3, k+3*j*s*s
        assert (Ap+2*z*s)-k == 3*j*s*s+2*z*s
        # Remove an arbitrary affine function by a second difference.
        def template(x):
            return k+3*j*x*x+2*z*x
        assert template(s)-2*template(0)+template(-s) == 6*j*s*s
        # Exact determinant of a general pair of implicit graph equations.
        U_s, V_t, U_v, V_u = nonzero(), nonzero(), nonzero(), nonzero()
        d = 1-U_v*V_u
        if d:
            ux, uy = U_s/d, U_v*V_t/d
            vx, vy = V_u*U_s/d, V_t/d
            assert ux-U_v*vx == U_s and uy-U_v*vy == 0
            assert vx-V_u*ux == 0 and vy-V_u*uy == V_t
            assert ux*vy-uy*vx == U_s*V_t/d
        n += 1
    check_result("shear series, dilation, product chart and affine removal", n)



def block_codes_and_couplings():
    # Kraft bound on a nonuniform coding, including absent labels.
    n = 0
    for law in ((F(1, 2), F(1, 3), F(1, 6)),
                (F(1, 5), F(3, 5), F(1, 5))):
        probs = [F(1)]
        for length in range(1, 7):
            probs = [p*q for p in probs for q in law]
            assert sum(probs) == 1
            for i, t in enumerate(sorted(probs, reverse=True), 1):
                assert i*t <= 1
                n += 1
    # In a finite Hilbert model, every nonzero inner product defines
    # an edge. Compare the weighted Hall inequalities and transport.
    for mask in range(1 << 9):
        neigh = [set(j for j in range(3) if mask & (1 << (3*i+j)))
                 for i in range(3)]
        lhs, rhs = [1, 2, 1], [2, 1, 1]
        hall = True
        for I in range(8):
            selected = [i for i in range(3) if I >> i & 1]
            J = set().union(*(neigh[i] for i in selected))
            hall &= sum(lhs[i] for i in selected) <= sum(rhs[j] for j in J)
        transport = any([choice.count(j) for j in range(3)] == rhs
                        for choice in product(neigh[0], neigh[1], neigh[1], neigh[2]))
        assert hall == transport
        n += 1
    # Rational orthogonal projections on a non-coordinate basis.
    for x, y in product(range(-4, 5), repeat=2):
        if not (x or y):
            continue
        a, b = F(3, 5), F(4, 5)
        r, s = a*x+b*y, -b*x+a*y
        rows, cols = [(x, 0), (0, y)], [(a*r, b*r), (-b*s, a*s)]
        dot = lambda p, q: p[0]*q[0]+p[1]*q[1]
        for I in ((0,), (1,), (0, 1)):
            J = [j for j in range(2) if any(dot(rows[i], cols[j]) for i in I)]
            m = sum(dot(rows[i], rows[i]) for i in I)
            assert m == sum(dot(rows[i], cols[j]) for i in I for j in J)
            assert m <= sum(dot(cols[j], cols[j]) for j in J)
        n += 1
    check_result("block probabilities, matching and coherent overlaps", n)


def paths():
    n = 0
    for length in range(2, 9):
        for slopes in product((0, 1, 2), repeat=length):
            f = [0]+list(accumulate(slopes))
            g = [0]+list(accumulate(2-i for i in reversed(slopes)))
            assert f[-1]+g[-1] == 2*length
            for t in range(length+1):
                assert g[t] == 2*t-f[-1]+f[length-t]
                assert f[t]+g[-1]-g[length-t] == 2*t
                # Schur exponent after squaring. Units are 1/(2*length).
                assert -2*length+(2*t-g[t])+(2*length-f[-1]+f[length-t]) == 0
            for t in range(1, length//2+1):
                U, V = f[2*t]-f[t], f[t]
                assert abs(V-U) == abs(2*f[t]-f[2*t])
                tail = f[-1]-f[length-t]
                if V+tail >= 2*t:
                    assert max(0, 2*t-U-tail) <= abs(V-U)
            # If the two endpoints are complementary and the initial one
            # has positive slope, it cannot propagate with slope one to 1.
            if slopes[0]+slopes[-1] == 2 and slopes[0] > 0:
                assert slopes[-1] < 2 and g[1] == slopes[0]
            if 0 < f[-1] < 2*length:
                z = [2*f[i]-i for i in range(length+1)]
                for l in range(length):
                    j = min(range(l, length+1), key=z.__getitem__)
                    assert all(2*(f[k]-f[j]) >= k-j for k in range(j, length+1))
            n += 1
    for length in range(2, 9):
        for a in product(range(2), repeat=length):
            # Extending by complementary increments gives a stationary
            # cyclic law satisfying the equality model at every origin.
            b = a+tuple(1-i for i in a)
            seq = b+b+b
            for t in range(1, length//2+1):
                past = sorted((sum(seq[i:i+t]), sum(seq[i-t:i]))
                              for i in range(length, 3*length))
                shifted = sorted((sum(seq[i+t:i+2*t]), sum(seq[i:i+t]))
                                 for i in range(2*length))
                assert past == shifted
                for i in range(length, 3*length):
                    assert sum(seq[i-t:i])+sum(seq[i+length-t:i+length]) == t
            n += 1
    check_result("path reversal, paired excesses, short windows, minimum rule", n)


def exponents():
    n = 0
    for d in (30, 47, 74, 101):
        for a0 in range(1, d):
            for e0 in range(1, min((a0-1)//2, (d-a0-1)//5)+1):
                a, ell, alpha = F(a0, d), F(e0, d), F(3, 4)
                b = a+ell
                assert 2*ell < a and a+5*ell < 1
                assert alpha*a > ell
                assert alpha*(1-b) > 3*ell
                assert a+(1-b)*(1+alpha)-1 == alpha*(1-b)-ell > 2*ell
                assert 1-a == 1-b+ell
                for density in (0, F(1, 5), F(1, 2), F(6, 7), 1):
                    inc = density*ell
                    inc_other = ell-inc
                    assert inc_other >= 0
                    # Exponent of W D' is that of D / M.
                    assert (1-a)-inc_other == (1-b)+inc
                    assert a*(1+alpha) > b
                for tau in (ell, ell/2, ell/8):
                    a1, l1 = tau/2, tau/6
                    assert a1+l1 == 2*tau/3 < tau
                    assert 2*l1 < a1 and a1+5*l1 < 1
                    assert alpha*(1-b) > tau
                    assert 6*l1 == tau
                n += 1
    for j in range(5, 80):
        delta = F(1, 8*j)
        r = 1-4*delta
        loss = (1+3*delta)*r/2
        sigma = (loss+F(1, 2))/2
        assert loss < sigma < F(1, 2)
        assert 2-2*sigma > 1
        # The fixed Sobolev/remainder overhead can be beaten by N.
        N = 1+int(F(14)/(1-2*sigma))
        assert N*(1-2*sigma)-4 > 10
        # Two amplitude derivatives for Sobolev embedding, three for
        # the 4D Fourier L1 remainder. Include division by h.
        assert N*(1-2*sigma)-1-5*sigma > 10
        for order in (0, 1, 7):
            for m in (0, N, 2*N+3):
                # m derivatives on the exotic symbol, the rest on the wave.
                left = N-1-m*sigma + order*(1-2*sigma)-(2*N+5-m)*sigma
                assert left == (N+order)*(1-2*sigma)-1-5*sigma
        for order in range(1, 14):
            for l in range(1, order+1):
                for m in (0, 2, 5):
                    assert m+(l+1)+2*(order-l) <= m+2*order
                    assert order-2*order*loss > order*(1-2*sigma)
                    assert 2*l >= l+1
        # Schur losses disappear as the Hölder exponent increases.
        alpha = 1-F(1, j)
        assert 2*alpha > 1 and (1+alpha)*(1-F(1, 5)) > 1
        assert (1-r)*(1-alpha) == 4*delta/j
        n += 1
    for i, j in product(range(1, 15), repeat=2):
        c = F(i, i+j)
        theta = (1/c-1)/2
        endpoint = F(j, i+j)
        v = min(endpoint/4, (1-endpoint)/(10*(1+theta)))
        start, width = endpoint-v, (1+theta)*v
        assert c*width < v and start+width > endpoint
        if 2*width >= start:
            v = min(v, endpoint/(4*(1+theta)))
            start, width = endpoint-v, (1+theta)*v
        assert 2*width < start and start+5*width < 1
        assert c*width < v and start+width > endpoint
        n += 1
    check_result("midpoint calculus, moments, reverse scales and continuation", n)


def graphs():
    n = 0
    base = range(5)
    families = [set(s) for k in range(1, 4) for s in combinations(base, k)]
    def sub(A, B):
        return {i-j for i in A for j in B}
    for A, B, C in product(families, repeat=3):
        assert len(sub(A, C))*len(B) <= len(sub(A, B))*len(sub(B, C))
        n += 1
    for _ in range(384):
        u, v, v1, u1, w, z = [nonzero() for _ in range(6)]
        p, q = abs(nonzero()), abs(nonzero())
        pivot = u+p*v
        assert (u+p*v1)-(u1+p*v1)+(u1+p*v) == pivot
        assert (w+q*z)-(w-u)-(q/p)*(p*z+v) == u-(q/p)*v
        # The partner test in the fourth moment.
        assert p*((u-u1)+(q/p)*(v-v1)) == (p*u+q*v)-(p*u1+q*v1)
        n += 1
    # Check both the three-term counting device and the minimal-growth
    # translate inequality on non-interval and interval examples.
    for A, C in product(families, repeat=2):
        candidates = (set(s) for k in range(1, len(A)+1)
                      for s in combinations(sorted(A), k))
        P = min(candidates, key=lambda s: F(len(sub(s, C)), len(s)))
        ratio = F(len(sub(P, C)), len(P))
        assert len(sub(C, {-i for i in C})) <= ratio**2*len(P)
        for W in ({0}, {1, 3, 8}, {-1, 0, 4, 7}):
            minusW = {-i for i in W}
            assert len(sub(sub(P, C), minusW)) <= ratio*len(sub(P, minusW))
        n += 1
    assert F(1, 3*11)-F(1, 11**2) < F(1, 4*11)
    for K in range(12, 129):
        assert F(1, K)-F(1, K**2) >= F(1, 2*K)
        assert F(1, 2*K)-F(1, K**2) >= F(1, 3*K)
        assert F(1, 3*K)-F(1, K**2) >= F(1, 4*K)
        assert F(1, K**38)*4*K**2 <= F(1, K**30)
        assert F(1, K**3)-F(1, K**20) >= F(1, K**4)
        assert F(1, K**6)-F(1, K**19)-F(1, K**8) >= F(1, 2*K**6)
        assert (F(1, K**9)-F(1, K**10))/K**40 >= F(1, 2*K**49)
        n += 1
    check_result("graph witnesses, triangle and doubling inequalities", n)


def bands():
    n = 0
    # Exact branch loss if each k levels lose at least one child.
    for k in range(2, 9):
        for depth in range(1, 12):
            m = (2**k-1)**depth
            assert m < 2**(k*depth)
            assert m*(2**k-1) < m*2**k
            n += 1
    # Removing a level band around any offset of s^2+ms must leave
    # a macroscopic hole. Test the unbounded affine direction as well.
    for m, d in product((-1000, -9, -1, 0, 1, 7, 1000), range(-15, 16)):
        def low(x):
            return x*x+m*x-F(d, 8)
        # A rational subdivision, with a rigorous derivative bound.
        assert any(abs(low(F(k, 128))) > F(1, 32)+F(abs(m)+2, 128)
                   for k in range(-127, 128))
        n += 1
    for d in range(2, 32):
        c = F(1, d)
        gamma, delta = c/12, c/10
        sigma = c/3
        assert 2*gamma < sigma and gamma < sigma/3
        assert c-gamma-delta > c/4
        L = 10*d
        assert F(2, L) < c/4
        n += 1
    check_result("porous bands, inverse-theorem count and affine tests", n)


def local_geometry():
    # ds^2 = dr^2 + r^4 dw^2. The two Jacobi solutions along a
    # meridian are r^2 and 1/r. This is a patch, not a closed metric.
    n = 0
    for a, b in combinations(range(8, 24), 2):
        r, R = F(a, 8)**2, F(b, 8)**2
        def data(t):
            f, df, ddf = t*t, 2*t, 2
            g, dg, ddg = 1/t, -1/t**2, 2/t**3
            curvature = -ddf/f
            assert curvature < 0 and ddg+curvature*g == 0
            assert f*dg-df*g == -3
            rp, rm = df/f, dg/g
            assert rp > 0 > rm and rp-rm == 3/t
            assert -2/t**2 == -rp**2-curvature
            assert 1/t**2 == -rm**2-curvature
            return f, g, rp-rm, curvature
        f, g, D, k = data(r)
        fp, gp, DP, kp = data(R)
        assert k < kp
        # exp(integral rho dr) = (R/r)^(3/2) = (b/a)^3.
        factor = F(b, a)**3
        assert factor**2 == (R/r)**3
        assert (fp/f)**2*DP/D == factor**2
        assert (gp/g)**2*DP/D == 1/factor**2
        n += 1
    # Resonant shear f=l*u*exp(k*u*v), g=v/(l*exp(k*u*v)).
    # On u=0, c(0,v)=k*v^2*log_l(v) solves the slope equation.
    # Retain the two rational coefficients of 1 and 1/log(l) in c_v/v.
    for l, k, j in product((2, 3, 7), (F(-2, 3), F(3, 7)), range(1, 51)):
        v = F(1, l**j)
        c = -k*j*v*v
        new_c = (-k*v*v/l+c/l)/l
        assert new_c == -k*(j+1)*(v/l)**2
        # The determinant at general p=k*u*v is (1+p)(1-p)+p^2.
        p = k*v*j
        assert (1+p)*(1-p)+p*p == 1
        bpp = 2*l*k
        q_now, q_next = (-2*k*j, k), (-2*k*(j+1), k)
        assert (q_now[0]-bpp/l, q_now[1]) == q_next
        # A(u)=k*u^2*log_l(|u|) on the horizontal axis.
        assert k*(l*v)**2*(1-j) == l*l*c + l*(l*k*v*v)
        assert abs(q_next[0]) > abs(q_now[0])
        n += 1
    check_result("local variable curvature, Jacobi fields and resonant shear", n)
    n = 0
    for i, j, t in product(range(1, 9), range(2, 11), range(1, 8)):
        x, y1, y2, k = -F(i, 3), F(j, 2), F(j, 2)+F(t, 7), F(t, 2)
        # At the top of a hyperbolic semicircle. The x derivative
        # of the dy coefficient minus the y derivative of the dx term.
        dx_bar = F(1, 2)
        height = (y1-x)/2
        assert dx_bar/(k*height) == 1/(k*(y1-x))
        J = (dx_bar+dx_bar)/(2*k*height**2)
        assert J == 2/(k*(y1-x)**2)
        D = 2/(y2-x)-2/(y1-x)
        assert D < 0 and abs(D) == 2*(y2-y1)/((x-y1)*(x-y2))
        # Positive-mass component restriction and mixing of lower bounds.
        w, a, b = F(i, i+j), F(t, 9), F(j, 11)
        e, d = F(1, i+2), F(1, j+3)
        lhs = w*(F(1, 2)+e)*a+(1-w)*(F(1, 2)+d)*b
        assert lhs >= (F(1, 2)+min(e, d))*(w*a+(1-w)*b)
        n += 1
    check_result("constant component area and finite component mixtures", n)


def saturated_moment():
    # Phi=2*pi*x*y, h=2^(-32m), both sets are the complete spacing
    # 2^(-16m) grid. The critical scale 1/2 is crossed in the parent.
    from collections import Counter
    n = 0
    for m in range(1, 9):
        h, N = F(1, 2**(32*m)), 2**(16*m)
        R, S = F(1, 2**(15*m)), F(1, 2**(17*m))
        D, Dp, s = h/S, h/R, S/R
        A, M = 2**(15*m), 2**m
        W, Q = 1/(s*M), A
        assert h*N*N == 1 and A*M == N
        assert D == R and Dp == S and M == W and Q*W == N
        assert R*N == M and S*N == F(1, M)
        assert Q*W*Dp == Q*D/M
        # The normalized centers, with parent origin shifted by R/2.
        U = [F(j, M)+s/2-F(1, 2) for j in range(M)]
        assert min(v-u for u, v in zip(U, U[1:])) >= s
        # Orthogonality on one D-cell is exact. A nonzero difference
        # has an integer, nonzero number of cycles on that interval.
        counts = Counter(i+j for i in range(M) for j in range(M))
        assert all((D*k/(N*h)).denominator == 1 for k in counts if k)
        assert len(counts) == 2*M-1 == len(set(u+v for u in U for v in U))
        assert sum(counts.values()) == M*M
        energy = sum(v*v for v in counts.values())
        assert 3*energy == 2*M**3+M
        avg = F(energy, M**4)
        assert F(2, 3*M) < avg <= F(1, M)
        # Full coherence at grid points with asymmetric offsets.
        for i, j in ((0, N-1), (N-2, N-3), (A-1, M+1)):
            assert F(i, N)*F(j, N)/h == i*j
        # f=g=min(t,1/2) obey the path equalities. A strict gain
        # would be false here. The slope ratio is identically one.
        f = lambda t: min(t, F(1, 2))
        for i in range(33):
            t = F(i, 32)
            assert f(t) == t-f(1)+f(1-t)
        assert f(F(17, 32))-f(F(15, 32)) == F(1, 32)
        assert 1 < M < 1/s
        n += 1
    check_result("exact paired fourth moment at the Fourier grid obstruction", n)


def surface_checks():
    frame_and_entropy()
    local_geometry()
    phase_and_reconstruction()
    symplectic_jets()
    shear_and_density()
    block_codes_and_couplings()
    paths()
    exponents()
    graphs()
    saturated_moment()
    bands()


def directions_and_clock():
    # Angle change in projective Jacobi coordinates, including vertical.
    n = 0
    for j, k, K in product(range(-5, 6), range(-7, 8), range(-8, 9)):
        if not (j or k):
            continue
        jp, kp = k, -K*j
        angle = F(j*kp-k*jp, j*j+k*k)
        assert angle == -K*F(j*j, j*j+k*k)-F(k*k, j*j+k*k)
        if j == 0:
            assert angle == -1
        else:
            r = F(k, j)
            assert angle*(1+r*r) == -K-r*r
        if k*k >= (2*abs(K)+1)*j*j:
            assert angle <= -F(1, 2)
        n += 1
    check_result("Jacobi angle and one-signed vertical crossing", n)

    # Slopes may have identical signs, either zero or opposite signs.
    n = 0
    for a, b in combinations(range(-6, 7), 2):
        for K in range(-6, 7):
            r, t = F(b, 3), F(a, 3)
            ds = (-r*r-K)-(-t*t-K)
            gap = r-t
            assert ds/gap == -r-t
            assert r+ds/(2*gap) == gap/2 > 0
            assert t+ds/(2*gap) == -gap/2 < 0
            n += 1
    check_result("balanced rates including equal-sign and zero slopes", n)

    # Rational parametrization of (sin(8t),cos(8t)), including four quadrants.
    # Work with j_± / exp(±B) after squaring or taking log derivatives.
    values = {(F(0), F(-1))}
    for p, q in product(range(-13, 14), range(1, 15)):
        values.add((F(2*p*q, p*p+q*q), F(q*q-p*p, p*p+q*q)))
    cases = {}
    for sn, cs in sorted(values):
        assert sn*sn+cs*cs == 1
        w, dw, ddw = 1+sn/2, 4*cs, -32*sn
        assert F(1, 2) <= w <= F(3, 2)
        # B'=1-(-8 sin(8t))/16.
        assert 1+8*sn/16 == w
        K = -w*w+ddw/(2*w)-3*dw*dw/(4*w*w)
        center = -dw/(2*w)
        dcenter = -ddw/(2*w)+dw*dw/(2*w*w)
        rp, rm = center+w, center-w
        assert dcenter+dw+rp**2 == -K == dcenter-dw+rm**2
        assert (rm-rp)/w == -2
        assert rp+dw/(2*w) == w and rm+dw/(2*w) == -w
        cases[sn, cs] = (K, rp, rm, w)
    assert cases[0, 1][:3] == (-13, -1, -3)
    assert cases[0, -1][:3] == (-13, 3, 1)
    assert cases[-1, 0][0] == F(127, 4)
    check_result("smooth mixed-sign Jacobi coefficient and Wronskian", len(cases))

    # Independently reconstruct a fundamental matrix from two pairs of
    # solutions with Wronskian -2. Use arbitrary positive rational values
    # of exp(B1-B0), then verify its action and its determinant.
    def mm(A, B):
        return tuple(tuple(sum(A[i][k]*B[k][j] for k in (0, 1))
                           for j in (0, 1)) for i in (0, 1))
    def det(A):
        return A[0][0]*A[1][1]-A[0][1]*A[1][0]
    def inv(A):
        (a, b), (c, d) = A
        return ((d/det(A), -b/det(A)), (-c/det(A), a/det(A)))
    def jac(sq, center, expB):
        plus, minus = expB/sq, 1/(expB*sq)
        return ((plus, minus), ((center+sq*sq)*plus, (center-sq*sq)*minus))
    for _ in range(240):
        roots = [abs(nonzero(6)) for i in range(3)]
        centers = [nonzero() for i in range(3)]
        factors = [1+abs(nonzero(5)) for i in range(2)]
        states = [jac(s, a, e) for s, a, e in
                  zip(roots, centers, (F(1), factors[0], factors[0]*factors[1]))]
        frames = [jac(s, a, F(1)) for s, a in zip(roots, centers)]
        assert all(det(A) == -2 for A in states+frames)
        transfers = [mm(states[j+1], inv(states[j])) for j in (0, 1)]
        assert mm(transfers[1], transfers[0]) == mm(states[2], inv(states[0]))
        for i, H in enumerate(transfers):
            q = factors[i]
            assert det(H) == 1
            assert mm(mm(inv(frames[i+1]), H), frames[i]) == ((q, 0), (0, 1/q))
    check_result("two-interval Jacobi transfer and balanced conjugation", 240)


def contact_connection():
    # Work in coordinates (x,y,T). For a one-form b, wedge(b,d alpha)
    # in the coordinate volume is b_T*Omega. Check after arbitrary linear
    # changes of basis using ordinary 3 by 3 determinants.
    def det(a, b, c):
        return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
                   for i in range(3))
    def add(*terms):
        return tuple(sum(t*v[i] for t, v in terms) for i in range(3))
    n = 0
    for _ in range(384):
        dx, dy, dt = (tuple(nonzero(5) for _ in range(3)) for _ in range(3))
        if not det(dx, dy, dt):
            continue
        Omega, T, U = nonzero(), nonzero(), nonzero()
        ax, ay, at = nonzero(), nonzero(), -abs(nonzero())
        lx, ly, lxy = nonzero(), nonzero(), nonzero()
        # alpha=dT+T0 dx+U0 dy, d alpha=Omega dx^dy. a=log A, l=log J.
        alpha = add((1, dt), (T, dx), (U, dy))
        beta = add((ax-lx, dx), (ay, dy), (at, dt))
        vol = Omega*det(alpha, dx, dy)
        assert Omega*det(beta, dx, dy) == at*vol
        # d beta=-d(l_x) wedge dx and alpha wedge d beta.
        dlx = add((nonzero(), dx), (lxy, dy))
        assert -det(alpha, dlx, dx) == (lxy/Omega)*vol
        # Signed derivative changes, with independent first and second jets.
        p, q, dp, dq = [nonzero() for _ in range(4)]
        X, Y = add((p, dx)), add((q, dy))
        lx2, ly2 = (lx-dp/p)/p, (ly-dq/q)/q
        ax2 = (ax-dp/p)/p
        assert add((ax2-lx2, X), (ay/q, Y), (at, dt)) == beta
        assert add((lx2, X), (ly2, Y)) == add((lx-dp/p, dx), (ly-dq/q, dy))
        assert (lxy/(p*q))/(Omega/(p*q)) == lxy/Omega
        n += 1
    check_result("contact wedge signs and connection under relabeling", n)

    # Direct derivative quotient for J=2/(k(y-x)^2), with orientation
    # changes. The derivative of a ratio is averaged on an actual band.
    n = 0
    for d, j, m in product(range(1, 9), range(1, 11), range(1, 8)):
        k, x, y = F(d, 4), -F(j, 3), F(m, 5)
        r = y-x
        J, Jx, Jy, Jxy = 2/(k*r**2), 4/(k*r**3), -4/(k*r**3), -12/(k*r**4)
        mixed = (J*Jxy-Jx*Jy)/J**2
        assert mixed/J == -k
        y2 = y+F(1, j)
        ratio_deriv = 2/(y2-x)-2/(y-x)
        assert 2/(y2-x)**2 <= -ratio_deriv/(y2-y) <= 2/(y-x)**2
        n += 1
    check_result("mixed log derivative and two-endpoint slope bounds", n)


def midpoint_and_remainders():
    # Two windows with different origins. All block times used together
    # must fit a single window after the joint centering in section 3.1.
    n = 0
    for length, step in product(range(12, 43), (1, 2, 3)):
        for t in range(1, length//2):
            def blocks(x, y):
                return [i*step for i in range(x//step, (y-1)//step+1)]
            for lo, hi in ((0, length), (-length, 0), (-t, t), (-t, 0)):
                times = blocks(lo, hi)
                midpoint = F(lo+hi, 2)
                assert max(abs(s-midpoint) for s in times) <= F(hi-lo, 2)+step
                assert max(times)-min(times) <= length+step
            # For sufficiently fine blocking, two whole windows cannot fit.
            assert max(blocks(-length, length))-min(blocks(-length, length)) > length+step
            n += 1
    check_result("centering, partial blocks and span exclusion", n)

    # In the expansion after conjugating by a wave, p spatial increments
    # pair with p powers of h. Every nonlinear phase factor costs 1/h
    # but consumes at least two increments. Bound derivatives on the wave.
    n = 0
    for p in range(1, 38):
        for nonlinear in range(p//2+1):
            for symbol_order in range(4):
                k = symbol_order+p-nonlinear
                amp_derivs = p-2*nonlinear
                assert amp_derivs <= k
                if k > 1:
                    assert amp_derivs <= 2*(k-1)
                n += 1
    # Schur tail exponents in (17) tend to zero for each fixed split.
    for j in range(3, 44):
        a = 1-F(1, j)
        for u in range(1, j):
            t = F(u, j)
            assert (1-t)*(1-a) < F(1, j)
            assert (1-t)+t == 1
            n += 1
    check_result("stationary-phase derivative counts and Schur losses", n)


def alignment_and_partners():
    # Test every 4-by-3 sign matrix with nonzero total. Some rows may
    # cancel. Any set of selected output cells retains a lower bound
    # proportional to the number of aligned rows in those cells.
    n = 0
    for M in product((-1, 1), repeat=12):
        total = sum(M)
        if not total:
            continue
        sign = 1 if total > 0 else -1
        scores = [sign*sum(M[3*i:3*i+3]) for i in range(4)]
        cutoff = F(abs(total), 8)
        good = {i for i, v in enumerate(scores) if v >= cutoff}
        assert 2*sum(scores[i] for i in good) >= abs(total)
        for cells in ({0}, {1}, {0, 1}):
            rows = [i for i in good if i//2 in cells]
            result = sign*sum(sum(M[3*i:3*i+3]) for i in rows)
            assert result >= len(rows)*cutoff
        n += 1
    check_result("exhaustive aligned row restrictions before reversal", n)
    # Extract a dense graph from a near-energy count. Disjoint partner
    # sets of separated values force the output packing bound in section 6.
    n = 0
    for _ in range(160):
        A = sorted(rng.sample(range(-9, 10), rng.randint(2, 9)))
        B = sorted(rng.sample(range(-9, 10), rng.randint(2, 9)))
        lam = abs(nonzero(5))
        tolerance = F(rng.randint(1, 9), 4)
        scores = [u+lam*v for u, v in product(A, B)]
        partners = [{j for j, t in enumerate(scores) if abs(w-t) <= tolerance}
                    for w in scores]
        energy = sum(map(len, partners))
        lower = F(energy, 2*len(scores))
        good = [i for i, P in enumerate(partners) if len(P) >= lower]
        assert sum(len(partners[i]) for i in good)*2 >= energy
        assert all(len(P) <= len(A)*(1+int(2*tolerance/lam)) for P in partners)
        packed, used = [], set()
        for i in good:
            if all(abs(scores[i]-scores[j]) > 2*tolerance for j in packed):
                assert not partners[i] & used
                packed.append(i)
                used.update(partners[i])
        assert lower*len(packed) <= len(used) <= len(scores)
        assert all(min(abs(scores[i]-scores[j]) for j in packed) <= 2*tolerance
                   for i in good)
        n += 1
    check_result("dense edges, disjoint partner sets and packing", n)


def fixed_width():
    # On R^2 let U be a small rational rotation. Estimate the entire
    # expectation change, before any partition, via Cauchy-Schwarz.
    # The four-point observation is stochastic after taking squared norms.
    n = 0
    for j in range(2, 34):
        t = F(1, j)
        c, s = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        assert c*c+s*s == 1
        for a in (F(-1), F(0), F(1, 3), F(3, 4)):
            x, y = (1-a*a)/(1+a*a), 2*a/(1+a*a)
            u, v = c*x-s*y, s*x+c*y
            err2 = (u-x)**2+(v-y)**2
            assert err2 == 4*t*t/(1+t*t) <= 4*t*t
            def weights(r, z):
                return (r*r/2, z*z/2, (3*r+4*z)**2/50, (4*r-3*z)**2/50)
            p, q = weights(x, y), weights(u, v)
            assert sum(p) == sum(q) == 1
            variation = sum(abs(l-r) for l, r in zip(p, q))
            assert variation**2 <= 4*err2
            # Simultaneously translating a normalized test costs <= 4/j.
            for signs in product((-1, 1), repeat=4):
                assert abs(sum(b*(l-r) for b, l, r in zip(signs, p, q))) <= 4*t
            for pieces in (2, 19, j*j+1):
                assert sum(pieces*abs(l/pieces-r/pieces)
                           for l, r in zip(p, q)) == variation
            n += 1
    check_result("common translation of a whole test at small fixed width", n)
    n = 0
    for N, m0, B0 in product(range(1, 12), range(1, 6), range(1, 6)):
        m, B, b = F(m0, 17), F(B0, 2), F(3, 31)
        # Choose a rational sqrt(xi) strictly below the threshold.
        root = m/(N*(2*m+B))
        xi = root**2
        assert 0 < xi < 1 and N*xi*(m+B/2) <= m/2
        global_width = b*root/2
        assert global_width/(root/2) == b
        for count in range(N+1):
            bad = count*xi
            good = 1-bad
            assert good*m-bad*B/2 >= m/2
            for D in (B, B/2, B/3):
                assert D/2+m/2 >= (F(1, 2)+m/(2*B))*D
            n += 1
    check_result("component threshold and surviving uniform width", n)


def main():
    directions_and_clock()
    contact_connection()
    surface_checks()
    midpoint_and_remainders()
    alignment_and_partners()
    fixed_width()
    print("All", sum(counts.values()), "finite cases passed in", len(counts), "groups.")
    print("Analytic estimates, external theorems and the limit argument are outside this check.")


if __name__ == "__main__":
    main()
