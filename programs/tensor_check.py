"""Exact check of the matrix used in the paper, from the definition of the operator.

Q_BR = sum over ALL ten triples I<J<K of eps(IJK) [J_IJ^2, J_JK^2], with eps(IJK) the sign of det(e_I, e_J, e_K) for the
integer tangent vectors below.  The operator is built on the full tensor product of the five spins (weight zero part) and
restricted to the kernel of the total spin.  Nothing is eliminated and no recoupling theory is used.  All arithmetic is
rational.  The characteristic polynomial is compared with the one of the tridiagonal matrix of the paper.
Python standard library only.  Usage: python3 tensor_check.py
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial

E = [(0, 0, -1), (1, 0, 0), (-1, -1, 2), (-1, 1, 1), (0, 1, 0)]


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def signs(vectors):
    out = {}
    for t in combinations(range(len(vectors)), 3):
        d = det3(*[vectors[i] for i in t])
        out[t] = (d > 0) - (d < 0)
    return out


def four_dot(v, a, b, d):
    """4 J_a.J_b on a sparse vector. Basis |k_1..k_N>, 2m = d-2k, J-|k> = |k+1>, J+|k> = k(d-k+1)|k-1>: integer matrix."""
    out = {}
    for s, c in v.items():
        w = c * (d[a] - 2 * s[a]) * (d[b] - 2 * s[b])
        if w:
            out[s] = out.get(s, 0) + w
        for p, m in ((a, b), (b, a)):
            if s[p] > 0 and s[m] < d[m]:
                t = list(s)
                t[p] -= 1
                t[m] += 1
                t = tuple(t)
                out[t] = out.get(t, 0) + 2 * c * s[p] * (d[p] - s[p] + 1)
    return {s: c for s, c in out.items() if c}


def invariants(d):
    """Basis of the kernel of the total J+ in the weight zero space, with the list of free coordinates."""
    tot = sum(d)
    states = [s for s in product(*[range(x + 1) for x in d]) if 2 * sum(s) == tot]
    rows = {}
    for s in states:
        for a in range(len(d)):
            if s[a]:
                t = s[:a] + (s[a] - 1,) + s[a + 1:]
                rows.setdefault(t, {})[s] = F(s[a] * (d[a] - s[a] + 1))
    piv = {}
    for r in rows.values():
        r = dict(r)
        for p in sorted(set(r) & set(piv)):
            c = r.get(p, 0)
            if c:
                for s, x in piv[p].items():
                    y = r.get(s, 0) - c * x
                    if y:
                        r[s] = y
                    else:
                        r.pop(s, None)
        while r:
            q = min(r)
            if q not in piv:
                c = r[q]
                piv[q] = {s: x / c for s, x in r.items()}
                break
            c = r[q]
            for s, x in piv[q].items():
                y = r.get(s, 0) - c * x
                if y:
                    r[s] = y
                else:
                    r.pop(s, None)
    free = [s for s in states if s not in piv]
    basis = []
    for f in free:
        v = {f: F(1)}
        for p in sorted(piv, reverse=True):
            x = -sum((c * v[s] for s, c in piv[p].items() if s != p and s in v), F(0))
            if x:
                v[p] = x
        basis.append(v)
    return states, free, basis


def restricted(d, vectors):
    """Matrix of Q_BR on the invariants, exact."""
    eps = signs(vectors)
    states, free, basis = invariants(d)
    cols = []
    for v in basis:
        w = {}
        for (i, j, k), e in eps.items():
            if e == 0:
                continue
            # [J_IJ^2, J_JK^2] = 4 [J_I.J_J, J_J.J_K] = (1/4) [4 J_I.J_J, 4 J_J.J_K]
            for sg, x in ((e, four_dot(four_dot(v, j, k, d), i, j, d)), (-e, four_dot(four_dot(v, i, j, d), j, k, d))):
                for s, c in x.items():
                    w[s] = w.get(s, 0) + F(sg, 4) * c
        coef = [w.get(f, F(0)) for f in free]
        chk = {}
        for c, b in zip(coef, basis):
            for s, x in b.items():
                chk[s] = chk.get(s, 0) + c * x
        assert all(chk.get(s, 0) == w.get(s, 0) for s in set(chk) | set(w))   # invariants are mapped to invariants
        cols.append(coef)
    n = len(free)
    return len(states), [[cols[j][i] for j in range(n)] for i in range(n)]


def charpoly(M):
    """Faddeev-LeVerrier; coefficients from x^n down to x^0."""
    n = len(M)
    c, A = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        for i in range(n):
            A[i][i] += c[-1]
        A = [[sum(M[i][l] * A[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(A[i][i] for i in range(n)) / k)
    return c


def path_poly(n):
    """det(x - i 4 Q) for the tridiagonal matrix of the paper; squared entries of Q are p_s^2 and r_k^2."""
    b = []
    for s in range(1, n + 1):
        b.append(F(s * s * (n + 1 - s) * (n + 1 + s), 4))
        if s < n:
            b.append(F(s * (s + 1) * (n - s) * (n + 1 + s)))
    p0, p1 = [F(1)], [F(1), F(0)]
    for t in b:
        q = p1 + [F(0)]
        for i, x in enumerate(p0):
            q[i + 2] += 16 * t * x
        p0, p1 = p1, q
    return p1


def divides(p, q):
    q = list(q)
    while len(q) >= len(p):
        c = q[0] / p[0]
        for i, x in enumerate(p):
            q[i] -= c * x
        q.pop(0)
    return not any(q)


if __name__ == "__main__":
    e = signs(E)
    s = lambda i, j, k: e[(i, j, k)] - e[(i, j, 4)] + e[(i, k, 4)] - e[(j, k, 4)]
    sig = (s(0, 1, 2), s(0, 1, 3), s(0, 2, 3), s(1, 2, 3))
    print("signs", {"".join(str(i + 1) for i in t): v for t, v in e.items()}, "sigma", sig)
    ok = sig == (4, 2, 2, 0)
    for n in range(2, 6):
        m, M = restricted((1, n - 1, n, n, n), E)
        cp = charpoly(M)
        dt = F(16 ** n * factorial(n) ** 2 * factorial(2 * n + 1), 4 ** n * (n + 1))
        good = len(M) == 2 * n and cp == path_poly(n) and cp[-1] == dt
        ok = ok and good
        print("n =", n, " weight zero space", m, " intertwiners", len(M), " characteristic polynomial and determinant equal:", good, flush=True)
    m, M = restricted((1, 1, 2, 2, 1, 1), E + [(0, 1, 0)])
    good = divides(path_poly(2), charpoly(M))
    ok = ok and good
    print("six edges, the last two with a common tangent: polynomial of n = 2 divides:", good)
    print("ALL CHECKS PASSED" if ok else "FAILED")
