"""Exact check of the closed forms and of the bounds for n = 2..60, and the table of the paper.
Rational arithmetic only (no floating point in any test).  Python standard library only.  Usage: python3 closed_forms.py
"""
from fractions import Fraction as F
from math import factorial, isqrt


def area16(P, Q, R):
    """16 (area)^2 of the triangle with sides P, Q, R."""
    return ((P + Q) ** 2 - R ** 2) * (R ** 2 - (P - Q) ** 2)


def bonds(n):
    """Squares of B_ss = 2 Area(s,(n+1)/2,(n+1)/2) and B_{s,s+1} = 4 Area(n/2,(n+1)/2,s+1/2)."""
    h = F(1, 2)
    p = [4 * area16(F(s), F(n + 1, 2), F(n + 1, 2)) / 16 for s in range(1, n + 1)]
    r = [16 * area16(F(n, 2), F(n + 1, 2), k + h) / 16 for k in range(1, n)]
    return p, r


def count_below(p, r, x):
    """Number of eigenvalues of B B^T smaller than x (Sylvester's law of inertia, exact)."""
    n, cnt, d = len(p), 0, None
    for s in range(n):
        a = p[s] + (r[s] if s < n - 1 else 0) - x
        if s:
            a -= r[s - 1] * p[s] / d      # squared off-diagonal entry (B B^T)_{s-1,s}^2 = r_{s-1} p_s
        assert a != 0
        cnt += a < 0
        d = a
    return cnt


def dec(x, k):
    """Decimal string of the rational x >= 0 rounded to k digits after the point."""
    y = (2 * x.numerator * 10 ** k + x.denominator) // (2 * x.denominator)
    return "%d.%0*d" % (y // 10 ** k, k, y % 10 ** k)


def sq(x, k=24):
    return F(isqrt(x.numerator * 10 ** (2 * k) // x.denominator), 10 ** k)


def smallest(p, r, k=1):
    """lambda_k by bisection on lambda, relative error below 1e-12."""
    lo, hi = F(0), F(1)
    while count_below(p, r, hi * hi) < k:
        lo, hi = hi, 2 * hi
    while hi - lo > hi / 10 ** 12:
        m = (lo + hi) / 2
        m = F(int(m * 2 ** 200), 2 ** 200)
        if count_below(p, r, m * m) >= k:
            hi = m
        else:
            lo = m
    return hi


if __name__ == "__main__":
    for n in range(2, 61):
        p, r = bonds(n)
        for s in range(1, n + 1):                                   # factorisation B = (1/2) D_E (1+2N) D_O, squared entries
            assert p[s - 1] == F(s * (n + 1 + s) * s * (n + 1 - s), 4)
            if s < n:
                assert r[s - 1] == F(4 * s * (n + 1 + s) * (s + 1) * (n - s), 4)
        det = F(1)
        for x in p:
            det *= x
        assert det == F(factorial(n) ** 2 * factorial(2 * n + 1), 4 ** n * (n + 1))
        for i in range(1, n + 1):                                   # squared entries of the inverse
            x = 1 / p[i - 1]
            for k in range(i, 0, -1):
                if k < i:
                    x *= r[k - 1] / p[k - 1]
                assert x == F(4 ** (i - k + 1), k * (n + 1 - k) * i * (n + 1 + i))
        assert count_below(p, r, F(9 * n * n, 16 * 4 ** n)) == 0      # lambda_1 >= (3/4) n 2^-n
        assert count_below(p, r, F(n * n * (2 * n + 1), 4 ** n)) == 1  # lambda_1 <  n sqrt(2n+1) 2^-n <= lambda_2
        assert count_below(p, r, F(3 * (n + 2), 4)) <= 1              # lambda_2 >= sqrt(3(n+2))/2
    print("closed forms, determinant, inverse and the three bounds: exact for n = 2..60")
    print(" n   (3/4)n2^-n     lambda_1    n sqrt(2n+1)2^-n   lambda_1 2^n n^-3/2    lambda_2    2 sqrt(lambda_1)")
    for n in range(2, 11):
        p, r = bonds(n)
        a, b = smallest(p, r, 1), smallest(p, r, 2)
        print("%2d   %s   %s   %s   %s   %s   %s" % (n, dec(F(3 * n, 4 * 2 ** n), 6), dec(a, 6), dec(n * sq(F(2 * n + 1)) / 2 ** n, 6),
              dec(a * 2 ** n / (n * sq(F(n))), 4), dec(b, 3), dec(2 * sq(a), 4)))
    for n in (20, 40, 60):
        p, r = bonds(n)
        a = smallest(p, r, 1)
        print("n = %d   lambda_1 2^n n^-3/2 = %s" % (n, dec(a * 2 ** n / (n * sq(F(n))), 5)))
    print("ALL CHECKS PASSED")
