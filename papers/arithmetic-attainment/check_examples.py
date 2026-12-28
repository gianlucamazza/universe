"""Exact standard-library checks of the manuscript's examples.

Every number tested here is computed from a matrix that the script builds, with
exact arithmetic over the Gaussian rationals. The checks are not a proof.
"""

from fractions import Fraction as F
from math import isqrt
from unittest import TestCase, main


class Z:
    """A Gaussian rational `re + im*i` with exact `Fraction` coordinates."""

    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = F(re), F(im)

    def __add__(self, o):
        return Z(self.re + o.re, self.im + o.im)

    def __mul__(self, o):
        return Z(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __truediv__(self, o):
        n = o.norm()
        return self * Z(o.re / n, -o.im / n)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"({self.re}+{self.im}i)"

    def conj(self):
        return Z(self.re, -self.im)

    def norm(self):
        return self.re * self.re + self.im * self.im


ZERO, ONE = Z(0), Z(1)


def scale(a, m):
    return [[a * x for x in row] for row in m]


def mul(a, b):
    return [
        [
            sum((a[i][k] * b[k][j] for k in range(len(b))), ZERO)
            for j in range(len(b[0]))
        ]
        for i in range(len(a))
    ]


def dagger(m):
    return [[m[i][j].conj() for i in range(len(m))] for j in range(len(m[0]))]


def trace(m):
    return sum((m[i][i] for i in range(len(m))), ZERO)


def diag(entries):
    n = len(entries)
    return [[entries[i] if i == j else ZERO for j in range(n)] for i in range(n)]


def identity(n):
    return diag([ONE] * n)


def gram(m):
    """`C^dagger C`."""
    return mul(dagger(m), m)


def is_unitary(u):
    return gram(u) == identity(len(u)) and mul(u, dagger(u)) == identity(len(u))


def gain(u, c):
    """`|tr(UC)|^2`."""
    return trace(mul(u, c)).norm()


def direct_sum(blocks):
    n = sum(len(b) for b in blocks)
    out = [[ZERO] * n for _ in range(n)]
    at = 0
    for b in blocks:
        for i, row in enumerate(b):
            for j, x in enumerate(row):
                out[at + i][at + j] = x
        at += len(b)
    return out


def scalar_gram(c):
    """The rational `g` with `C^dagger C = g I`; fails if it is not scalar."""
    g = gram(c)
    value = g[0][0]
    assert value.im == 0 and g == scale(value, identity(len(c)))
    return value.re


def is_square(q):
    return (
        q >= 0
        and isqrt(q.numerator) ** 2 == q.numerator
        and isqrt(q.denominator) ** 2 == q.denominator
    )


def root(q):
    assert is_square(q)
    return F(isqrt(q.numerator), isqrt(q.denominator))


def valuation(q, p):
    def order(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k

    return order(q.numerator) - order(q.denominator)


def is_two_squares(q):
    """Whether the rational `q >= 0` is a sum of two rational squares.

    By the two-square theorem this holds exactly when every prime congruent
    to 3 modulo 4 divides `q` to an even power.
    """
    if q == 0:
        return True
    if q < 0:
        return False
    n, p = q.numerator * q.denominator, 2
    while p * p <= n:
        if n % p == 0:
            k = 0
            while n % p == 0:
                n //= p
                k += 1
            if p % 4 == 3 and k % 2 == 1:
                return False
        p += 1
    return n % 4 != 3


QUARTER = F(1, 4)
# The two matrices of the example on the criterion.
C = scale(Z(QUARTER), [[Z(1, 1), Z(1)], [Z(-1), Z(1, -1)]])
C_PRIME = scale(Z(QUARTER), [[Z(1), Z(1)], [Z(-1), Z(1)]])


class Examples(TestCase):
    def test_two_square_test(self):
        self.assertEqual(F(1, 2), F(1, 2) ** 2 + F(1, 2) ** 2)
        self.assertTrue(is_two_squares(F(1, 2)))
        self.assertFalse(is_two_squares(F(3, 4)))
        self.assertFalse(is_two_squares(F(3)))
        self.assertTrue(is_two_squares(F(18)))

    def test_criterion_example_obstructed(self):
        # C^dagger C = (3/16) I, so tr sqrt(C^dagger C) = 2 sqrt(3/16) and t = 4 * 3/16.
        g = scalar_gram(C)
        self.assertEqual(g, F(3, 16))
        t = len(C) ** 2 * g
        self.assertEqual(t, F(3, 4))
        self.assertFalse(is_two_squares(t))
        self.assertEqual(valuation(t, 3) % 2, 1)

    def test_criterion_example_attained(self):
        # C'^dagger C' = (1/8) I and t = 4 * 1/8 = 1/2, although 1/8 is not a square.
        g = scalar_gram(C_PRIME)
        self.assertEqual(g, F(1, 8))
        self.assertFalse(is_square(g))
        t = len(C_PRIME) ** 2 * g
        self.assertEqual(t, F(1, 2))
        self.assertTrue(is_two_squares(t))
        # U = 4c C'^dagger with c = (1+i)/2 is unitary and tr(UC') = c.
        c = Z(F(1, 2), F(1, 2))
        u = scale(Z(4) * c, dagger(C_PRIME))
        self.assertEqual(u, scale(c, [[Z(1), Z(-1)], [Z(1), Z(1)]]))
        self.assertTrue(is_unitary(u))
        self.assertEqual(trace(mul(u, C_PRIME)), c)
        self.assertEqual(gain(u, C_PRIME), t)

    def test_even_direct_sums(self):
        # C_k is the direct sum of k copies of C: C_k^dagger C_k = (3/16) I_{2k},
        # so C_k is invertible and t(C_k) = (2k)^2 * 3/16 = 3 k^2 / 4.
        for k in range(1, 9):
            c_k = direct_sum([C] * k)
            self.assertEqual(len(c_k), 2 * k)
            g = scalar_gram(c_k)
            self.assertNotEqual(g, 0)
            t = len(c_k) ** 2 * g
            self.assertEqual(t, F(3 * k * k, 4))
            self.assertFalse(is_two_squares(t))
            self.assertEqual(valuation(t, 3) % 2, 1)

    def test_singular_rank_one(self):
        # C = x y^dagger with x = (1/2, 1/2, 1/2) and y = (1, 0, 0).
        half = Z(F(1, 2))
        x = [[half], [half], [half]]
        y = [[ONE], [ZERO], [ZERO]]
        c = mul(x, dagger(y))
        self.assertEqual(c, [[half, ZERO, ZERO]] * 3)
        g = gram(c)
        # Rank one: (C^dagger C)^2 = tr(C^dagger C) C^dagger C, so the only
        # nonzero singular value squared is tr(C^dagger C) = t.
        t = trace(g)
        self.assertEqual(t.im, 0)
        self.assertEqual(mul(g, g), scale(t, g))
        s = trace(gram(x)).re * trace(gram(y)).re
        self.assertEqual(t.re, s)
        self.assertEqual(s, F(3, 4))
        self.assertFalse(is_two_squares(s))
        # Gram determinants: (ker C)^perp is spanned by y, im C by x.
        self.assertEqual(mul(c, y), x)
        disc_v, disc_im = trace(gram(y)).re, trace(gram(x)).re
        self.assertEqual(disc_v, 1)
        self.assertEqual(disc_im, F(3, 4))
        self.assertTrue(is_two_squares(disc_im / 3))
        self.assertFalse(is_two_squares(disc_im / disc_v))

    def diagonal_ratios(self, entries, j):
        return [e.norm() / entries[j].norm() for e in entries]

    def test_diagonal_failure(self):
        # diag(1, 1+i): the ratio |c_2|^2 / |c_1|^2 = 2 is not a rational square.
        entries = [Z(1), Z(1, 1)]
        self.assertEqual(self.diagonal_ratios(entries, 0), [1, 2])
        self.assertFalse(all(is_square(r) for r in self.diagonal_ratios(entries, 0)))

    def check_diagonal_success(self, entries, expected_k, expected_t):
        ratios = self.diagonal_ratios(entries, 0)
        self.assertTrue(all(is_square(r) for r in ratios))
        k = [root(r) for r in ratios]
        self.assertEqual(k, expected_k)
        # The diagonal unitary of the proof, with entry k_i c_1 / c_i.
        u = diag([Z(k_i) * entries[0] / e for k_i, e in zip(k, entries, strict=True)])
        self.assertTrue(is_unitary(u))
        # (sum |c_i|)^2 = |c_1|^2 (sum k_i)^2 because |c_i| = k_i |c_1|.
        t = entries[0].norm() * sum(k) ** 2
        self.assertEqual(t, expected_t)
        self.assertEqual(gain(u, diag(entries)), t)
        self.assertTrue(is_two_squares(t))

    def test_diagonal_success(self):
        # diag(1+i, 2+2i) passes with k_2 = 2.
        self.check_diagonal_success([Z(1, 1), Z(2, 2)], [1, 2], 18)

    def test_diagonal_success_with_phases(self):
        # Not in the paper: an instance where the unitary is not the identity.
        self.check_diagonal_success([Z(3, 4), Z(0, 5)], [1, 1], 100)


if __name__ == "__main__":
    main()
