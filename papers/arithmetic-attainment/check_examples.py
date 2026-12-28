"""Independent, standard-library checks of selected manuscript examples."""

from fractions import Fraction as F
from math import isqrt
from unittest import TestCase, main


def square(q):
    return (
        q >= 0
        and isqrt(q.numerator) ** 2 == q.numerator
        and isqrt(q.denominator) ** 2 == q.denominator
    )


def valuation(q, p):
    def order(n):
        k = 0
        while n % p == 0:
            n //= p
            k += 1
        return k

    return order(q.numerator) - order(q.denominator)


class Examples(TestCase):
    def test_diagonal_failure_and_success(self):
        self.assertFalse(square(F(2, 1)))
        self.assertTrue(square(F(8, 2)))

    def test_rank_one_singular(self):
        value = sum((F(1, 2) ** 2 for _ in range(3)), F(0))
        self.assertEqual(value, F(3, 4))
        self.assertEqual(valuation(value, 3) % 2, 1)

    def test_even_direct_sums(self):
        for k in range(1, 51):
            self.assertEqual(valuation(F(3 * k * k, 4), 3) % 2, 1)

    def test_gaussian_examples(self):
        # C'*C'^dagger=(1/8)I; C*C^dagger=(3/16)I.
        # Gaussian rationals as pairs to avoid floating-point complex arithmetic.
        def add(a, b):
            return (a[0] + b[0], a[1] + b[1])

        def mul(a, b):
            return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

        def conj(a):
            return (a[0], -a[1])

        def gram(m):
            return [
                [
                    add(mul(conj(m[0][i]), m[0][j]), mul(conj(m[1][i]), m[1][j]))
                    for j in range(2)
                ]
                for i in range(2)
            ]

        a = F(1, 4)
        for m, g, t in [
            ([[(a, a), (a, 0)], [(-a, 0), (a, -a)]], F(3, 16), F(3, 4)),
            ([[(a, 0), (a, 0)], [(-a, 0), (a, 0)]], F(1, 8), F(1, 2)),
        ]:
            self.assertEqual(gram(m), [[(g, 0), (0, 0)], [(0, 0), (g, 0)]])
            self.assertEqual(4 * g, t)


if __name__ == "__main__":
    main()
