"""Exact finite checks of decoder bounds and copied/parity separation."""

import unittest
from fractions import Fraction as F
from itertools import combinations, product


def information(p, q):
    return sum((x - y) ** 2 / (2 * (x + y)) for x, y in zip(p, q, strict=True) if x + y)


def bayes(p, q):
    return sum(min(x, y) for x, y in zip(p, q, strict=True)) / 2


def marginal(law, coords):
    keys = list(product((0, 1), repeat=len(coords)))
    return tuple(
        sum(prob for bits, prob in law.items() if tuple(bits[i] for i in coords) == key)
        for key in keys
    )


class FrameworkChecks(unittest.TestCase):
    def test_exact_decoder_chain(self):
        laws = [
            tuple(F(i, 8) for i in (a, b, 8 - a - b))
            for a in range(9)
            for b in range(9 - a)
        ]
        for p, q in product(laws, repeat=2):
            info = information(p, q)
            self.assertTrue(0 <= info <= 1)
            self.assertEqual(
                1 - info,
                sum(2 * x * y / (x + y) for x, y in zip(p, q, strict=True) if x + y),
            )
            for d in product((0, 1), repeat=3):
                e = sum(x if bit else y for x, y, bit in zip(p, q, d, strict=True)) / 2
                self.assertLessEqual((1 - 2 * e) ** 2, info)
                self.assertLessEqual(1 - info, 4 * e * (1 - e))

    def test_record_separation(self):
        bits = list(product((0, 1), repeat=3))
        p, q = F(16, 25), F(9, 25)
        copy0 = {
            x: (p if x == (0, 0, 0) else q if x == (1, 1, 1) else F(0)) for x in bits
        }
        copy1 = {
            x: (q if x == (0, 0, 0) else p if x == (1, 1, 1) else F(0)) for x in bits
        }
        parity0 = {x: (p if sum(x) % 2 == 0 else q) / 4 for x in bits}
        parity1 = {x: (q if sum(x) % 2 == 0 else p) / 4 for x in bits}
        for a, b in ((copy0, copy1), (parity0, parity1)):
            self.assertEqual(sum(a.values()), 1)
            self.assertEqual(sum(b.values()), 1)
            self.assertEqual(
                information(tuple(a.values()), tuple(b.values())), F(49, 625)
            )
            self.assertEqual(bayes(tuple(a.values()), tuple(b.values())), F(9, 25))
        for i in range(3):
            self.assertEqual(bayes(marginal(copy0, (i,)), marginal(copy1, (i,))), q)
        for k in (0, 1, 2):
            for coords in combinations(range(3), k):
                self.assertEqual(marginal(parity0, coords), marginal(parity1, coords))
        self.assertEqual(2 * F(4, 5) * F(3, 5), F(24, 25))

    def test_perfect_parity(self):
        bits = list(product((0, 1), repeat=3))
        p = {x: F(1, 4) if sum(x) % 2 == 0 else F(0) for x in bits}
        q = {x: F(1, 4) if sum(x) % 2 == 1 else F(0) for x in bits}
        self.assertEqual(bayes(tuple(p.values()), tuple(q.values())), 0)
        self.assertTrue(all(p[x] * q[x] == 0 for x in bits))
        for k in (0, 1, 2):
            for coords in combinations(range(3), k):
                self.assertEqual(
                    bayes(marginal(p, coords), marginal(q, coords)), F(1, 2)
                )

    def test_phase_nuisance(self):
        # Distinct unit phases and gains yielding the same coherence.
        for g in (F(0), F(1, 5), F(2, 5)):
            self.assertEqual(g * 1, (-g) * (-1))


if __name__ == "__main__":
    unittest.main()
