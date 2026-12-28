"""Independent exact checks of the special binary-reader affinity theorem."""

import unittest
from fractions import Fraction as F


def law(a, b, t, branch):
    p = (1 - a - b + t, b - t, a - t, t)
    return p[::-1] if branch else p


def le_radical(x, y):
    """Compare x0 + 2sqrt(x1) <= y0 + 2sqrt(y1), exactly."""
    d = (y[0] - x[0]) / 2
    r, s = x[1], y[1]
    if d < 0:
        if s <= r:
            return False
        # sqrt(s) >= sqrt(r) + (-d)
        k = s - r - d * d
        return k >= 0 and k * k >= 4 * d * d * r
    if r <= s:
        return True
    # sqrt(r) <= sqrt(s) + d
    k = r - s - d * d
    return k <= 0 or k * k <= 4 * d * d * s


def vertex_square(p, q):
    nonzero = [x * y for x, y in zip(p, q, strict=True) if x * y]
    assert len(nonzero) <= 2
    nonzero += [F(0)] * (2 - len(nonzero))
    return sum(nonzero), nonzero[0] * nonzero[1]


def equivalent(x, y):
    return le_radical(x, y) and le_radical(y, x)


class AffinityChecks(unittest.TestCase):
    def test_vertices(self):
        for i in range(25):
            for j in range(i, 25):
                a, b = F(i, 48), F(j, 48)
                candidates = [
                    vertex_square(law(a, b, t, 0), law(a, b, u, 1))
                    for t in (0, a)
                    for u in (0, a)
                ]
                first = (4 * a * b, F(0))
                mixed = (a * (1 - 2 * a), a * a * (1 - a - b) * (b - a))
                predicted = first if le_radical(first, mixed) else mixed
                self.assertTrue(all(le_radical(predicted, c) for c in candidates))
                self.assertTrue(any(equivalent(predicted, c) for c in candidates))

    def test_equal_error_switch(self):
        for i in range(25):
            e = F(i, 48)
            self.assertEqual(4 * e * e <= e * (1 - 2 * e), e <= F(1, 6))

    def test_garbling(self):
        for i in range(25):
            for j in range(i, 25):
                a, b = F(i, 48), F(j, 48)
                r = (b - a) / (1 - 2 * a) if a < F(1, 2) else F(0)
                self.assertTrue(0 <= r <= F(1, 2))
                self.assertEqual(a + (1 - 2 * a) * r, b)
                p = ((1 - a) * (1 - r), (1 - a) * r, a * r, a * (1 - r))
                q = p[::-1]
                self.assertEqual(sum(p), 1)
                self.assertEqual(sum(q), 1)
                self.assertEqual(p[2] + p[3], a)
                self.assertEqual(p[1] + p[3], b)
                self.assertEqual(q[0] + q[1], a)
                self.assertEqual(q[0] + q[2], b)
                # All products are a(1-a) times a square.
                self.assertEqual(
                    tuple(x * y for x, y in zip(p, q, strict=True)),
                    tuple(a * (1 - a) * k * k for k in (1 - r, r, r, 1 - r)),
                )
                self.assertEqual(2 * (1 - r) + 2 * r, 2)

    def test_examples(self):
        e = F(9, 25)
        self.assertEqual(e * (1 - 2 * e), F(63, 625))
        self.assertEqual(4 * e * (1 - e), F(576, 625))
        self.assertEqual(
            vertex_square(
                law(F(1, 2), F(1, 2), 0, 0), law(F(1, 2), F(1, 2), F(1, 2), 1)
            ),
            (0, 0),
        )


if __name__ == "__main__":
    unittest.main()
