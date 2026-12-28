"""Exact finite checks of the two-reader affinity statements.

Everything is computed with `fractions.Fraction` and integer square roots;
no floating-point number is used. Square roots that are not rational are
enclosed in rational brackets of width at most 1/SCALE.
"""

import unittest
from fractions import Fraction as F
from math import isqrt

DENOMINATOR = 48  # marginal errors are i/48 with 0 <= i <= j <= 24
STEPS = 14  # interior points are t, u = a*k/14 with 1 <= k <= 13
SCALE = 10**12  # each root bracket has width at most 1/SCALE
# Interior grid points where B^2 = 4a(1-a) exactly: garbling laws, and P = Q.
TIES = (41, 13)


def law(a, b, t, branch):
    """Joint law in the order 00, 01, 10, 11; t is the double-error cell."""
    p = (1 - a - b + t, b - t, a - t, t)
    return p[::-1] if branch else p


def pairs():
    for i in range(DENOMINATOR // 2 + 1):
        for j in range(i, DENOMINATOR // 2 + 1):
            yield F(i, DENOMINATOR), F(j, DENOMINATOR)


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
    """B(p, q)^2 as (x0, x1), meaning x0 + 2sqrt(x1); at most two roots."""
    nonzero = [x * y for x, y in zip(p, q, strict=True) if x * y]
    assert len(nonzero) <= 2
    nonzero += [F(0)] * (2 - len(nonzero))
    return sum(nonzero), nonzero[0] * nonzero[1]


def equivalent(x, y):
    return le_radical(x, y) and le_radical(y, x)


def exact_root(x):
    """The rational square root of a rational square; fail otherwise."""
    x = F(x)
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    assert n * n == x.numerator and d * d == x.denominator, x
    return F(n, d)


def root_bracket(x):
    """Rationals lo <= sqrt(x) <= hi with hi - lo <= 1/SCALE."""
    x = F(x)
    assert x >= 0
    m = x.numerator * x.denominator * SCALE * SCALE
    s = isqrt(m)
    step = x.denominator * SCALE
    return F(s, step), F(s if s * s == m else s + 1, step)


def affinity_bracket(p, q):
    """Rationals lo <= B(p, q) <= hi with hi - lo <= 4/SCALE."""
    brackets = [root_bracket(x * y) for x, y in zip(p, q, strict=True)]
    lo, hi = sum(k[0] for k in brackets), sum(k[1] for k in brackets)
    assert lo * lo <= hi * hi and hi - lo <= F(4, SCALE)
    return lo, hi


def vertices(a, b):
    return [(law(a, b, t, 0), law(a, b, u, 1)) for t in (0, a) for u in (0, a)]


def garbling(a, b):
    """X errs with probability a; Y flips X with probability r."""
    r = (b - a) / (1 - 2 * a) if a < F(1, 2) else F(0)
    p = ((1 - a) * (1 - r), (1 - a) * r, a * r, a * (1 - r))
    return r, p, p[::-1]


class AffinityChecks(unittest.TestCase):
    def test_vertices(self):
        """The closed form equals the least of the four vertex values."""
        count = 0
        for a, b in pairs():
            candidates = [vertex_square(p, q) for p, q in vertices(a, b)]
            count += len(candidates)
            first = (4 * a * b, F(0))
            mixed = (a * (1 - 2 * a), a * a * (1 - a - b) * (b - a))
            predicted = first if le_radical(first, mixed) else mixed
            self.assertTrue(all(le_radical(predicted, c) for c in candidates))
            self.assertTrue(any(equivalent(predicted, c) for c in candidates))
        self.assertEqual(count, 4 * 325)

    def test_interior_grid(self):
        """No interior grid point is below the vertex minimum or above
        4a(1-a). The lower comparison is strict and certified by brackets.
        The upper one is certified strictly except where equality is exact:
        at the garbling law (see test_garbling) and, for a = b = 1/2, at
        the points with P = Q."""
        points = 0
        garbled = same = 0
        for a, b in pairs():
            if a == 0:
                continue  # the rectangle is the single point t = u = 0
            least_hi = min(affinity_bracket(p, q)[1] for p, q in vertices(a, b))
            ceiling = 4 * a * (1 - a)
            r, p_star, _ = garbling(a, b)
            for k in range(1, STEPS):
                for m in range(1, STEPS):
                    t, u = a * F(k, STEPS), a * F(m, STEPS)
                    p, q = law(a, b, t, 0), law(a, b, u, 1)
                    self.assertTrue(all(x >= 0 for x in p + q))
                    self.assertEqual((sum(p), sum(q)), (1, 1))
                    lo, hi = affinity_bracket(p, q)
                    points += 1
                    # B(t,u) >= lo > least_hi >= min over the vertices.
                    self.assertGreater(lo, least_hi)
                    # B(t,u)^2 <= 4a(1-a): never refuted ...
                    self.assertLessEqual(lo * lo, ceiling)
                    # ... and certified strictly away from the garbling law.
                    if hi * hi >= ceiling:
                        if a == F(1, 2):
                            # Both readers are uninformative: P = Q, B = 1.
                            same += 1
                            self.assertEqual((p, ceiling), (q, 1))
                        else:
                            garbled += 1
                            self.assertEqual((p, q), (p_star, p_star[::-1]))
                            self.assertEqual(t, a * (1 - r))
        self.assertEqual(points, 300 * 13 * 13)
        self.assertEqual((garbled, same), TIES)

    def test_equal_error_switch(self):
        """For a = b = e the vertex values, read off the laws, cross at 1/6."""
        for i in range(DENOMINATOR // 2 + 1):
            e = F(i, DENOMINATOR)
            values = []
            for p, q in vertices(e, e):
                x0, x1 = vertex_square(p, q)
                values.append(x0 + 2 * exact_root(x1))
            specular, mixed, mixed_again, both = values
            self.assertEqual(mixed, mixed_again)
            self.assertEqual(min(values), min(specular, mixed))
            self.assertEqual(specular <= mixed, e <= F(1, 6))
            self.assertEqual(specular == mixed, e in (0, F(1, 6)))
            self.assertEqual((specular, mixed), (4 * e * e, e * (1 - 2 * e)))
            self.assertEqual(both, 4 * e * (1 - e))

    def test_garbling(self):
        """The garbling law lies in the family and has B^2 = 4a(1-a)."""
        count = 0
        for a, b in pairs():
            count += 1
            r, p, q = garbling(a, b)
            self.assertTrue(0 <= r <= F(1, 2))
            self.assertEqual(a + (1 - 2 * a) * r, b)
            t = a * (1 - r)
            self.assertTrue(0 <= t <= a)
            self.assertEqual(p, law(a, b, t, 0))
            self.assertEqual(q, law(a, b, t, 1))
            products = [x * y for x, y in zip(p, q, strict=True)]
            base = a * (1 - a)
            if base == 0:
                self.assertEqual(products, [0, 0, 0, 0])
                squared = F(0)
            else:
                # Each product is a(1-a) times a rational square, so
                # B = sqrt(a(1-a)) * (sum of rational roots), exactly.
                factor = sum(exact_root(x / base) for x in products)
                squared = base * factor * factor
            self.assertEqual(squared, 4 * a * (1 - a))
            # The same value from the X marginals alone.
            px, qx = (p[0] + p[1], p[2] + p[3]), (q[0] + q[1], q[2] + q[3])
            self.assertEqual((px, qx), ((1 - a, a), (a, 1 - a)))
        self.assertEqual(count, 325)

    def test_examples(self):
        e = F(9, 25)
        values = []
        for p, q in vertices(e, e):
            x0, x1 = vertex_square(p, q)
            values.append(x0 + 2 * exact_root(x1))
        self.assertEqual(values, [F(324, 625), F(63, 625), F(63, 625), F(576, 625)])
        self.assertEqual(min(values), F(63, 625))
        self.assertLess(F(63, 625), F(324, 625))
        self.assertEqual(max(values), 4 * e * (1 - e))
        half = F(1, 2)
        self.assertEqual(
            vertex_square(law(half, half, 0, 0), law(half, half, half, 1)),
            (0, 0),
        )


if __name__ == "__main__":
    unittest.main()
