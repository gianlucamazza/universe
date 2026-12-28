"""Exact finite checks of the inequality chain and of the record examples.

Only `fractions` and integer arithmetic are used. Square roots are either
exact (a rational coefficient times the root of one squarefree integer) or
replaced by a rational upper bracket, so no comparison depends on rounding.
"""

import unittest
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

SCALE = 10**30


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


def root_parts(x):
    """Return `(c, s)` with `x = c * c * s`, `c >= 0` rational, `s` squarefree."""
    if x == 0:
        return F(0), 1
    # sqrt(n / d) = sqrt(n * d) / d
    m, c, s, k = x.numerator * x.denominator, 1, 1, 2
    while k * k <= m:
        while m % (k * k) == 0:
            m //= k * k
            c *= k
        if m % k == 0:
            m //= k
            s *= k
        k += 1
    return F(c, x.denominator), s * m


def root_upper(x):
    """A rational `r >= sqrt(x)` with `r - sqrt(x) <= 1 / SCALE`."""
    return F(isqrt(x.numerator * x.denominator * SCALE**2) + 1, x.denominator * SCALE)


def affinity_sq(p, q):
    """`(t, exact)` with `B * B <= t`, and `B * B == t` when `exact`.

    `B` is the affinity, the sum of the roots of the products.
    """
    parts = [root_parts(x * y) for x, y in zip(p, q, strict=True) if x * y]
    classes = {s for _, s in parts}
    if len(classes) <= 1:
        total = sum(c for c, _ in parts)
        return total * total * (classes.pop() if classes else 1), True
    upper = sum(root_upper(x * y) for x, y in zip(p, q, strict=True) if x * y)
    return upper * upper, False


def affinity(p, q):
    """The affinity itself, when every product is a rational square."""
    parts = [root_parts(x * y) for x, y in zip(p, q, strict=True)]
    if any(s != 1 for _, s in parts):
        raise ValueError("irrational root")
    return sum(c for c, _ in parts)


def norm_sq(z):
    return z[0] * z[0] + z[1] * z[1]


def times(z, w):
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def outcome_law(c, g, z):
    """Law of the outcomes (+1, -1) of the quadrature `c`: mean Re(conj(c) g z)."""
    mean = times((c[0], -c[1]), times(g, z))[0]
    return (1 + mean) / 2, (1 - mean) / 2


def history_law(choose, g, z, n):
    """Law of the outcome histories of an adaptive strategy on `n` fresh copies."""
    law = {(): F(1)}
    for _ in range(n):
        law = {
            hist + (bit,): prob * outcome_law(choose(hist), g, z)[bit]
            for hist, prob in law.items()
            for bit in (0, 1)
        }
    return law


ONE = (F(1), F(0))
PHASES = (ONE, (F(0), F(1)), (F(-1), F(0)), (F(3, 5), F(4, 5)))
GRID = [
    tuple(F(i, 8) for i in (a, b, 8 - a - b)) for a in range(9) for b in range(9 - a)
]


class ManuscriptChecks(unittest.TestCase):
    def test_exact_decoder_chain(self):
        for p, q in product(GRID, repeat=2):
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

    def test_affinity_below_information(self):
        # B^2 <= 1 - I on all 2,025 pairs. Where the roots share one squarefree
        # part B^2 is rational and compared exactly; elsewhere a rational upper
        # bracket of B is squared, which is a sufficient condition.
        exact = equal = 0
        for p, q in product(GRID, repeat=2):
            bound, is_exact = affinity_sq(p, q)
            self.assertLessEqual(bound, 1 - information(p, q))
            exact += is_exact
            equal += is_exact and bound == 1 - information(p, q)
        self.assertEqual(len(GRID) ** 2, 2025)
        self.assertEqual((exact, equal), (705, 117))

    def test_visibility_below_affinity(self):
        # V^2 <= B^2 and V^2 + I <= 1 for Gaussian-rational compatible gains,
        # on the pairs whose three products are all rational squares.
        factors = [
            (scale * u[0], scale * u[1]) for scale in (F(1, 2), F(1)) for u in PHASES
        ]
        pairs = gains = 0
        for p, q in product(GRID, repeat=2):
            products = [x * y for x, y in zip(p, q, strict=True)]
            if any(root_parts(x)[1] != 1 for x in products):
                continue
            pairs += 1
            roots = [root_parts(x)[0] for x in products]
            b = affinity(p, q)
            info = information(p, q)
            for choice in product(factors, repeat=3):
                g = [(r * f[0], r * f[1]) for r, f in zip(roots, choice, strict=True)]
                for x, part in zip(products, g, strict=True):
                    self.assertLessEqual(norm_sq(part), x)
                v2 = norm_sq((sum(x[0] for x in g), sum(x[1] for x in g)))
                self.assertLessEqual(v2, b * b)
                self.assertLessEqual(v2 + info, 1)
                gains += 1
        self.assertEqual((pairs, gains), (213, 213 * 512))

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
            pa, pb = tuple(a.values()), tuple(b.values())
            self.assertEqual(sum(pa), 1)
            self.assertEqual(sum(pb), 1)
            self.assertEqual(information(pa, pb), F(49, 625))
            self.assertEqual(bayes(pa, pb), F(9, 25))
            # The affinity, from the law: every root is rational here.
            self.assertEqual(affinity(pa, pb), F(24, 25))
            self.assertEqual(affinity_sq(pa, pb), (F(24, 25) ** 2, True))
        self.assertEqual(
            {affinity((x,), (copy1[k],)) for k, x in copy0.items()} - {0}, {F(12, 25)}
        )
        self.assertEqual(
            {affinity((x,), (parity1[k],)) for k, x in parity0.items()}, {F(3, 25)}
        )
        for i in range(3):
            self.assertEqual(bayes(marginal(copy0, (i,)), marginal(copy1, (i,))), q)
        for k in (0, 1, 2):
            for coords in combinations(range(3), k):
                self.assertEqual(marginal(parity0, coords), marginal(parity1, coords))

    def test_perfect_parity(self):
        bits = list(product((0, 1), repeat=3))
        p = {x: F(1, 4) if sum(x) % 2 == 0 else F(0) for x in bits}
        q = {x: F(1, 4) if sum(x) % 2 == 1 else F(0) for x in bits}
        self.assertEqual(bayes(tuple(p.values()), tuple(q.values())), 0)
        self.assertTrue(all(p[x] * q[x] == 0 for x in bits))
        self.assertEqual(affinity(tuple(p.values()), tuple(q.values())), 0)
        for k in (0, 1, 2):
            for coords in combinations(range(3), k):
                self.assertEqual(
                    bayes(marginal(p, coords), marginal(q, coords)), F(1, 2)
                )

    def test_uneven_errors(self):
        # The point of Universe.JointScope.uneven_errors: the same decoder
        # error 1/50, two different ceilings.
        even = ((F(49, 50), F(1, 50)), (F(1, 50), F(49, 50)))
        uneven = ((F(1), F(0)), (F(1, 25), F(24, 25)))
        for p, q in (even, uneven):
            self.assertEqual(bayes(p, q), F(1, 50))
        self.assertEqual(affinity_sq(*even), (F(49, 625), True))
        self.assertEqual(1 - information(*even), F(49, 625))
        self.assertEqual(affinity_sq(*uneven), (F(1, 25), True))
        self.assertEqual(1 - information(*uneven), F(1, 13))
        self.assertLess(affinity_sq(*uneven)[0], 1 - information(*uneven))
        ceiling = 4 * bayes(*uneven) * (1 - bayes(*uneven))
        self.assertLess(1 - information(*uneven), ceiling)

    def test_phase_nuisance(self):
        # Outcome laws of quadrature measurements, single and adaptive.
        directions = (*PHASES, (F(5, 13), F(12, 13)), (F(-4, 5), F(3, 5)))
        for c in directions:
            self.assertEqual(norm_sq(c), 1)

        def choose(hist):
            return directions[(len(hist) + 2 * sum(hist)) % len(directions)]

        minus = (F(-1), F(0))
        g, h = (F(3, 5), F(0)), (F(-3, 5), F(0))
        # Unknown gain: (g, 1) and (-g, -1) have the same product, same laws.
        self.assertNotEqual(ONE, minus)
        self.assertEqual(norm_sq(g), norm_sq(h))
        for c in directions:
            self.assertEqual(outcome_law(c, g, ONE), outcome_law(c, h, minus))
        self.assertEqual(
            history_law(choose, g, ONE, 4), history_law(choose, h, minus, 4)
        )
        # Known gain: the same two phases are told apart by one quadrature.
        self.assertEqual(outcome_law(ONE, g, ONE), (F(4, 5), F(1, 5)))
        self.assertEqual(outcome_law(ONE, g, minus), (F(1, 5), F(4, 5)))
        self.assertNotEqual(
            history_law(choose, g, ONE, 4), history_law(choose, g, minus, 4)
        )
        # Zero gain: every phase gives the uniform law.
        zero = (F(0), F(0))
        for c, z in product(directions, PHASES):
            self.assertEqual(outcome_law(c, zero, z), (F(1, 2), F(1, 2)))
        self.assertEqual(
            history_law(choose, zero, ONE, 4), history_law(choose, zero, minus, 4)
        )
        self.assertEqual(sum(history_law(choose, g, ONE, 4).values()), 1)


if __name__ == "__main__":
    unittest.main()
