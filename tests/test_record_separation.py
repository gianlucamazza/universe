"""Exact partial traces, including off-diagonal entries."""

from fractions import Fraction as F
from itertools import combinations

import pytest

from universe.observer_information import information
from universe.record_separation import branches, reduced
from universe.ring import Gauss, norm_sq
from universe.sampling import adaptive_law, mean


@pytest.mark.parametrize("m", range(2, 7))
@pytest.mark.parametrize(
    "a,b", [(F(1), F(0)), (F(4, 5), F(3, 5)), (F(12, 13), F(5, 13))]
)
def test_separation(m, a, b):
    one = Gauss(F(1))
    gain = Gauss(2 * a * b)
    expected = (a * a - b * b) ** 2
    for code in ("copies", "parity"):
        u, v = branches(m, a, b, code)
        assert sum(map(norm_sq, u.values())) == sum(map(norm_sq, v.values())) == 1
        g = sum((u[x].conj() * v[x] for x in u), Gauss())
        assert g == gain
        assert information({x: (norm_sq(u[x]), norm_sq(v[x])) for x in u}) == expected
        assert norm_sq(g) + expected == 1
        for size in range(1, m):
            for keep in combinations(range(m), size):
                p, q = reduced(u, keep), reduced(v, keep)
                assert (p == q) == (code == "parity")
                assert sum((r.re for (x, y), r in p.items() if x == y), F()) == 1
                assert information(
                    {x: (p[x, x].re, q[x, x].re) for x, y in p if x == y}
                ) == (expected if code == "copies" else 0)
        for z in (one, -one):

            def policy(history, g=g, z=z):
                return mean(-one if sum(history) % 2 else one, g, z)

            assert adaptive_law(policy, 3) == adaptive_law(
                lambda h, z=z: (-gain.re if sum(h) % 2 else gain.re) * z.re, 3
            )


def test_conditions():
    for args in [
        (1, F(1), F(0), "copies"),
        (2, F(1), F(1), "parity"),
        (2, F(1), F(0), "other"),
    ]:
        with pytest.raises(ValueError):
            branches(*args)
