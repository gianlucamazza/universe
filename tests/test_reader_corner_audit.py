"""Compare the selected law with all endpoint pairs, without floating point."""

from fractions import Fraction as F
from itertools import product

from universe.unequal_readers import two_reader_minimum_table


def squared(p, q):
    # At the corners at most two terms survive. Return s + sqrt(t).
    terms = [v * w for v, w in zip(p, q, strict=True) if v * w]
    assert len(terms) <= 2
    x, y = (terms + [0, 0])[:2]
    return x + y, 4 * x * y


def le(left, right):
    x, u = left
    y, v = right
    # Compare sqrt(u) - sqrt(v) to y - x, with sign guards.
    if x == y:
        return u <= v
    if x < y:
        d = y - x
        t = u - v - d * d
        return t <= 0 or t * t <= 4 * d * d * v
    d = x - y
    t = v - u - d * d
    return t >= 0 and t * t >= 4 * d * d * u


def test_ordered_error_grid():
    words = list(product((0, 1), repeat=2))
    for a, b in product((F(k, 48) for k in range(25)), repeat=2):
        laws = [(1 - a - b + t, b - t, a - t, t) for t in (0, min(a, b))]
        corners = [(p, q[::-1]) for p, q in product(laws, repeat=2)]
        result = two_reader_minimum_table((a, b))
        selected = tuple(zip(*(result[w] for w in words), strict=True))
        assert selected in corners
        score = squared(*selected)
        assert all(le(score, squared(*c)) for c in corners)
        if a == b:
            exact = (min(4 * a * a, a * (1 - 2 * a)), 0)
            assert le(score, exact) and le(exact, score)
