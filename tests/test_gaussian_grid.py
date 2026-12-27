"""Exact 2x2 audit independent of the production determinant and gate routines."""

from fractions import Fraction as F
from itertools import product
from math import isqrt

from universe.ring import g
from universe.visibility_optimum import optimum


def dot(a, b):
    # Complex inner product on raw rational pairs.
    pairs = list(zip(a, b, strict=True))
    return (
        sum(x * u + y * v for (x, y), (u, v) in pairs),
        sum(x * v - y * u for (x, y), (u, v) in pairs),
    )


def is_norm(n):
    # Fermat's criterion on integer numerators after clearing a square.
    p = 2
    while p * p <= n:
        odd = False
        while n % p == 0:
            odd = not odd
            n //= p
        if odd and p % 4 == 3:
            return False
        p += 1
    return n % 4 != 3


def audit(entries, denominator):
    a, b = entries[:2], entries[2:]
    u, v = dot(a, b)
    x, y = dot(a, a)[0], dot(b, b)[0]
    gram_det = x * y - u * u - v * v
    r = isqrt(gram_det)
    target = x + y + 2 * r
    expected = r * r == gram_det and is_norm(target)
    m = tuple(
        tuple(g(F(i, denominator), F(j, denominator)) for i, j in row) for row in (a, b)
    )
    result = optimum(m)
    assert (result is not None) == expected, entries
    if result is None:
        return "irrational" if r * r != gram_det else "obstructed"
    rows = [tuple((z.re, z.im) for z in row) for row in result.gate]
    assert [dot(row, row) for row in rows] == [(1, 0), (1, 0)]
    assert dot(*rows) == (0, 0)
    z, w = dot([(i, -j) for row in rows for i, j in row], entries)
    assert result.value == F(target, denominator**2)
    assert z * z + w * w == target
    assert (z, w) == (
        denominator * result.amplitude.re,
        denominator * result.amplitude.im,
    )
    return "full" if r else "singular"


def test_gaussian_grid():
    alphabet = tuple(product(range(-1, 2), repeat=2))
    outcomes = {audit(m, 5) for m in product(alphabet, repeat=4)}
    assert outcomes == {"irrational", "obstructed", "full", "singular"}


def test_rank_one_rational_supremum_without_maximum():
    # Singular row with squared norm 3/4. Zero padding to 3x3 preserves
    # the only nonzero singular value and defeats dropping invertibility.
    assert audit(((1, 1), (1, 0), (0, 0), (0, 0)), 2) == "obstructed"
    assert audit(((0, 0),) * 4, 2) == "singular"
