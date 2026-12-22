"""Strict rational cuts, including both independent attainment obstructions."""

from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random

import pytest

from universe.ring import g, norm_sq
from universe.visibility_optimum import (
    cross,
    det_norm,
    frobenius,
    is_unitary,
    optimum,
    visibility_sq,
    within_bound,
)
from universe.visibility_rational_cut import (
    below,
    sphere_support,
    square_between,
    threshold_gate,
)

ZERO = ((g(), g()), (g(), g()))
ATTAINED = ((g(F(12, 25)), g()), (g(), g(0, F(12, 25))))
IRRATIONAL = ((g(F(1, 6), F(-1, 6)), g()), (g(), g(F(2, 3))))
OBSTRUCTED = ((g(F(1, 4), F(1, 4)), g(F(-1, 4))), (g(F(1, 4)), g(F(1, 4), F(-1, 4))))
RANK_ONE = ((g(1, 1), g(1)), (g(), g()))  # F=3, not a sum of two rational squares.


@pytest.mark.parametrize("scale", [1, 10, 10**20])
def test_square_separator(scale):
    # Positive intervals including q=0 and q an exact square.
    for q in (F(0), F(1), F(2), F(1, 7), F(12345, 2)):
        for gap in (F(1, scale), F(1, 97 * scale), F(100, scale)):
            h = q + gap
            r = square_between(q, h)
            assert r > 0 and q < r * r < h


def test_sphere_support_exhaustive():
    for coords in product(range(-2, 3), repeat=4):
        if not any(coords):
            continue
        vector = tuple(map(F, coords))
        h = sum(x * x for x in vector)
        r = square_between(h - F(1, 100), h)
        unit = sphere_support(vector, r)
        assert sum(x * x for x in unit) == 1
        assert sum(x * y for x, y in zip(vector, unit, strict=True)) > r
        assert all(y == 0 for x, y in zip(vector[1:], unit[1:], strict=True) if x == 0)


@pytest.mark.parametrize("m", [ZERO, ATTAINED, IRRATIONAL, OBSTRUCTED, RANK_ONE])
def test_threshold_near_bound(m):
    f, d = frobenius(m), det_norm(m)
    for scale in (10, 10**6, 10**30):
        root_lower = F(isqrt(d.numerator * scale * scale // d.denominator), scale)
        q = f + 2 * root_lower - F(1, scale)
        w = threshold_gate(m, q)
        assert w is not None and is_unitary(w)
        assert q < visibility_sq(w, m) and within_bound(w, m)
        assert threshold_gate(m, f + 2 * root_lower + F(2, scale)) is None


@pytest.mark.parametrize(
    "m,bound",
    [(ZERO, F(0)), (ATTAINED, F(576, 625)), (OBSTRUCTED, F(3, 4)), (RANK_ONE, F(3))],
)
def test_equality_threshold_is_not_strict(m, bound):
    assert not below(m, bound)
    assert threshold_gate(m, bound) is None
    assert threshold_gate(m, bound - F(1, 10000)) is not None


@pytest.mark.parametrize("m", [IRRATIONAL, OBSTRUCTED, RANK_ONE])
def test_no_lower_maximum(m):
    assert optimum(m) is None
    gate = threshold_gate(m, F(-1))
    assert gate is not None
    for _ in range(2):
        old = visibility_sq(gate, m)
        new = threshold_gate(m, old)
        assert new is not None and is_unitary(new)
        assert visibility_sq(new, m) > old
        gate = new


def test_random_exact_nondiagonal_matrices():
    rng = Random(541)
    for _ in range(150):
        m = tuple(
            tuple(
                g(
                    F(rng.randint(-9, 9), rng.randint(1, 9)),
                    F(rng.randint(-9, 9), rng.randint(1, 9)),
                )
                for _ in range(2)
            )
            for _ in range(2)
        )
        f, d = frobenius(m), det_norm(m)
        scale = 10**8
        root = F(isqrt(d.numerator * scale * scale // d.denominator), scale)
        for q in (f - F(1, 100), f + 2 * root - F(1, scale)):
            w = threshold_gate(m, q)
            assert w is not None and is_unitary(w)
            assert q < visibility_sq(w, m) and within_bound(w, m)
        assert threshold_gate(m, f + 2 * root + F(2, scale)) is None


@pytest.mark.parametrize("access", [1, 2])
def test_actual_normalized_branches(access):
    u = (g(F(1, 2), F(1, 2)), g(), g(), g(F(1, 2), F(1, 2)))
    v = (g(F(1, 3)), g(), g(), g(F(2, 3), F(2, 3)))
    assert sum(norm_sq(z) for z in u) == sum(norm_sq(z) for z in v) == 1
    m = cross(u, v, access)
    q = F(81, 100)
    w = threshold_gate(m, q)
    assert w is not None
    # Independent explicit action on each hidden word; no use of cross/gain.
    transformed = []
    for out in range(4):
        row = int(bool(out & access))
        hidden = out & ~access
        transformed.append(w[row][0] * v[hidden] + w[row][1] * v[hidden | access])
    gain = sum((a.conj() * b for a, b in zip(u, transformed, strict=True)), g())
    assert q < norm_sq(gain) == visibility_sq(w, m)


def test_validation():
    with pytest.raises(TypeError):
        threshold_gate(ATTAINED, 0.5)
    with pytest.raises(ValueError):
        threshold_gate(((g(),),), F(0))
    with pytest.raises(ValueError):
        square_between(1, 1)
    with pytest.raises(ValueError):
        square_between(-1, 1)
    with pytest.raises(ValueError):
        sphere_support((F(1), F(0)), 1)
